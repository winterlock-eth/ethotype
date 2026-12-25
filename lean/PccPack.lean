import Lean.Environment
import Lean.Util.Sorry

namespace PCC.Producer
/- Offline producer. Close the predicate or proof, inline every
   producer-only definition and lemma, and preserve sharing via back references.
   Binder names and pretty-printing metadata have no kernel significance. -/
open Lean

structure Table where
  ids : Std.HashMap Expr Nat := {}
  rows : Array String := #[]
  encoded : Std.HashMap String Nat := {}

abbrev Pack := StateT Table IO

/-- The Lean file that a constant comes from. None if it came as data. -/
def origin (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).bind (env.header.moduleNames[·]?)

/-- Whether a table can name this constant, because the checker has the same one. An author's own
    constant must never turn into an installed one that happens to share its name. -/
def shared (base producer : Environment) (n : Name) : IO Bool := do
  unless base.contains n do return false
  unless (n.toString false).toName == n do
    throw <| IO.userError s!"rename {n}, because a rule cannot spell this name"
  -- The definition of a constant that came as data was compared then.
  if let some installed := origin base n then
    unless origin producer n == some installed do
      throw <| IO.userError s!"{n} already exists in the installed {installed}. Rename your definition"
  return true

/-- What a model file defines, apart from its theorems. Its export starts from these. -/
def defined (env : Environment) (model : Name) : IO (List ConstantInfo) := do
  let some i := env.getModuleIdx? model | throw <| IO.userError "missing model"
  let own := env.header.moduleData[i]!.constants.toList.filter fun info =>
    -- Notation and tactics of the author have no place in the meaning of a rule.
    let syntactic := info.type.getUsedConstants.any (`Lean).isPrefixOf
    (info matches .defnInfo _ | .inductInfo _) && !info.isUnsafe && !info.isPartial && !syntactic
  if own.isEmpty then throw <| IO.userError s!"{model}.lean defines nothing"
  return own

/-- `runtime` is the contract of a proof: the number that holds its bytes, or the ByteArray of a rule about
    plain bytes. A table names it with the row `r` and does not spell it out. -/
partial def pack (base producer : Environment) (runtime : Option Expr) (e : Expr) : Pack Nat := do
  if let some i := (← get).ids[e]? then return i
  let sub := pack base producer runtime
  let row ← match e with
    | .app f x => if runtime == some e then pure "r" else pure s!"a {← sub f} {← sub x}"
    | .lam _ t b _ => pure s!"l {← sub t} {← sub b}"
    | .forallE _ t b _ => pure s!"p {← sub t} {← sub b}"
    | .letE _ t v b _ => pure s!"d {← sub t} {← sub v} {← sub b}"
    | .bvar i => pure s!"b {i}"
    | .lit (.natVal n) =>
      -- Keep small constants literal even if they coincide with the runtime.
      if n > 255 && runtime == some e then pure "r" else pure s!"n {n}"
    | .proj n i x =>
      unless ← shared base producer n do throw <| IO.userError s!"missing {n}"
      pure s!"j {n.toString false} {i} {← sub x}"
    | .mdata _ x => return ← sub x
    | .sort u =>
      let some i := u.toNat | throw <| IO.userError "unresolved universe"
      pure s!"s {i}"
    | .const n us =>
      unless ← shared base producer n do
        let some info := producer.find? n | throw <| IO.userError s!"missing {n}"
        if info.isUnsafe || info.isPartial || info matches .axiomInfo .. then
          throw <| IO.userError s!"unsafe, partial or axiomatic declaration {n}"
        let some body := info.value? (allowOpaque := true) | throw <| IO.userError s!"missing body {n}"
        if body.hasSorry then throw <| IO.userError s!"unfinished proof in {n}: sorry is forbidden"
        let body := body.instantiateLevelParams info.levelParams us
        -- Keep the statement of a lemma in a proof. Without it the kernel has to infer it again,
        -- which can take longer than its limit.
        let body := if runtime.isSome && info matches .thmInfo .. then
          mkApp2 (mkConst ``id [.zero]) (info.type.instantiateLevelParams info.levelParams us) body else body
        let i ← sub body
        modify fun t => {t with ids := t.ids.insert e i}
        return i
      let mut row := s!"c {n.toString false}"
      for u in us do
        let some i := u.toNat | throw <| IO.userError "unresolved universe"
        row := row ++ s!" {i}"
      pure row
    | _ => throw <| IO.userError s!"unsupported term {e}"
  let t ← get
  if let some i := t.encoded[row]? then
    set {t with ids := t.ids.insert e i}
    return i
  let i := t.rows.size
  set (⟨t.ids.insert e i, t.rows.push row, t.encoded.insert row i⟩ : Table)
  return i

end PCC.Producer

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

partial def pack (base producer : Environment) (runtime : Option Nat) (e : Expr) : Pack Nat := do
  if let some i := (← get).ids[e]? then return i
  let sub := pack base producer runtime
  let row ← match e with
    | .app f x => pure s!"a {← sub f} {← sub x}"
    | .lam _ t b _ => pure s!"l {← sub t} {← sub b}"
    | .forallE _ t b _ => pure s!"p {← sub t} {← sub b}"
    | .letE _ t v b _ => pure s!"d {← sub t} {← sub v} {← sub b}"
    | .bvar i => pure s!"b {i}"
    | .lit (.natVal n) =>
      -- Keep small constants literal even if they coincide with the runtime.
      if n > 255 && runtime == some n then pure "r" else pure s!"n {n}"
    | .proj n i x => pure s!"j {n.toString false} {i} {← sub x}"
    | .mdata _ x => return ← sub x
    | .sort u =>
      let some i := u.toNat | throw <| IO.userError "unresolved universe"
      pure s!"s {i}"
    | .const n us =>
      if !base.contains n then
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

import Std
import Lean.Elab.BuiltinTerm
import Lean.Environment
import Lean.Util.FoldConsts

/- Shared expression tables and guard instructions. The verifier chooses
   the model, goal and size bounds. No producer modules are imported.

   The first two imports are those of Bytecode.lean. A model that the checker loads is compared with
   the constants that the checker has itself. These stay the same with and without a compiled model. -/
open Lean
namespace PCC

def nat (s : String) : Option Nat := do
  let n ← s.toNat?
  guard (toString n == s)
  return n

def small (s : String) : Option Nat := do
  let n ← nat s
  guard (n ≤ 8)
  return n

/-- The declaration that this term refers to by itself, not counting its parts. -/
def reference? : Expr → Option Name
  | .const n _ | .proj n _ _ => some n
  | _ => none

-- Rules stay readable. Proofs can be longer, see composition.MAX_PROOF.
def proofBytes := 1048576
def proofRows := 65536

def decode (rows : List String) (runtime : Option Expr := none)
    (maxRows : Nat := 16384) : Option (Array Expr) := do
  guard (rows.length ≤ maxRows)
  let mut terms : Array Expr := #[]
  for row in rows do
    guard (row.utf8ByteSize ≤ 1300)
    let ref := fun i => (nat i).bind (fun j => terms[j]?)
    let term ← match row.splitOn " " with
      | ["a", f, x] => pure <| mkApp (← ref f) (← ref x)
      | ["l", t, b] => pure <| mkLambda .anonymous .default (← ref t) (← ref b)
      | ["p", t, b] => pure <| mkForall .anonymous .default (← ref t) (← ref b)
      | ["d", t, v, b] => pure <| mkLet .anonymous (← ref t) (← ref v) (← ref b)
      | ["b", i] =>
        let j ← nat i
        guard (j ≤ 16384)
        pure <| mkBVar j
      -- Only the proof decoder supplies this runtime: the bytes as one number, or as the ByteArray of a
      -- predicate-v2 rule. Predicates are closed.
      | ["r"] => runtime
      | ["n", n] => pure <| mkRawNatLit (← nat n)
      | ["s", i] => pure <| mkSort (Level.ofNat (← small i))
      | ["j", n, i, x] => pure <| mkProj n.toName (← small i) (← ref x)
      | "c" :: n :: us =>
        guard (us.length ≤ 8)
        pure <| mkConst n.toName (← us.mapM fun i => do pure <| Level.ofNat (← small i))
      | _ => none
    terms := terms.push term
  return terms

-- The verifier runs in the environment that also holds the model. Its own
-- modules are not part of any model, so no rule or proof may refer to them.
def verifierModules : List Name := [`PccCodec, `Predicate, `PccModel, `Verify]

-- Inspect the entire dependency closure, including helper theorem bodies.
partial def audit (env : Kernel.Environment) (n : Name) : StateT NameSet IO Unit := do
  if (← get).contains n then return
  modify (·.insert n)
  if let some i := env.const2ModIdx[n]? then
    if env.header.moduleNames[i.toNat]?.any verifierModules.contains then
      throw <| IO.userError s!"constant {n} belongs to the verifier"
  let some ci := env.find? n | throw <| IO.userError s!"missing constant {n}"
  if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe constant {n}"
  if ci matches .axiomInfo .. then
    unless [`propext, `Classical.choice, `Quot.sound].contains n do
      throw <| IO.userError s!"forbidden axiom {n}"
  for dep in ci.getUsedConstantsAsSet do audit env dep

def readTable (path : String) (limit : Nat := 262144) : IO (String × List String) := do
  let data ← IO.FS.withFile path .read fun handle => handle.read (limit + 1).toUSize
  let some text := String.fromUTF8? data | throw <| IO.userError "invalid UTF-8 table"
  unless data.size ≤ limit && text.endsWith "\n" do
    throw <| IO.userError "invalid table size or terminator"
  let header :: rows := (text.dropEnd 1).toString.splitOn "\n" | throw <| IO.userError "empty table"
  return (header, rows)

def bindInputs (count : Nat) (body : Expr) : Expr :=
  (List.range count).foldl (fun t _ => mkForall .anonymous .default (mkConst `Nat) t) body

-- The certificate proves the evaluator correct for ALL values, in the order
-- committed by the predicate. No observation from a publisher enters the goal.
def evaluationGoal (policy evaluator : Expr) (count : Nat) : Expr :=
  let args := ((List.range count).reverse.map mkBVar).toArray
  let result := mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Bool)
    (mkAppN evaluator args) (mkConst `Bool.true)
  bindInputs count (mkApp2 (mkConst `Iff) (mkAppN (policy.liftLooseBVars 0 count) args) result)

def addTheorem (env : Kernel.Environment) (name : Name) (goal proof : Expr) :
    IO Kernel.Environment := do
  let decl := Declaration.thmDecl {name, levelParams := [], type := goal, value := proof}
  let .ok checked := env.addDeclCore 5000000 8192 decl none
    | throw <| IO.userError "kernel rejected proof"
  discard <| (audit checked name).run {}
  return checked

def checkTheorem (base : Kernel.Environment) (goal proof : Expr) : IO Unit := do
  discard <| addTheorem base `_pcc.answer goal proof

-- Tiny postfix language for wallet builds. The extractor is only a hint.
-- Reconstruct the evaluator from the exact string being shipped, then
-- require the original certificate to prove that evaluator correct too.
private def operand (arity : Nat) (e : Expr) : IO String := do
  if let .bvar i := e then
    if i < arity then return toString (arity - 1 - i)
  if e.rawNatLit? == some 0 ||
      (e.isAppOfArity ``OfNat.ofNat 3 && e.getAppArgs[1]!.rawNatLit? == some 0) then
    return "z"
  throw <| IO.userError "expected an input or zero"

private def emitGuard (arity : Nat) (e : Expr) : Nat → IO String
  | 0 => throw <| IO.userError "guard too deep"
  | fuel + 1 => do
    if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 then
      let left ← emitGuard arity e.appFn!.appArg! fuel
      let right ← emitGuard arity e.appArg! fuel
      return left ++ right ++ (if e.isAppOf ``And then "&" else "|")
    if e.isAppOfArity ``Eq 3 || e.isAppOfArity ``Ne 3 then
      let x ← operand arity e.appFn!.appArg!
      let y ← operand arity e.appArg!
      return x ++ y ++ (if e.isAppOf ``Eq then "=" else "!")
    throw <| IO.userError "expected equality, inequality, conjunction or disjunction"

def programFor (arity : Nat) (evaluator : Expr) : IO String := do
  let mut body := evaluator
  for _ in [:arity] do
    let .lam _ _ next _ := body | throw <| IO.userError "expected scalar arguments"
    body := next
  unless body.isAppOfArity ``Decidable.decide 2 do
    throw <| IO.userError "expected decide"
  emitGuard arity body.appFn!.appArg! 6

private inductive Item where
  | word (value : Expr)
  | test (prop inst : Expr)

def readProgram (arity : Nat) (program : String) : IO Expr := do
  let mut stack : List Item := []
  for op in program.toList do
    if op == 'z' then
      stack := .word (mkRawNatLit 0) :: stack
    else if op.isDigit && op.toNat - 48 < arity then
      stack := .word (mkBVar (arity - 1 - (op.toNat - 48))) :: stack
    else if op == '=' || op == '!' then
      let .word y :: .word x :: rest := stack | throw <| IO.userError "expected two words"
      let eq := mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Nat) x y
      let inst := mkApp2 (mkConst `instDecidableEqNat) x y
      if op == '=' then
        stack := .test eq inst :: rest
      else
        let ne := mkApp3 (mkConst `Ne [.succ .zero]) (mkConst `Nat) x y
        stack := .test ne (mkApp2 (mkConst `instDecidableNot) eq inst) :: rest
    else if op == '&' || op == '|' then
      let .test q j :: .test p i :: rest := stack | throw <| IO.userError "expected two tests"
      let prop := mkApp2 (mkConst (if op == '&' then `And else `Or)) p q
      let dec := if op == '&' then `instDecidableAnd else `instDecidableOr
      stack := .test prop (mkApp4 (mkConst dec) p q i j) :: rest
    else throw <| IO.userError "unknown instruction"
  let [.test prop inst] := stack | throw <| IO.userError "expected one result"
  let body := mkApp2 (mkConst `Decidable.decide) prop inst
  return (List.range arity).foldl (fun t _ => mkLambda .anonymous .default (mkConst `Nat) t) body

end PCC

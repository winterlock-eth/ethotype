import Lean
import PccCodec
open Lean PCC

private def checkedDef (base : Kernel.Environment) (name : Name) (ty body : Expr) : IO Unit := do
  let decl := Declaration.defnDecl {
    name, levelParams := [], type := ty, value := body, hints := .abbrev, safety := .safe }
  let .ok env := base.addDeclCore 5000000 8192 decl none
    | throw <| IO.userError s!"kernel rejected {name}"
  discard <| (audit env name).run {}

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base := (← importModules #[{module := `Model}] {}).toKernelEnv
  if (base.find? `Deployment.certificate).isSome || (base.find? `Deployment.lifecycle).isSome then
    throw <| IO.userError "unexpected producer declaration"
  let (header, ruleRows) ← readTable "property.expr"
  unless header == "predicate-v1 storage:0 wallet:signer" do throw <| IO.userError "wrong inputs"
  let some rule := (decode ruleRows).bind (·.back?) | throw <| IO.userError "invalid rule"
  let ty := mkForall .anonymous .default (mkConst `ByteArray) (bindInputs 2 (mkSort .zero))
  checkedDef base `Wallet.property ty rule
  let (h, rows) ← readTable "proof.expr" (1536 * 1024)
  let ["lifecycle-v1", idx] := h.splitOn " " | throw <| IO.userError "invalid header"
  let some terms := decode rows (maxRows := 114688) | throw <| IO.userError "invalid proof table"
  let some evaluator := (nat idx).bind (fun i => terms[i]?) | throw <| IO.userError "missing evaluator"
  let some proof := terms.back? | throw <| IO.userError "missing proof"
  checkedDef base `Wallet.evaluate (bindInputs 2 (mkConst `Bool)) evaluator
  -- Compare the small evaluator directly with the reconstructed guard.
  let ty := bindInputs 2 (mkConst `Bool)
  let same := mkApp2 (mkConst `Eq [.succ .zero]) ty evaluator
  let refl := mkApp2 (mkConst `Eq.refl [.succ .zero]) ty evaluator
  let program ← programFor 2 evaluator
  let rebuilt ← readProgram 2 program
  checkTheorem base (mkApp same rebuilt) refl
  let wrong ← readProgram 2 "01="
  let bad := Declaration.thmDecl {
    name := `Wallet.bad, levelParams := [], type := mkApp same wrong, value := refl }
  let .error (.declTypeMismatch ..) := base.addDeclCore 5000000 8192 bad none
    | throw <| IO.userError "expected a type mismatch for the weaker predicate"
  let runtime ← IO.FS.readBinFile "runtime.bin"
  let code := mkApp (mkConst `ByteArray.mk) (toExpr runtime.data)
  let policy := mkApp rule code
  let goal := evaluationGoal policy evaluator 2
  -- Bind that same evaluator to the full rule and exact runtime in one kernel check.
  let claim := Declaration.thmDecl {
    name := `Wallet.payment, levelParams := [], type := goal, value := proof }
  let checked ← match base.addDeclCore 20000000 8192 claim none with
    | .ok env => pure env
    | .error .deterministicTimeout => throw <| IO.userError "payment proof exceeded kernel budget"
    | .error _ => throw <| IO.userError "kernel rejected payment proof"
  discard <| (audit checked `Wallet.payment).run {}
  IO.FS.writeFile "checked.program" program

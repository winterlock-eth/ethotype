import PccPack
import Predicate
open Lean PCC.Producer

-- A developer supplies one closed theorem in a locally compiled Proof module.
private def certificate (env : Environment) (inputs : PCC.Inputs) (refs : List String) :
    IO (String × Expr) := do
  let some (.thmInfo info) := env.find? `certificate
    | throw <| IO.userError "expected theorem certificate"
  let target := mkApp (mkConst `Target.property) (mkConst `Target.runtime)
  let evaluator ← if inputs.count > 0 then do
    let some (.defnInfo f) := env.find? `evaluate
      | throw <| IO.userError "expected def evaluate"
    let ty := PCC.bindInputs inputs.count (mkConst `Bool)
    unless f.levelParams.isEmpty && (Kernel.isDefEq env {} f.type ty).toOption == some true do
      throw <| IO.userError "evaluate must take each scalar input and return Bool"
    pure (some (mkConst `evaluate))
  else pure none
  let (sign, goal) ← if !refs.isEmpty then do
    let ids ← PCC.premiseIndices refs inputs.codes
    let premises := (List.range refs.length).map fun i => mkConst (Name.str `Target s!"p{i}")
    let goal ← PCC.linkGoal (mkConst `Target.property) (mkConst `Target.runtime)
      inputs premises ids evaluator
    pure ("LINK", goal)
  else if let some f := evaluator then
    pure ("EVAL", PCC.evaluationGoal target f inputs.count)
  else if info.type.isAppOf `Not then
    pure ("FAIL", mkApp (mkConst `Not) target)
  else pure ("PASS", target)
  unless info.levelParams.isEmpty && (Kernel.isDefEq env {} info.type goal).toOption == some true do
    throw <| IO.userError "certificate does not prove the selected goal"
  return (sign, mkConst `certificate)

private def write (base env : Environment) (header : String) (term : Expr) (path : String)
    (runtime : Option Nat := none) (evaluated := false) (refs : List String := []) : IO Unit := do
  let (header, start) ← if evaluated then do
    let (index, table) ← (pack base env runtime (mkConst `evaluate)).run {}
    pure (String.intercalate " " (header :: toString index :: refs), table)
  else if !refs.isEmpty then pure (String.intercalate " " (header :: "-" :: refs), {})
  else pure (header, {})
  let (_, t) ← (pack base env runtime term).run start
  IO.FS.writeFile path (String.intercalate "\n" (header :: t.rows.toList) ++ "\n")

def produce (args : List String) : IO Unit := do
  if let ["author", name, header, path] := args then
    let base ← importModules #[{module := `ExitModel}] {}
    let count := (← PCC.inputShape header).arity
    let env ← importModules #[{module := `Question}] {}
    let some (.defnInfo info) := env.find? name.toName
      | throw <| IO.userError s!"expected def {name}"
    unless info.levelParams.isEmpty && (Kernel.isDefEq env {} info.type (PCC.predicateType count)).toOption == some true do
      throw <| IO.userError "predicate arguments must match declared inputs (two Nats for code:SLOT), returning Prop"
    return ← write base env header (mkConst name.toName) path
  let (runtime, digest, refs, path) ← match args with
    | ["certificate", runtime, digest, path] => pure (runtime, digest, [], path)
    | "link" :: runtime :: digest :: rest => do
      unless 2 ≤ rest.length && rest.length ≤ 9 do throw <| IO.userError "expected 1–8 premise references and output path"
      pure (runtime, digest, rest.dropLast, rest.getLast!)

    | _ => throw <| IO.userError "expected certificate or link proof arguments"
  let (header, _) ← PCC.readTable "predicate.expr"
  let inputs ← PCC.inputShape header
  if inputs.codes > 0 && refs.isEmpty then
    throw <| IO.userError "code inputs require a link certificate"
  let model := if refs.isEmpty then `ExitModel else `Bytecode
  let base ← importModules #[{module := model}] {}
  let code ← PCC.readRuntime runtime
  let env ← importModules #[{module := `Proof}] {}
  let (sign, proof) ← certificate env inputs refs
  write base env s!"proof-v2 {sign} {code.size} {digest}" proof path (some code.bytes)
    (inputs.count > 0) refs

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  produce args

import PccPack
import Predicate
import PccModel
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
    (runtime : Option Nat := none) (evaluated := false) (refs : List String := []) : IO Table := do
  let (header, start) ← if evaluated then do
    let (index, table) ← (pack base env runtime (mkConst `evaluate)).run {}
    pure (String.intercalate " " (header :: toString index :: refs), table)
  else if !refs.isEmpty then pure (String.intercalate " " (header :: "-" :: refs), {})
  else pure (header, {})
  let (_, t) ← (pack base env runtime term).run start
  IO.FS.writeFile path (String.intercalate "\n" (header :: t.rows.toList) ++ "\n")
  return t

-- What rules need apart from their model: the contract, logic, numbers and lists.
private def basics : List Name := [
  `Demo.Code.read, `Demo.Code.boundary, `And, `Or, `Not, `Iff, `Exists, `Eq, `Ne, `ite, `dite, `Bool.and, `Bool.or,
  `Bool.not, `Option, `Option.isSome, `Prod, `LT.lt, `LE.le, `GT.gt, `GE.ge, `OfNat.ofNat, `HAdd.hAdd, `HSub.hSub,
  `HMul.hMul, `HDiv.hDiv, `HMod.hMod, `HPow.hPow, `HAnd.hAnd, `HShiftLeft.hShiftLeft, `HShiftRight.hShiftRight,
  `BEq.beq, `Decidable.decide, `Membership.mem, `GetElem.getElem, `List.length, `List.map, `List.filter, `List.all,
  `List.any, `List.contains, `List.range, `instLTNat, `instLENat, `instOfNatNat, `instHAdd, `instAddNat, `instHSub,
  `instSubNat, `instHMul, `instMulNat, `instHDiv, `Nat.instDiv, `instHMod, `Nat.instMod, `instHPow, `instPowNat,
  `instNatPowNat, `instHAndOfAndOp, `Nat.instAndOp, `instHShiftLeftOfShiftLeft, `Nat.instShiftLeft,
  `instHShiftRightOfShiftRight, `Nat.instShiftRight, `instBEqOfDecidableEq, `Nat.decLt, `Nat.decLe,
  `instDecidableEqNat, `instDecidableEqBool, `instDecidableAnd, `instDecidableOr, `instDecidableNot,
  `List.instMembership, `List.instGetElemNatLtLength]

-- Everything that a model file defines, apart from its theorems, and the basics. An export adds what
-- these need. A rule may use nothing else, see PCC.Model.covers.
private def definitions (model : Name) : IO Unit := do
  let env ← importModules #[{module := model}, {module := `Bytecode}] {}
  let some i := env.getModuleIdx? model | throw <| IO.userError "missing model"
  let own := env.header.moduleData[i]!.constants.toList.filter fun info =>
    -- Notation and tactics of the author have no place in the meaning of a rule.
    let syntactic := info.type.getUsedConstants.any (`Lean).isPrefixOf
    (info matches .defnInfo _ | .inductInfo _) && !info.isUnsafe && !info.isPartial && !syntactic
  if own.isEmpty then throw <| IO.userError s!"{model}.lean defines nothing"
  for name in own.map (·.name) ++ basics do
    unless env.contains name do throw <| IO.userError s!"missing {name}"
    IO.println (name.toString false)

-- The environment that checks this rule or proof. The packer spells out everything else.
-- `definitions` is the export of the author's own model.
private def installed (definitions : Option String) (producer : Environment) : IO Environment := do
  let some path := definitions | importModules #[{module := `ExitModel}] {}
  try discard <| PCC.Model.load producer.toKernelEnv path
  catch e => throw <| IO.userError s!"The Lean source of the model differs from the definitions that the rule pins. {e}"
  let base ← importModules #[{module := `Bytecode}] {}
  return Environment.ofKernelEnv (← PCC.Model.load base.toKernelEnv path).1

private def produce (own : Option String) (args : List String) : IO Unit := do
  if let ["definitions", model] := args then return ← definitions model.toName
  if let ["author", name, header, path] := args then
    let count := (← PCC.inputShape header).arity
    let env ← importModules #[{module := `Question}] {}
    let base ← installed own env
    let some (.defnInfo info) := env.find? name.toName
      | throw <| IO.userError s!"expected def {name}"
    unless info.levelParams.isEmpty && (Kernel.isDefEq env {} info.type (PCC.predicateType count)).toOption == some true do
      throw <| IO.userError "predicate arguments must match declared inputs (two Nats for code:SLOT), returning Prop"
    let rule := mkConst name.toName
    let table ← write base env header rule path
    if own.isSome then
      -- A rule that needs nothing from the author's model keeps the CID it would have without one.
      let without ← installed none env
      let mut needed := false
      for (e, _) in table.ids do
        if let some n := PCC.reference? e then
          if base.contains n && origin without n != origin env n then needed := true
      if needed then IO.println "MODEL" else discard <| write without env header rule path
    return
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
  let code ← PCC.readRuntime runtime
  let env ← importModules #[{module := `Proof}] {}
  let base ← if refs.isEmpty then installed own env else importModules #[{module := `Bytecode}] {}
  let (sign, proof) ← certificate env inputs refs
  discard <| write base env s!"proof-v2 {sign} {code.size} {digest}" proof path (some code.bytes)
    (inputs.count > 0) refs

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | "--model" :: own :: rest => produce (some own) rest
  | _ => produce none args

import Predicate
import PccModel
import Lean.PrettyPrinter
open Lean PCC

-- Importing the model a second time would cost more than checking most proofs.
-- `check` lets Lean import it once, before this module, and keeps the result here.
initialize imported : IO.Ref (Option Environment) ← IO.mkRef none

elab "keepImports%" : term => do
  imported.set (← getEnv).importEnv?
  return mkConst ``Unit.unit

private def codeTerm (code : Demo.Code) :=
  mkApp2 (mkConst `Demo.Code.mk) (mkRawNatLit code.size) (mkRawNatLit code.bytes)

private structure Evidence where
  sign : String
  extra : List String
  terms : Array Expr
  proof : Expr

private def readEvidence (path : String) (code : Demo.Code) (digest : String)
    (linked := false) : IO Evidence := do
  let (header, rows) ← readTable path proofBytes
  -- Each of up to eight references adds a selector and a predicate CID.
  unless header.utf8ByteSize ≤ (if linked then 714 else 90) do
    throw <| IO.userError "invalid proof header"
  let "proof-v2" :: sign :: size :: hash :: extra := header.splitOn " "
    | throw <| IO.userError "invalid proof header"
  unless size == toString code.size && hash == digest do
    throw <| IO.userError "invalid proof header"
  let some terms := decode rows (some code.bytes) proofRows | throw <| IO.userError "invalid expression table"
  let some proof := terms.back? | throw <| IO.userError "missing proof"
  return ⟨sign, extra, terms, proof⟩

-- Check the evaluator as a closed definition before using it under any binders.
private def Evidence.evaluator (data : Evidence) (base : Kernel.Environment)
    (count : Nat) (index : String) : IO Expr := do
  let some value := (nat index).bind (fun i => data.terms[i]?)
    | throw <| IO.userError "invalid evaluator"
  let decl := Declaration.defnDecl {
    name := `_pcc.evaluate, levelParams := [], type := bindInputs count (mkConst `Bool),
    value, hints := .abbrev, safety := .safe }
  let .ok checked := base.addDeclCore 5000000 8192 decl none
    | throw <| IO.userError "kernel rejected evaluator"
  discard <| (audit checked `_pcc.evaluate).run {}
  return value

private def evaluateInputs (base : Kernel.Environment) (evaluator : Expr) (count : Nat)
    (values : List String) : IO String := do
  unless values.length == count do throw <| IO.userError "missing or extra inputs"
  let observed ← values.mapM fun v => do
    unless v.utf8ByteSize ≤ 78 do throw <| IO.userError "oversized input"
    let some n := nat v | throw <| IO.userError "invalid input"
    unless n < 2^256 do throw <| IO.userError "oversized input"
    pure (mkRawNatLit n)
  let test := mkAppN evaluator observed.toArray
  -- Kernel reduction only. Stuck terms and timeouts never imply FAIL.
  for (result, label) in [(`Bool.true, "PASS"), (`Bool.false, "FAIL")] do
    let eq := mkApp3 (mkConst `Eq [.succ .zero]) (mkConst `Bool) test (mkConst result)
    let refl := mkApp2 (mkConst `Eq.refl [.succ .zero]) (mkConst `Bool) (mkConst result)
    let answer := Declaration.thmDecl {
      name := `_pcc.result, levelParams := [], type := eq, value := refl }
    if let .ok _ := base.addDeclCore 5000000 8192 answer none then
      return label
  throw <| IO.userError "evaluator did not reduce to a Boolean"

private def verify (base : Kernel.Environment) (args : List String) : IO Unit := do
  let action :: predicate :: runtime :: digest :: path :: values := args
    | throw <| IO.userError "expected predicate, runtime, digest, proof and inputs"
  unless action == "verify" || action == "validate" || action == "prepare" do throw <| IO.userError "invalid operation"
  let (rule, inputs) ← readPredicate base predicate
  if inputs.codes > 0 then throw <| IO.userError "code:SLOT requires link verification"
  let code ← readRuntime runtime
  let data ← readEvidence path code digest
  let policy := mkApp rule (codeTerm code)
  if inputs.count == 0 then
    unless action != "prepare" && data.extra.isEmpty && values.isEmpty && (data.sign == "PASS" || data.sign == "FAIL") do
      throw <| IO.userError "unexpected inputs or proof type"
    checkTheorem base (if data.sign == "PASS" then policy else mkApp (mkConst `Not) policy) data.proof
    return ← IO.println data.sign
  let [index] := data.extra | throw <| IO.userError "missing evaluator index"
  unless data.sign == "EVAL" do throw <| IO.userError "expected evaluator proof"
  let evaluator ← data.evaluator base inputs.count index
  checkTheorem base (evaluationGoal policy evaluator inputs.count) data.proof
  if action == "prepare" then
    let program ← programFor inputs.count evaluator
    let rebuilt ← readProgram inputs.count program
    checkTheorem base (evaluationGoal policy rebuilt inputs.count) data.proof
    return ← IO.println s!"PROGRAM {program}"
  if action == "validate" then return ← IO.println "CHECKED"
  IO.println (← evaluateInputs base evaluator inputs.count values)

private def readDigest (path : String) : IO String := do
  let raw ← IO.FS.withFile path .read fun handle => handle.read 65
  let some digest := String.fromUTF8? raw | throw <| IO.userError "invalid runtime digest"
  unless raw.size == 64 && digest.toList.all (fun c => c.isHexDigit && !c.isUpper) do
    throw <| IO.userError "invalid runtime digest"
  return digest

private def linkInfo (base : Kernel.Environment) (inputs : Inputs) (data : Evidence) :
    IO (Option Expr × List (List Nat)) := do
  let index :: refs := data.extra | throw <| IO.userError "missing link metadata"
  unless data.sign == "LINK" do throw <| IO.userError "expected LINK evidence"
  let ids ← premiseIndices refs inputs.codes
  if inputs.count == 0 then
    unless index == "-" do throw <| IO.userError "unexpected static evaluator"
    return (none, ids)
  return (some (← data.evaluator base inputs.count index), ids)

-- Publishing checks only the general theorem. No observed subject is required.
private def validateLink (base : Kernel.Environment) (file : String → String) : IO Unit := do
  let (rule, inputs) ← readPredicate base (file "predicate.expr")
  let code ← readRuntime (file "runtime.hex")
  let data ← readEvidence (file "evidence.pcc") code (← readDigest (file "digest")) true
  let (evaluator, refs) ← linkInfo base inputs data
  let premises ← refs.zipIdx.mapM fun (ids, i) => do
    let (p, shape) ← readPremise base (file s!"p{i}.expr")
    unless shape.codes + 1 == ids.length do throw <| IO.userError "premise code count mismatch"
    return p
  let goal ← linkGoal rule (codeTerm code) inputs premises refs evaluator
  checkTheorem base goal data.proof
  IO.println "CHECKED"

private structure Node where
  subjects : List Nat
  deps : List Nat

-- A child must appear earlier. Requiring every non-root node to have a parent
-- therefore also guarantees that the entire graph is reachable from the root.
private def readGraph (path : String) : IO (List Node) := do
  let (first, rest) ← readTable path
  unless rest.length < 32 do throw <| IO.userError "too many graph nodes"
  let nodes ← (first :: rest).zipIdx.mapM fun (line, i) => do
    let [subjects, edges] := line.splitOn " " | throw <| IO.userError "invalid graph row"
    let ids ← indices subjects 9 9
    unless ids.eraseDups == ids do throw <| IO.userError "repeated subject"
    let deps ← if edges == "-" then pure [] else indices edges i 8
    return Node.mk ids deps
  let used := nodes.flatMap (·.deps)
  unless (List.range rest.length).all (used.contains ·) do
    throw <| IO.userError "unreachable graph node"
  return nodes

private structure Subject where
  code : Demo.Code
  digest : String
  term : Expr

private structure Fact where
  subjects : List Nat
  rule : Expr
  proof : Expr

-- Check each generic theorem in isolation. Only the kernel application below
-- may refer to already verified facts, through the exact listed dependencies.
private def instantiate (base : Kernel.Environment) (node : Node) (rule : Expr)
    (inputs : Inputs) (data : Evidence) (codes : List Expr) (children : List Fact) :
    IO (Expr × Option Expr) := do
  let runtime :: others := codes | throw <| IO.userError "missing runtime"
  if children.isEmpty then
    unless data.sign == "PASS" && data.extra.isEmpty && inputs.arity == 0 do
      throw <| IO.userError "graph leaves require unconditional PASS evidence"
    checkTheorem base (mkApp rule runtime) data.proof
    return (data.proof, none)
  let (evaluator, refs) ← linkInfo base inputs data
  unless refs.length == children.length do throw <| IO.userError "wrong number of dependencies"
  for child in children, ids in refs do
    unless child.subjects == (← selectIndices node.subjects.toArray ids) do
      throw <| IO.userError "premise subject mismatch"
  let goal ← linkGoal rule runtime inputs (children.map (·.rule)) refs evaluator
  checkTheorem base goal data.proof
  let args := others ++ children.map (·.proof)
  return (mkAppN data.proof args.toArray, evaluator)

private def checkGraph (base : Kernel.Environment) (file : String → String) : IO Unit := do
  let nodes ← readGraph (file "graph")
  let some root := nodes.getLast? | throw <| IO.userError "empty graph"
  unless root.subjects == List.range root.subjects.length && !root.deps.isEmpty do
    throw <| IO.userError "expected a link over all subjects at the root"
  let subjects ← root.subjects.mapM fun j => do
    let code ← readRuntime (file s!"c{j}.hex")
    let digest ← readDigest (file s!"c{j}.digest")
    return Subject.mk code digest (codeTerm code)
  let mut facts : Array Fact := #[]
  let mut derived := base
  let mut result := none
  for node in nodes, i in [0:nodes.length] do
    let (rule, inputs) ← readPredicate base (file s!"n{i}.expr")
    unless node.subjects.length == inputs.codes + 1 do
      throw <| IO.userError "wrong number of subject codes"
    if i + 1 < nodes.length && inputs.count > 0 then
      throw <| IO.userError "scalar inputs are only allowed at the root"
    let selected ← selectIndices subjects.toArray node.subjects
    let runtime :: _ := selected | throw <| IO.userError "missing runtime"
    let data ← readEvidence (file s!"n{i}.pcc") runtime.code runtime.digest true
    let codes := selected.map (·.term)
    let children ← selectIndices facts node.deps
    let (proof, evaluator) ← instantiate base node rule inputs data codes children
    -- Store one checked theorem per node. A diamond reuses the same fact
    -- without expanding its complete proof at every parent.
    let goal := conclusion (← applyCodes rule codes) evaluator inputs.count
    let name := Name.str `_pcc s!"node{i}"
    derived ← addTheorem derived name goal proof
    facts := facts.push ⟨node.subjects, rule, mkConst name⟩
    result := some (inputs.count, evaluator)

  let some (count, evaluator) := result | throw <| IO.userError "missing root"
  let (first, rest) ← readTable (file "values")
  unless rest.length < 100 do throw <| IO.userError "too many input sets"
  let answers ← (first :: rest).mapM fun line => do
    if let some f := evaluator then
      evaluateInputs base f count (if line.isEmpty then [] else line.splitOn " ")
    else
      unless line.isEmpty do throw <| IO.userError "unexpected static inputs"
      pure "PASS"
  IO.println (String.intercalate "\n" answers)

private def verifyLink (base : Kernel.Environment) (dir : String) (validate : Bool) : IO Unit := do
  let file := fun (name : String) => (System.FilePath.mk dir / name).toString
  if validate then validateLink base file else checkGraph base file

-- Whether an installed model or the rule's own one defines this name.
-- Definitions that a rule brings along are the only ones without a module.
private def belongs (env : Environment) (name : Name) (models : List Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some i => env.header.moduleNames[i]?.any models.contains
  | none => env.contains name

-- Display only. Expand one application of a definition supplied by the
-- installed model, without unfolding arbitrary Lean library internals.
private def expandModel? (env : Environment) (model : Name) (rule : Expr) : Option Expr := do
  let .lam binder type body info := rule | none
  let .const name [] := body.getAppFn | none
  guard (belongs env name [model])
  let some (.defnInfo decl) := env.find? name | none
  return Expr.lam binder type (decl.value.beta body.getAppArgs) info

-- Look up a declaration directly. Never parse the supplied name as Lean code.
private def modelDefinition? (env : Environment) (name : Name) : Option DefinitionVal := do
  guard (belongs env name [`Bytecode, `ExitModel])
  let some (.defnInfo decl) := env.find? name | none
  return decl

private def inspectPredicate (env : Environment) (model : Name) (path : String)
    (requested : Option Name) : IO Unit := do
  let (predicate, _) ← readPredicate env.toKernelEnv path
  let rule := match predicate with
    | .lam _ type body info => Expr.lam `code type body info
    | e => e
  let opts := (default : Options).setBool `pp.funBinderTypes true
  let render := PrettyPrinter.ppExprLegacy env {} {} opts
  let mut text := (← render rule).pretty 90
  if let some expanded := expandModel? env model rule then
    text := text ++ "\n\n-- Unfolding the model definition\n" ++ (← render expanded).pretty 90
  if let some name := requested then
    let some decl := modelDefinition? env name
      | throw <| IO.userError "expected an installed model definition"
    let type := (← render decl.type).pretty 90
    let body := (← render decl.value).pretty 90
    text := text ++ s!"\n\ndef {decl.name} : {type} :=\n{body}"
  unless text.utf8ByteSize ≤ 262144 && text.toList.all (fun c =>
      c == '\n' || (c.toNat ≥ 32 && (c.toNat < 127 || c.toNat ≥ 160))) do
    throw <| IO.userError "unsafe or oversized display"
  IO.println text

def main (args : List String) : IO Unit := do
  let (definitions, args) := match args with
    | "--model" :: path :: rest => (some path, rest)
    | _ => (none, args)
  let label :: rest := args | throw <| IO.userError "missing model"
  let model ← match label with
    | "Bytecode" => pure `Bytecode
    | "ExitModel" => pure `ExitModel
    | _ => throw <| IO.userError "unsupported model"
  let some env ← imported.get | throw <| IO.userError "missing model environment"
  -- `audit` relies on this. Only the verifier itself may add anything to the model.
  unless env.header.moduleNames.toList.dropWhile (· != model) == model :: verifierModules do
    throw <| IO.userError "unexpected modules beside the model"
  let env ← match definitions with
    | some path => pure <| Environment.ofKernelEnv (← Model.load env.toKernelEnv path)
    | none => pure env
  let base := env.toKernelEnv
  match rest with
  | ["inspect", path] => inspectPredicate env model path none
  | ["inspect", path, name] => inspectPredicate env model path (some name.toName)
  | ["link-validate", dir] | ["link-check", dir] =>
    unless model == `Bytecode && definitions.isNone do throw <| IO.userError "link requires Bytecode model"
    verifyLink base dir (rest.head? == some "link-validate")
  | _ => verify base rest

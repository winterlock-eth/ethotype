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

private def codeTerm (code : Runtime) :=
  mkApp2 (mkConst `Demo.Code.mk) (mkRawNatLit code.size) (mkRawNatLit code.bytes)

private structure Evidence where
  sign : String
  extra : List String
  terms : Array Expr
  proof : Expr

-- `subject` is what the row `r` of the table stands for, if it is not the bytes as one number.
-- `library` is the CID of the uppermost library that was loaded for this proof. A proof-v3 names it after the
-- contract, and only such a proof is checked with a library.
private def readEvidence (path : String) (code : Runtime) (digest : String)
    (linked := false) (subject : Option Expr := none) (library : Option String := none) : IO Evidence := do
  let (header, rows) ← readTable path proofBytes
  -- Each of up to eight references adds a selector and a predicate CID. The CID of a library has 59 characters.
  unless header.utf8ByteSize ≤ (if linked then 714 else if header.startsWith "proof-v3 " then 150 else 90) do
    throw <| IO.userError "invalid proof header"
  let version :: sign :: size :: hash :: rest := header.splitOn " "
    | throw <| IO.userError "invalid proof header"
  let extra ← match version, rest, library with
    | "proof-v2", extra, none => pure extra
    | "proof-v2", _, some _ => throw <| IO.userError "A proof-v2 names no library, so none is loaded for it"
    | "proof-v3", named :: extra, some loaded =>
      unless named == loaded do throw <| IO.userError s!"The proof names the library {named}, and {loaded} was loaded"
      pure extra
    | "proof-v3", _, _ =>
      throw <| IO.userError <| if linked then "A proof-v3 cannot be a linked proof or a part of one yet"
        else "A proof-v3 names a library, and none was loaded"
    | _, _, _ => throw <| IO.userError "invalid proof header"
  unless size == toString code.size && hash == digest do
    throw <| IO.userError "invalid proof header"
  let some terms := decode rows (some (subject.getD (mkRawNatLit code.bytes))) proofRows
    | throw <| IO.userError "invalid expression table"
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

/- What a proof has to prove about this contract, apart from an evaluator that it brings along: the rule, applied
   to the contract. The kernel checks it on the model alone, before any library is read. A library declares only
   names that are new, so it gives no name in the statement a meaning. The few names that the checker writes
   around the statement are in the model or its base as well. -/
private def fixStatement (model : Kernel.Environment) (policy : Expr) (count : Nat) : IO Unit := do
  let decl := Declaration.defnDecl {
    name := `_pcc.statement, levelParams := [], type := bindInputs count (mkSort .zero),
    value := policy, hints := .abbrev, safety := .safe }
  -- On a thread of its own, so that the proof has the budget that it has without a library.
  let checking ← IO.asTask (prio := .dedicated) do
    return (model.addDeclCore 5000000 8192 decl none).toOption.isSome
  unless (← IO.ofExcept (← IO.wait checking)) do
    throw <| IO.userError "kernel rejected the statement about this contract"
  for n in [`Not, `Iff, `Eq, `Eq.refl, `Bool, `Bool.true, `Bool.false, `Nat] do
    unless (model.find? n).isSome do throw <| IO.userError s!"The model and its base lack {n}"

/-- The libraries of a proof-v3, from the lowest one upwards, the model in several parts that they are loaded on,
    and the checker's own environment. -/
private structure Shelf where
  libraries : List Model.Library := []
  model : Option Model.Stack := none
  ours : Kernel.Environment

/-- The model with the libraries on it. The kernel replays each one on a thread of its own, unless an earlier
    check kept it as a module, see `Model.Stack.shelve`. -/
private def Shelf.load (shelf : Shelf) : IO Kernel.Environment := do
  let some model := shelf.model | throw <| IO.userError "A library needs a model in several parts"
  return (← shelf.libraries.foldlM (init := model) (Model.Stack.shelve shelf.ours)).env

private def verify (base : Kernel.Environment) (shelf : Shelf) (args : List String) : IO Unit := do
  let action :: predicate :: runtime :: digest :: path :: values := args
    | throw <| IO.userError "expected predicate, runtime, digest, proof and inputs"
  unless action == "verify" || action == "validate" || action == "prepare" do throw <| IO.userError "invalid operation"
  let (rule, inputs) ← readPredicate base predicate
  if inputs.codes > 0 then throw <| IO.userError "code:SLOT requires link verification"
  let code ← readRuntime runtime (empty := inputs.bytes)
  -- A rule about plain bytes gets them as one closed term, and its proof names that term with `r`.
  let subject := if inputs.bytes then some (bytesTerm code) else none
  let data ← readEvidence path code digest (subject := subject) (library := shelf.libraries.getLast?.map (·.cid))
  let policy := mkApp rule (subject.getD (codeTerm code))
  -- The rule and the statement are fixed on the model. Only now the libraries are read, and the proof is
  -- checked with them. A proof-v2 has none and is checked on the model, as before.
  let model := base
  let base ← if shelf.libraries.isEmpty then pure model else do
    if action == "prepare" then throw <| IO.userError "A proof-v3 cannot be prepared yet"
    fixStatement model policy inputs.count
    shelf.load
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
  let (rule, inputs) ← readLinked base (file "predicate.expr")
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
  code : Runtime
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
    let (rule, inputs) ← readLinked base (file s!"n{i}.expr")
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
-- Definitions that a rule brings along are the only ones without a module, or they are in the module that an
-- earlier check kept of them, which is then one of `models`.
private def belongs (env : Environment) (name : Name) (models : List Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some i => env.header.moduleNames[i]?.any models.contains
  | none => env.contains name

-- Spaces, line ends and marks for the direction of text could make a rule look like another one.
private def invisible (c : Char) : Bool :=
  [(0xAD, 0xAD), (0x61C, 0x61C), (0x1680, 0x1680), (0x180E, 0x180E), (0x2000, 0x200F), (0x2028, 0x202F), (0x205F, 0x206F),
    (0x3000, 0x3000), (0xFE00, 0xFE0F), (0xFEFF, 0xFEFF), (0xFFF0, 0xFFFB), (0xE0000, 0xE0FFF)].any
    fun (first, last) => first ≤ c.toNat && c.toNat ≤ last

-- Display only. Expand one application of a definition supplied by the
-- installed model, without unfolding arbitrary Lean library internals.
private def expandModel? (env : Environment) (models : List Name) (rule : Expr) : Option Expr := do
  let .lam binder type body info := rule | none
  let .const name [] := body.getAppFn | none
  guard (belongs env name models)
  let some (.defnInfo decl) := env.find? name | none
  return Expr.lam binder type (decl.value.beta body.getAppArgs) info

-- Look up a declaration directly. Never parse the supplied name as Lean code.
private def modelDefinition? (env : Environment) (name : Name) (kept : List Name) : Option DefinitionVal := do
  guard (belongs env name ([`Bytecode, `ExitModel] ++ kept))
  let some (.defnInfo decl) := env.find? name | none
  return decl

-- Instances with the usual meaning. The list only decides how much `show` prints.
private def usual : List Name := [`instLTNat, `instLENat, `instOfNatNat, `instHAdd, `instAddNat, `instHSub, `instSubNat,
  `instHMul, `instMulNat, `instHDiv, `Nat.instDiv, `instHMod, `Nat.instMod, `instHPow, `instPowNat, `instNatPowNat,
  `instHAndOfAndOp, `Nat.instAndOp, `instHShiftLeftOfShiftLeft, `Nat.instShiftLeft, `instHShiftRightOfShiftRight,
  `Nat.instShiftRight, `instBEqOfDecidableEq, `instDecidableEqNat, `List.instMembership, `List.instGetElemNatLtLength]

-- Whether the usual notation leaves out something that could change the meaning. Types can't. An instance
-- can, because it decides what a symbol such as < stands for. A proof of decidability can't either,
-- because every such proof for one statement gives the same answer. So a proof that the notation
-- leaves out is not read. One that it prints is read like everything else that a reader sees.
private partial def hides (env : Environment) (e : Expr) : Bool :=
  match e with
  | .const n _ => isPrivateName n
  | .app .. => e.withApp fun f args => hides env f || match f with
    | .const n _ => match env.find? n with
      | some info => Id.run do
        let mut type := info.type
        for arg in args do
          let .forallE _ t b bi := type | return true
          let decidable := t.getForallBody.getAppFn matches .const `Decidable _ | .const `DecidableEq _ | .const `DecidablePred _
          unless decidable && !bi.isExplicit do
            if hides env arg || !(bi.isExplicit || plain arg) then return true
          type := b
        return false
      | none => true
    | _ => args.any (hides env)
  | .lam _ t b _ | .forallE _ t b _ => hides env t || hides env b
  | .letE _ t v b _ => hides env t || hides env v || hides env b
  | .mdata _ b | .proj _ _ b => hides env b
  | _ => false
where
  plain : Expr → Bool
    | .const n _ => usual.contains n || (env.find? n matches some (.inductInfo _))
    | .sort _ => true
    | .app f x => plain f && (plain x || f.getAppFn.constName?.any usual.contains && (x matches .lit _ | .bvar _))
    | _ => false

-- `kept` are the modules of a model that came as data, if it has any.
private def inspectPredicate (env : Environment) (model : Name) (kept : List Name) (path : String)
    (requested : Option Name) : IO Unit := do
  let (predicate, _) ← readPredicate env.toKernelEnv path
  let rule := match predicate with
    | .lam _ type body info => Expr.lam `code type body info
    | e => e
  let opts := (default : Options).setBool `pp.funBinderTypes true |>.setBool `pp.privateNames true
    |>.setBool `pp.deepTerms true |>.setBool `pp.proofs true |>.set `pp.maxSteps 1000000
  let explicit := opts.setBool `pp.explicit true |>.setBool `pp.notation false |>.setBool `pp.fieldNotation false
  let render := fun (e : Expr) => do
    let text := (← PrettyPrinter.ppExprLegacy env {} {} opts e).pretty 90
    unless hides env e do return text
    return text ++ "\n\n-- The same with everything that the notation above leaves out\n"
      ++ (← PrettyPrinter.ppExprLegacy env {} {} explicit e).pretty 90
  let mut text ← render rule
  if let some expanded := expandModel? env (model :: kept) rule then
    text := text ++ "\n\n-- Unfolding the model definition\n" ++ (← render expanded)
  if let some name := requested then
    let some decl := modelDefinition? env name kept
      | throw <| IO.userError "expected an installed model definition"
    let type ← render decl.type
    let body ← render decl.value
    text := text ++ s!"\n\ndef {decl.name} : {type} :=\n{body}"
  unless text.utf8ByteSize ≤ 262144 && text.toList.all (fun c =>
      c == '\n' || (32 ≤ c.toNat && c.toNat < 127) || (160 < c.toNat && !invisible c)) do
    throw <| IO.userError "unsafe or oversized display"
  IO.println text

def main (args : List String) : IO Unit := do
  let (definitions, args) ← Model.Source.take args
  let label :: rest := args | throw <| IO.userError "missing model"
  let model ← match label with
    | "Bytecode" => pure `Bytecode
    | "ExitModel" => pure `ExitModel
    | _ => throw <| IO.userError "unsupported model"
  let some env ← imported.get | throw <| IO.userError "missing model environment"
  -- `audit` relies on this. Only the verifier itself may add anything to the model.
  unless env.header.moduleNames.toList.dropWhile (· != model) == model :: verifierModules do
    throw <| IO.userError "unexpected modules beside the model"
  let ours := env.toKernelEnv
  let (env, stack) ← match definitions with
    | some source =>
      let some predicate := rest[1]? | throw <| IO.userError "missing predicate"
      if source.large.isSome then
        -- The kernel gets the base and the model, and nothing of what this program has imported.
        let (stack, declared, base) ← Model.Stack.model ours source
        Model.covers declared predicate (some base)
        pure (Environment.ofKernelEnv stack.env, some stack)
      else
        let (loaded, declared) ← Model.load env.toKernelEnv source.path
        Model.covers declared predicate
        -- The checker itself writes the bytes of a contract for such a rule. The model declares that too.
        if (← inputShape (← readTable predicate).1).bytes then
          if let some n := bytesNames.find? (!declared.contains ·) then
            throw <| IO.userError <| s!"The rule takes plain bytes, but its model does not declare {n}. " ++
              "Use ByteArray in a definition of the model file too"
        pure (Environment.ofKernelEnv loaded, none)
    | none => pure (env, none)
  let base := env.toKernelEnv
  -- A library belongs to a proof. A rule is read, checked and shown without one.
  let shelf : Shelf := { libraries := (definitions.map (·.libraries)).getD [], model := stack, ours }
  if !shelf.libraries.isEmpty && rest.head? == some "inspect" then
    throw <| IO.userError "A rule is shown without a library"
  let kept := ((stack.bind (·.modules)).getD #[]).toList
  match rest with
  | ["inspect", path] => inspectPredicate env model kept path none
  | ["inspect", path, name] => inspectPredicate env model kept path (some name.toName)
  | ["link-validate", dir] | ["link-check", dir] =>
    unless model == `Bytecode && definitions.isNone do throw <| IO.userError "link requires Bytecode model"
    verifyLink base dir (rest.head? == some "link-validate")
  | _ => verify base shelf rest

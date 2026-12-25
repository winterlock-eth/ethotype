import PccCodec
import Lean.Data.Json

/- Load the Lean definitions that a rule pins by its CID. They arrive as data in the
   lean4export 3.1 format. Every declaration that the installed Lean also has must be the
   same. Everything else is checked by the kernel, and nothing may add an axiom. The file
   declares everything that it uses, and a rule uses nothing else. So a rule means exactly
   what its pinned definitions say, whoever wrote them and whatever Lean comes later. -/
open Lean
namespace PCC.Model

structure Tables where
  names : Std.HashMap Nat Name := {(0, .anonymous)}
  levels : Std.HashMap Nat Level := {(0, .zero)}
  exprs : Std.HashMap Nat Expr := {}
  -- What the kernel may spend. Lean counts it over the whole load, not for each declaration.
  budget : USize := 5000000

abbrev Parse := Except String

private def nat (j : Json) (key : String) : Parse Nat := do (← j.getObjVal? key).getNat?

private def list (j : Json) (key : String) : Parse (List Json) := do
  return (← (← j.getObjVal? key).getArr?).toList

variable (t : Tables)

private def Tables.name (j : Json) : Parse Name := do
  let some n := t.names[← j.getNat?]? | throw "unknown name"
  return n

private def Tables.level (j : Json) : Parse Level := do
  let some l := t.levels[← j.getNat?]? | throw "unknown level"
  return l

private def Tables.expr (j : Json) (key : String) : Parse Expr := do
  let some e := t.exprs[← nat j key]? | throw "unknown expression"
  return e

private def Tables.namesOf (j : Json) (key : String) : Parse (List Name) := do (← list j key).mapM t.name

private def Tables.newName (row : Json) : Parse Name := do
  if let .ok s := row.getObjVal? "str" then
    return .str (← t.name (← s.getObjVal? "pre")) (← (← s.getObjVal? "str").getStr?)
  let n ← row.getObjVal? "num"
  return .num (← t.name (← n.getObjVal? "pre")) (← nat n "i")

private def Tables.newLevel (row : Json) : Parse Level := do
  if let .ok l := row.getObjVal? "succ" then return .succ (← t.level l)
  if let .ok n := row.getObjVal? "param" then return .param (← t.name n)
  let (make, args) ← match row.getObjVal? "max" with
    | .ok args => pure (Level.max, args)
    | _ => pure (Level.imax, ← row.getObjVal? "imax")
  let #[a, b] ← args.getArr? | throw "expected two levels"
  return make (← t.level a) (← t.level b)

private def binder : String → Parse BinderInfo
  | "default" => pure .default
  | "implicit" => pure .implicit
  | "strictImplicit" => pure .strictImplicit
  | "instImplicit" => pure .instImplicit
  | _ => throw "unknown binder"

private def Tables.newExpr (row : Json) : Parse Expr := do
  if let .ok e := row.getObjVal? "app" then return .app (← t.expr e "fn") (← t.expr e "arg")
  if let .ok i := row.getObjVal? "bvar" then return .bvar (← i.getNat?)
  if let .ok e := row.getObjVal? "const" then
    return .const (← t.name (← e.getObjVal? "name")) (← (← list e "us").mapM t.level)
  for (key, make) in [("lam", Expr.lam), ("forallE", Expr.forallE)] do
    if let .ok e := row.getObjVal? key then
      return make (← t.name (← e.getObjVal? "name")) (← t.expr e "type") (← t.expr e "body")
        (← binder (← (← e.getObjVal? "binderInfo").getStr?))
  if let .ok l := row.getObjVal? "sort" then return .sort (← t.level l)
  if let .ok e := row.getObjVal? "proj" then
    return .proj (← t.name (← e.getObjVal? "typeName")) (← nat e "idx") (← t.expr e "struct")
  if let .ok e := row.getObjVal? "letE" then
    return .letE (← t.name (← e.getObjVal? "name")) (← t.expr e "type") (← t.expr e "value") (← t.expr e "body") false
  if let .ok n := row.getObjVal? "natVal" then
    let some n := (← n.getStr?).toNat? | throw "invalid number"
    return .lit (.natVal n)
  return .lit (.strVal (← (← row.getObjVal? "strVal").getStr?))

private def Tables.constant (j : Json) : Parse ConstantVal := do
  return { name := ← t.name (← j.getObjVal? "name"), levelParams := ← t.namesOf j "levelParams", type := ← t.expr j "type" }

private def hints (j : Json) : Parse ReducibilityHints := do
  if let .ok n := nat j "regular" then return .regular n.toUInt32
  match ← j.getStr? with
  | "abbrev" => return .abbrev
  | "opaque" => return .opaque
  | _ => throw "unknown hint"

-- The kernel ignores metadata and the difference between have and let. Exports leave both out.
partial def bare (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ e => some (bare e)
    | .letE n t v b true => some (.letE n (bare t) (bare v) (bare b) false)
    | _ => none

private def same (found : ConstantInfo) (want : ConstantVal) : Bool :=
  found.levelParams == want.levelParams && bare found.type == want.type

private inductive Kind where
  | definition (value : Expr)
  | «opaque» (value : Expr)
  | theorem | axiom | quot
  | type (params : Nat) (ctors : List Name)
  | constructor | recursor

/-- Accept a constant that the installed Lean has too, if it is the same. -/
private def known (env : Kernel.Environment) (want : ConstantVal) (kind : Kind) : Parse Bool := do
  let some found := env.find? want.name | return false
  -- Two proofs of the same statement are interchangeable. Definitions are not.
  let agrees := match found, kind with
    | .defnInfo d, .definition v => d.safety == .safe && bare d.value == v
    | .opaqueInfo d, .opaque v => !d.isUnsafe && bare d.value == v
    | .inductInfo d, .type params ctors => d.numParams == params && d.ctors == ctors
    | .thmInfo _, .theorem | .axiomInfo _, .axiom | .quotInfo _, .quot | .ctorInfo _, .constructor
    | .recInfo _, .recursor => true
    | _, _ => false
  unless agrees && same found want do throw s!"{want.name} differs from the installed Lean"
  return true

private def Tables.add (env : Kernel.Environment) (decl : Declaration) (name : Name) : Parse Kernel.Environment :=
  match env.addDeclCore t.budget 8192 decl none with
  | .ok env => return env
  | .error _ => throw s!"the kernel rejected {name}"

private def Tables.inductive (env : Kernel.Environment) (j : Json) : Parse Kernel.Environment := do
  let (types, ctors, recs) := (← list j "types", ← list j "ctors", ← list j "recs")
  let first :: _ := types | throw "missing inductive type"
  for part in types ++ ctors ++ recs do
    if ← (← part.getObjVal? "isUnsafe").getBool? then throw "unsafe inductive type"
  let mut result := env
  let kind := fun j => return Kind.type (← nat j "numParams") (← t.namesOf j "ctors")
  unless ← known env (← t.constant first) (← kind first) do
    let ctors ← ctors.mapM t.constant
    let types ← types.mapM fun j => do
      let val ← t.constant j
      let own ← t.namesOf j "ctors"
      let ctors ← own.mapM fun n => do
        let some c := ctors.find? (·.name == n) | throw "missing constructor"
        return Constructor.mk n c.type
      return InductiveType.mk val.name val.type ctors
    let val ← t.constant first
    result ← t.add env (.inductDecl val.levelParams (← nat first "numParams") types false) val.name
  -- The kernel derived the recursors itself. The pinned text must describe the same ones.
  for (parts, kind) in [(types, kind), (ctors, fun _ => pure .constructor), (recs, fun _ => pure .recursor)] do
    for part in parts do
      unless ← known result (← t.constant part) (← kind part) do throw "incomplete inductive type"
  return result

private def Tables.declare (env : Kernel.Environment) (row : Json) : Parse Kernel.Environment := do
  if let .ok d := row.getObjVal? "def" then
    unless (← (← d.getObjVal? "safety").getStr?) == "safe" do throw "unsafe definition"
    let val ← t.constant d
    let value ← t.expr d "value"
    if ← known env val (.definition value) then return env
    return ← t.add env (.defnDecl { val with value, hints := ← hints (← d.getObjVal? "hints"), safety := .safe }) val.name
  if let .ok d := row.getObjVal? "thm" then
    let val ← t.constant d
    if ← known env val .theorem then return env
    return ← t.add env (.thmDecl { val with value := ← t.expr d "value" }) val.name
  if let .ok d := row.getObjVal? "inductive" then return ← t.inductive env d
  for key in ["axiom", "quot", "opaque"] do
    if let .ok d := row.getObjVal? key then
      let val ← t.constant d
      let kind ← match key with
        | "axiom" => pure .axiom
        | "quot" => pure .quot
        | _ => .opaque <$> t.expr d "value"
      if ← known env val kind then return env
      throw s!"{val.name} is a new {key}"
  throw "unsupported declaration"

private structure State where
  tables : Tables := {}
  env : Kernel.Environment
  declared : NameSet := {}
  used : NameSet := {}
  /-- For a library: what it rests on. A library adds names and declares none of these again. -/
  below : Option Kernel.Environment := none

private def State.declare (state : State) (row : Json) : Parse State := do
  let t := state.tables
  let mut declared := state.declared
  let parts ← match row.getObjVal? "inductive" with
    | .ok d => pure <| (← list d "types") ++ (← list d "ctors") ++ (← list d "recs")
    | _ => pure <| ["def", "thm", "axiom", "quot", "opaque"].filterMap fun key => (row.getObjVal? key).toOption
  for part in parts do
    let name := (← t.constant part).name
    -- The checker names its own declarations like this, such as _pcc.predicate and _pcc.answer.
    if name.getRoot == `_pcc then throw s!"{name} is a name of the checker"
    if declared.contains name then throw s!"{name} is declared twice"
    if state.below.any (·.find? name |>.isSome) then throw s!"{name} is declared below this library already"
    declared := declared.insert name
  return { state with declared, env := ← t.declare state.env row }

private def step (state : State) (line : String) : Parse State := do
  let t := state.tables
  let row ← Json.parse line
  if let .ok i := nat row "ie" then
    let e ← t.newExpr row
    let used := (reference? e).elim state.used state.used.insert
    return { state with used, tables.exprs := t.exprs.insert i e }
  if let .ok i := nat row "in" then return { state with tables.names := t.names.insert i (← t.newName row) }
  if let .ok i := nat row "il" then return { state with tables.levels := t.levels.insert i (← t.newLevel row) }
  state.declare row

/-- Add the pinned definitions to an installed environment. Returns the names that the file declares.
    With `rests`, the file may use what the environment declares without declaring it again.
    With `added`, it must not declare any of that again either. That is a library. -/
def load (base : Kernel.Environment) (path : String) (limit : Nat := 1 <<< 24) (budget : Nat := 5000000)
    (rests := false) (added := false) : IO (Kernel.Environment × NameSet) := do
  let data ← IO.FS.withFile path .read fun handle => handle.read (limit + 1).toUSize
  let some text := String.fromUTF8? data | throw <| IO.userError "invalid UTF-8 definitions"
  unless data.size ≤ limit && text.endsWith "\n" do throw <| IO.userError "invalid size or end of definitions"
  let first :: rows := (text.dropEnd 1).toString.splitOn "\n" | throw <| IO.userError "empty definitions"
  let version := do
    let info ← (← Json.parse first).getObjVal? "meta"
    (← (← info.getObjVal? "format").getObjVal? "version").getStr?
  unless version matches .ok "3.1.0" do throw <| IO.userError "unknown format of definitions"
  let mut state : State := { env := base, tables.budget := budget.toUSize, below := if added then some base else none }
  for row in rows do
    match step state row with
    | .ok next => state := next
    | .error reason => throw <| IO.userError s!"invalid definitions: {reason}"
  let lacks := fun n => !state.declared.contains n && !(rests && (base.find? n).isSome)
  if let some n := state.used.toList.find? lacks then
    throw <| IO.userError s!"invalid definitions: {n} is used but not declared"
  return (state.env, state.declared)

/- A model in several parts (pcc-ndjson-zlib-v1) rests on a base: the modules Init and Std of the one Lean that
   its manifest names, and nothing else of the checker. The exporter leaves out what the base declares, and the
   checker loads the rest on exactly this environment. Both take it from here. -/
def baseModules : Array Import := #[{module := `Init}, {module := `Std}]

def base : IO Environment := importModules baseModules {}

/-- Whether two environments mean the same by a constant, as far as `known` compares them. -/
private def agree (a b : ConstantInfo) : Bool :=
  a.levelParams == b.levelParams && bare a.type == bare b.type && match a, b with
    | .defnInfo x, .defnInfo y => x.safety == y.safety && bare x.value == bare y.value
    | .opaqueInfo x, .opaqueInfo y => x.isUnsafe == y.isUnsafe && bare x.value == bare y.value
    | .inductInfo x, .inductInfo y => x.numParams == y.numParams && x.ctors == y.ctors
    | .thmInfo _, .thmInfo _ | .axiomInfo _, .axiomInfo _ | .quotInfo _, .quotInfo _ | .ctorInfo _, .ctorInfo _
    | .recInfo _, .recInfo _ => true
    | _, _ => false

/-- The first name that a model on the base declares otherwise than `ours` does. The checker has more than the
    base: the contract type of Bytecode and Lean itself. A model must not give one of those names another
    meaning, as no model that is loaded beside them can. -/
def differs (ours loaded : Kernel.Environment) (declared : NameSet) : Option Name :=
  declared.toList.find? fun n => match ours.find? n, loaded.find? n with
    | some a, some b => !agree a b
    | _, _ => false

/- A model in several parts or a library is a layer. A layer that the kernel has checked can be kept as a compiled
   Lean module, so that a later check imports it and does not replay its text. The module of a model imports Init and
   Std and holds what the model adds to them. The module of a library imports the module of the layer below it and
   holds what the library adds. Lean trusts a module that it imports: the kernel does not see its declarations
   again. So the program keeps these modules where it keeps the compiled modules of the checker itself, in a folder
   that only the user can change, and compares each one with its SHA-256 before it hands it to Lean. -/
structure Module where
  name : Name
  /-- The file to write after the replay of the text. Without one, an earlier check wrote the module, and this
      check imports it in place of the text. -/
  out : Option String := none

/-- The module that takes the place of the text of a layer. -/
def Module.kept? : Option Module → Option Name
  | some { name, out := none } => some name
  | _ => none

/- A library holds what proofs need and rules do not: theorems, and the definitions that only those use. It is
   more text of the same kind, loaded on a model in several parts or on the library below it. A proof-v3 names
   the uppermost library by its CID. The program checks that CID and hands it on with the text. -/
structure Library where
  cid : String
  path : String := ""
  limit : Nat := 0
  budget : Nat := 0
  module : Option Module := none

/-- A proof names one library, which rests on at most three others. -/
def maxLibraries := 4

/-- Where the definitions of a rule come from as data, as the program says it on the command line: `--model FILE`,
    or `--large FILE BYTES BUDGET` for a model that rests on the base. After such a model, the libraries of a
    proof follow from the lowest one upwards, each as `--library CID FILE BYTES BUDGET`.

    The checker can keep such a model and its libraries as modules. `--keep MODULE FILE` after a text says where to
    write the module of that layer. `--kept MODULE` stands for a model, and `--kept-library CID MODULE` for a
    library, whose module is there and is imported: these have no text. -/
structure Source where
  path : String
  large : Option (Nat × Nat) := none
  libraries : List Library := []
  module : Option Module := none

private def takeKeep : List String → Option Module × List String
  | "--keep" :: name :: out :: rest => (some { name := .mkSimple name, out := some out }, rest)
  | args => (none, args)

private partial def takeLibraries (args : List String) : IO (List Library × List String) := do
  let (library, rest) ← match args with
    | "--library" :: cid :: path :: limit :: budget :: rest =>
      let (some limit, some budget) := (limit.toNat?, budget.toNat?) | throw <| IO.userError "invalid limits of the library"
      let (module, rest) := takeKeep rest
      pure ({ cid, path, limit, budget, module : Library }, rest)
    | "--kept-library" :: cid :: name :: rest => pure ({ cid, module := some { name := .mkSimple name } }, rest)
    | _ => return ([], args)
  let (more, rest) ← takeLibraries rest
  return (library :: more, rest)

def Source.take : List String → IO (Option Source × List String)
  | "--model" :: path :: rest => return (some { path }, rest)
  | "--large" :: path :: limit :: budget :: rest => do
    let (some limit, some budget) := (limit.toNat?, budget.toNat?) | throw <| IO.userError "invalid limits of the model"
    let (module, rest) := takeKeep rest
    shelved { path, large := some (limit, budget), module } rest
  -- The limits are those of a text. A module has none.
  | "--kept" :: name :: rest => shelved { path := "", large := some (0, 0), module := some { name := .mkSimple name } } rest
  | args => return (none, args)
where
  shelved (source : Source) (rest : List String) : IO (Option Source × List String) := do
    let (libraries, rest) ← takeLibraries rest
    unless libraries.length ≤ maxLibraries do throw <| IO.userError s!"more than {maxLibraries} libraries"
    return (some { source with libraries }, rest)

/-- Load a model on the base. Returns the base too. The kernel counts its steps for each thread, from the start
    of the thread on, and stops at the budget of the call that it is in. So the load runs on a thread of its own:
    its budget is for this load alone, and the count of what follows is zero, as it is after a compiled model. -/
def loadOnBase (path : String) (limit budget : Nat) : IO (Kernel.Environment × NameSet × Kernel.Environment) := do
  let base := (← base).toKernelEnv
  let loading ← IO.asTask (prio := .dedicated) (load base path limit budget (rests := true))
  let (env, declared) ← IO.ofExcept (← IO.wait loading)
  return (env, declared, base)

/-- Load a library on what it rests on: the base, the model and the libraries below. It may use all of that and
    declares only names that are new. So no library changes what a name of the rule means. Nothing is an axiom
    here either, and the checker still reads every proof down to the axioms that it uses, see `PCC.audit`.
    Like the model, a library is loaded on a thread of its own, with a budget for this load alone.

    Returns the first name that the library declares otherwise than `ours` does, as `differs` finds it. The
    checker writes some terms by name, so no library may give a name that the checker has another meaning. -/
def loadLibrary (ours below : Kernel.Environment) (library : Library) :
    IO (Kernel.Environment × NameSet × Option Name) := do
  let loading ← IO.asTask (prio := .dedicated) do
    let (env, declared) ← load below library.path library.limit library.budget (rests := true) (added := true)
    return (env, declared, differs ours env declared)
  IO.ofExcept (← IO.wait loading)

/-- What a load added to the environment below it. The kernel has checked each of these declarations, and there
    is no other way into the second stage of its map of constants. -/
private def added (below env : Kernel.Environment) : Array ConstantInfo :=
  env.constants.foldStage2 (fun found n info => if (below.find? n).isSome then found else found.push info) #[]

/-- Write a layer as a module that imports the layer below it. Lean writes a file of another name and renames it,
    so no part of a module is ever at `out`. Returns whether the module is there. A check does not fail because
    the module of a layer could not be written: the layer is replayed again next time. -/
private def keep (module : Module) (imports : Array Import) (constants : Array ConstantInfo) : IO Bool := do
  let some out := module.out | return false
  try
    saveModuleData out module.name
      { isModule := false, imports, constNames := constants.map (·.name), constants, extraConstNames := #[], entries := #[] }
    return true
  catch _ => return false

/-- Import the module of a layer on top of what `read` has. This is `importModules`, as `base` calls it, in its
    two steps, so that Lean reads every module once: a model is the same data in memory with and without the
    libraries on it. -/
private def importKept (module : Name) (read : ImportState := default) : IO (Environment × ImportState) :=
  withImporting do
    let imports := #[{ module : Import }]
    let (_, read) ← (importModulesCore imports).run read
    return (← finalizeImport read imports {} (leakEnv := false) (loadExts := false), read)

/-- Whether the last modules that Lean read are these layers and nothing else: the lowest one on the base, and
    each further one on the one before it. -/
private def stacked (env : Environment) (modules : Array Name) : Bool :=
  let first := env.header.moduleNames.size - modules.size
  modules.size ≤ env.header.moduleNames.size && (List.range modules.size).all fun i =>
    let below := if i == 0 then baseModules else #[{ module := modules[i - 1]! }]
    env.header.moduleNames[first + i]? == some modules[i]! &&
      (env.header.moduleData[first + i]?.map (·.imports)) == some below

/-- A model in several parts and the libraries that are loaded on it so far. -/
structure Stack where
  env : Kernel.Environment
  /-- The modules of these layers, from the model upwards, if each of them has one. Only then the next library
      can be kept as a module, because its module imports the one below. -/
  modules : Option (Array Name) := none
  /-- What Lean read, if it imported all of these layers. Only then the next library can be imported too. -/
  read : Option ImportState := none

/-- Load the model in several parts of a rule on the base, for the checker. Returns the names that it declares,
    and the environment whose other names are those of Init and Std.

    The kernel replays a text, and what it declares of the names in `ours` must be the same there, see `differs`.
    The module of a model is written only after all of that, by a check that went on to end with an answer. It
    holds what the kernel added and nothing else, and the program keeps it apart for every checker, Lean and set of
    limits. So a check that imports the module does none of this again. It would find what the check that wrote
    the module found. -/
def Stack.model (ours : Kernel.Environment) (source : Source) : IO (Stack × NameSet × Kernel.Environment) := do
  let some (limit, budget) := source.large | throw <| IO.userError "expected a model in several parts"
  if let some name := Module.kept? source.module then
    let (env, read) ← importKept name
    let some data := env.header.moduleData.back? | throw <| IO.userError "missing module of the model"
    unless stacked env #[name] do throw <| IO.userError s!"The module {name} is no model on Init and Std"
    -- The module holds what the text declares apart from Init and Std, see below.
    let declared := data.constNames.foldl (init := ({} : NameSet)) .insert
    return ({ env := env.toKernelEnv, modules := some #[name], read }, declared, env.toKernelEnv)
  let (env, declared, base) ← loadOnBase source.path limit budget
  if let some n := differs ours env declared then
    throw <| IO.userError s!"invalid definitions: {n} differs from the installed Lean"
  let own := added base env
  -- The kernel derives the recursors of a type, also those that the text does not list. A rule can use only
  -- what the text declares, and a module cannot say which of its names those are. So such a model is not kept.
  let kept ← match source.module with
    | some module => if own.all (declared.contains ·.name) then keep module baseModules own else pure false
    | none => pure false
  return ({ env, modules := if kept then source.module.map (#[·.name]) else none }, declared, base)

/-- Load the next library of a proof on the layers below it, for the checker: replayed by the kernel, see
    `loadLibrary`, or imported as the module of a library that passed all of that before, like a model. -/
def Stack.shelve (ours : Kernel.Environment) (below : Stack) (library : Library) : IO Stack := do
  if let some name := Module.kept? library.module then
    let (some read, some modules) := (below.read, below.modules)
      | throw <| IO.userError s!"The library {library.cid} is a module, and a layer below it is not"
    let (env, read) ← importKept name read
    let modules := modules.push name
    unless stacked env modules do throw <| IO.userError s!"The module {name} is no library on the layers below it"
    return { env := env.toKernelEnv, modules, read }
  let (env, _, other) ← loadLibrary ours below.env library
  if let some n := other then throw <| IO.userError s!"invalid definitions: {n} differs from the installed Lean"
  let modules ← match library.module, below.modules with
    | some module, some modules => do
      let kept ← keep module #[{ module := modules.back! }] (added below.env env)
      pure (if kept then some (modules.push module.name) else none)
    | _, _ => pure none
  return { env, modules }

/-- A model in several parts with the libraries on it, as the tools of an author load them to see what a proof
    or a further library can name. `producer` has the author's compiled sources. Each layer must agree with them,
    or the author would prove something about other definitions than the checker has. -/
def Source.stack (source : Source) (producer : Kernel.Environment) : IO Kernel.Environment := do
  let some (limit, budget) := source.large | throw <| IO.userError "expected a model in several parts"
  let other := fun (what pinned : String) (n : Name) =>
    IO.userError s!"The Lean source of the {what} differs from {pinned}. See {n}"
  let (model, declared, _) ← loadOnBase source.path limit budget
  if let some n := differs producer model declared then throw <| other "model" "the definitions that the rule pins" n
  source.libraries.foldlM (init := model) fun below library => do
    let (env, _, changed) ← loadLibrary producer below library
    if let some n := changed then throw <| other "library" s!"the text of the library {library.cid}" n
    return env

/-- A rule may use only what its pinned definitions declare. Otherwise its CID would not fix its meaning.
    The base of a model in several parts belongs to them, because its manifest pins the Lean. -/
def covers (declared : NameSet) (predicate : String) (base : Option Kernel.Environment := none) : IO Unit := do
  let (_, rows) ← readTable predicate
  let some terms := decode rows | throw <| IO.userError "invalid predicate table"
  for e in terms do
    if let some n := reference? e then
      if let some base := base then
        unless declared.contains n || (base.find? n).isSome do
          throw <| IO.userError s!"The rule uses {n}, but neither its model nor Init and Std of its Lean declare it"
      else unless declared.contains n do
        throw <| IO.userError s!"The rule uses {n}, but its model does not. Use {n} in a definition of the model file too"

end PCC.Model

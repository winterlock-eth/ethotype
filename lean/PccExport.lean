import PccPack
import PccModel
import Lean.Data.Json

/- Offline producer. Write what a model file defines, and what that needs, as data for a model in several
   parts (pcc-ndjson-zlib-v1): the rows of lean4export 3.1 that PCC.Model.load reads. Everything that the
   base declares is left out, because the checker has the same base. See PCC.Model.base.

   A library is written the same way, from the declarations that are named and with the proofs of its theorems.
   It also leaves out what the model and the libraries below it declare. -/
open Lean PCC.Producer
namespace PCC.Export

structure Context where
  env : Environment
  base : Environment
  /-- The base, with the model and the libraries that a library rests on. -/
  below : Kernel.Environment
  /-- What is written, for messages: a model or a library. -/
  kind : String
  out : IO.FS.Handle
  /-- The recursors of each inductive type. Lean derives them, and the rows of a type list them. -/
  recursors : NameMap NameSet

structure State where
  names : Std.HashMap Name Nat := {(.anonymous, 0)}
  levels : Std.HashMap Level Nat := {(.zero, 0)}
  exprs : Std.HashMap Expr Nat := {}
  done : NameSet := {}

abbrev Export := ReaderT Context <| StateT State IO

private def emit (row : Json) : Export Unit := do (← read).out.putStrLn row.compress

partial def name (n : Name) : Export Nat := do
  if let some i := (← get).names[n]? then return i
  let part ← match n with
    | .str pre s => pure ("str", Json.mkObj [("pre", ← name pre), ("str", s)])
    | .num pre i => pure ("num", Json.mkObj [("pre", ← name pre), ("i", i)])
    | .anonymous => throw <| IO.userError "unexpected name"
  let i := (← get).names.size
  emit <| Json.mkObj [("in", i), part]
  modify fun s => { s with names := s.names.insert n i }
  return i

partial def level (l : Level) : Export Nat := do
  if let some i := (← get).levels[l]? then return i
  let part ← match l with
    | .succ l => pure ("succ", toJson (← level l))
    | .max a b => pure ("max", toJson [← level a, ← level b])
    | .imax a b => pure ("imax", toJson [← level a, ← level b])
    | .param n => pure ("param", toJson (← name n))
    | _ => throw <| IO.userError "unresolved universe"
  let i := (← get).levels.size
  emit <| Json.mkObj [("il", i), part]
  modify fun s => { s with levels := s.levels.insert l i }
  return i

private def binder : BinderInfo → Json
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

/-- A term without metadata, see PCC.Model.bare. -/
partial def expr (e : Expr) : Export Nat := do
  if let some i := (← get).exprs[e]? then return i
  let binding := fun key n type body info => do
    pure (key, Json.mkObj [("name", ← name n), ("type", ← expr type), ("body", ← expr body), ("binderInfo", binder info)])
  let part ← match e with
    | .bvar i => pure ("bvar", toJson i)
    | .sort l => pure ("sort", toJson (← level l))
    | .const n us => pure ("const", Json.mkObj [("name", ← name n), ("us", toJson (← us.mapM level))])
    | .app f x => pure ("app", Json.mkObj [("fn", ← expr f), ("arg", ← expr x)])
    | .lam n type body info => binding "lam" n type body info
    | .forallE n type body info => binding "forallE" n type body info
    | .letE n type value body _ => pure ("letE", Json.mkObj [("name", ← name n), ("type", ← expr type),
        ("value", ← expr value), ("body", ← expr body), ("nondep", false)])
    | .proj n i x => pure ("proj", Json.mkObj [("typeName", ← name n), ("idx", i), ("struct", ← expr x)])
    | .lit (.natVal n) => pure ("natVal", toJson (toString n))
    | .lit (.strVal s) => pure ("strVal", toJson s)
    | _ => throw <| IO.userError s!"unsupported term {e}"
  let i := (← get).exprs.size
  emit <| Json.mkObj [("ie", i), part]
  modify fun s => { s with exprs := s.exprs.insert e i }
  return i

private def names (ns : List Name) : Export Json := return toJson (← ns.mapM name)

private def levelParams (ns : List Name) : Export Json := do
  let found ← names ns
  -- Other readers of the format expect the universe of each parameter as a row.
  ns.forM fun n => discard <| level (.param n)
  return found

mutual

/-- Everything that a term needs comes before the row that uses it. -/
partial def needs (e : Expr) : Export Unit := do
  e.getUsedConstants.forM constant

partial def constant (c : Name) : Export Unit := do
  if (← get).done.contains c then return
  let ctx ← read
  let some info := ctx.env.find? c | throw <| IO.userError s!"missing {c}"
  if ctx.base.contains c then
    -- The checker has this one. One of the author's with the same name must never turn into it.
    unless origin ctx.base c == origin ctx.env c do
      throw <| IO.userError s!"{c} already exists in Lean. Rename your definition"
    return
  -- The checker has this one from the model or from a library below, and it is the same there. See Source.stack.
  if (ctx.below.find? c).isSome then return
  if info.isUnsafe || info.isPartial then
    throw <| IO.userError s!"{c} is unsafe or partial. A {ctx.kind} cannot use it"
  match info with
  | .ctorInfo v => constant v.induct
  | .recInfo v => v.all.forM constant
  | .inductInfo v => family v
  | .defnInfo v =>
    modify fun s => { s with done := s.done.insert c }
    let (type, value) := (PCC.Model.bare v.type, PCC.Model.bare v.value)
    needs type
    needs value
    let hints : Json := match v.hints with
      | .opaque => "opaque"
      | .abbrev => "abbrev"
      | .regular n => Json.mkObj [("regular", n.toNat)]
    emit <| Json.mkObj [("def", Json.mkObj [("name", ← name c), ("levelParams", ← levelParams v.levelParams),
      ("type", ← expr type), ("value", ← expr value), ("hints", hints), ("safety", "safe"), ("all", ← names v.all)])]
  | .thmInfo v =>
    modify fun s => { s with done := s.done.insert c }
    let (type, value) := (PCC.Model.bare v.type, PCC.Model.bare v.value)
    needs type
    needs value
    emit <| Json.mkObj [("thm", Json.mkObj [("name", ← name c), ("levelParams", ← levelParams v.levelParams),
      ("type", ← expr type), ("value", ← expr value), ("all", ← names v.all)])]
  -- The checker refuses these, so say it here already.
  | .axiomInfo _ => throw <| IO.userError s!"{c} is an axiom. A {ctx.kind} cannot add one"
  | .opaqueInfo _ => throw <| IO.userError s!"{c} is opaque. A {ctx.kind} cannot add such a constant"
  | .quotInfo _ => throw <| IO.userError s!"{c} is not in Lean. A {ctx.kind} cannot add it"

/-- The types that are defined together, their constructors and their recursors, as one row. -/
partial def family (first : InductiveVal) : Export Unit := do
  let { env, recursors, kind, .. } ← read
  let find := fun (n : Name) => match env.find? n with
    | some info => pure info
    | none => throw <| IO.userError s!"missing {n}"
  let types ← first.all.mapM fun n => do
    let .inductInfo v ← find n | throw <| IO.userError s!"expected an inductive type {n}"
    return v
  let ctors ← (types.flatMap (·.ctors)).mapM fun n => do
    let .ctorInfo v ← find n | throw <| IO.userError s!"expected a constructor {n}"
    return v
  let listed := first.all.foldl (fun all n => ((recursors.find? n).getD {}).foldl .insert all) ({} : NameSet)
  let recs ← listed.toList.mapM fun n => do
    let .recInfo v ← find n | throw <| IO.userError s!"expected a recursor {n}"
    return v
  for n in first.all ++ ctors.map (·.name) ++ recs.map (·.name) do
    let some info := env.find? n | continue
    if info.isUnsafe then throw <| IO.userError s!"{n} is unsafe. A {kind} cannot use it"
    modify fun s => { s with done := s.done.insert n }
  let bare := PCC.Model.bare
  for type in types.map (·.type) ++ ctors.map (·.type) ++ recs.map (·.type) do needs (bare type)
  for rule in recs.flatMap (·.rules) do needs (bare rule.rhs)
  let types ← types.mapM fun v => return Json.mkObj [("name", ← name v.name),
    ("levelParams", ← levelParams v.levelParams), ("type", ← expr (bare v.type)), ("numParams", v.numParams),
    ("numIndices", v.numIndices), ("all", ← names v.all), ("ctors", ← names v.ctors), ("numNested", v.numNested),
    ("isRec", v.isRec), ("isUnsafe", false), ("isReflexive", v.isReflexive)]
  let ctors ← ctors.mapM fun v => return Json.mkObj [("name", ← name v.name),
    ("levelParams", ← levelParams v.levelParams), ("type", ← expr (bare v.type)), ("induct", ← name v.induct),
    ("cidx", v.cidx), ("numParams", v.numParams), ("numFields", v.numFields), ("isUnsafe", false)]
  let recs ← recs.mapM fun v => do
    let rules ← v.rules.mapM fun rule =>
      return Json.mkObj [("ctor", ← name rule.ctor), ("nfields", rule.nfields), ("rhs", ← expr (bare rule.rhs))]
    return Json.mkObj [("name", ← name v.name), ("levelParams", ← levelParams v.levelParams),
      ("type", ← expr (bare v.type)), ("all", ← names v.all), ("numParams", v.numParams),
      ("numIndices", v.numIndices), ("numMotives", v.numMotives), ("numMinors", v.numMinors),
      ("rules", toJson rules), ("k", v.k), ("isUnsafe", false)]
  emit <| Json.mkObj [("inductive", Json.mkObj [("types", toJson types), ("ctors", toJson ctors), ("recs", toJson recs)])]

end

end PCC.Export

open PCC.Export in
/-- `Model path` writes the definitions of a model file. After the model and the libraries that it rests on, as
    the checker gets them, `library Module path Root…` writes a library: what the named declarations of the
    module need, with the proofs of theorems. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (rests, args) ← PCC.Model.Source.take args
  let (module, path, roots) ← match rests, args with
    | none, [model, path] => pure (model, path, [])
    | some _, "library" :: module :: path :: root :: roots => pure (module, path, (root :: roots).map (·.toName))
    | _, _ => throw <| IO.userError "expected a model and an output path, or a library, an output path and names"
  let env ← importModules #[{module := module.toName}] {}
  let base ← PCC.Model.base
  let (below, kind, start) ← match rests with
    | some source => pure (← source.stack env.toKernelEnv, "library", roots)
    | none => pure (base.toKernelEnv, "model", (← defined env module.toName).map (·.name))
  let recursors := env.constants.fold (init := ({} : NameMap NameSet)) fun found n info => match info with
    | .recInfo v => v.all.foldl (fun found type => found.insert type ((found.find? type).getD {} |>.insert n)) found
    | _ => found
  IO.FS.withFile path .write fun out => do
    out.putStrLn <| Json.compress <| Json.mkObj [("meta", Json.mkObj [
      ("exporter", Json.mkObj [("name", "ethotype"), ("version", "1")]),
      ("format", Json.mkObj [("version", "3.1.0")]),
      ("lean", Json.mkObj [("githash", Lean.githash), ("version", Lean.versionString)])])]
    let (_, state) ← ((start.forM constant).run { env, base, below, kind, out, recursors }).run {}
    -- A file whose definitions are all Lean's own would give a model without a single row.
    if state.done.isEmpty then
      throw <| IO.userError <| if rests.isSome then "These names need nothing that the layers below do not declare"
        else s!"{module}.lean defines nothing that Lean does not have"

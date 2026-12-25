import Lean

/-!
# What a theorem rests on

`#print axioms` reads, for an imported declaration, the list that Lean stored when it compiled
that module. `#audit` walks every constant that the named theorems refer to, in statements,
definitions and proofs, through all imports, and reports what the kernel had to take on trust:

* axioms,
* `opaque` constants, which is what a `partial` definition is to the kernel,
* constants marked unsafe,
* constants with `implemented_by` or `extern`. The kernel never reads these two attributes.
  They would matter only under `native_decide`, which shows as the axiom `Lean.ofReduceBool`.

The command fails, and with it the build, if an axiom other than `propext`,
`Classical.choice` and `Quot.sound` appears, if anything is unsafe, or if an opaque constant
comes from outside Lean's own library.

`#audit A B through S` also fails unless the walk reaches `S`. Name an `S` that appears only
inside the proof of an imported theorem: reaching it shows that the walk reads such proofs.

`#audit` also reports how many constants it reached and which Blanc and Mathlib modules
declare them. `#imports M` reports the modules that the module `M` imports, directly or not.
-/

open Lean Elab Command

namespace Audit

structure Report where
  seen : NameSet := {}
  axioms : Array Name := #[]
  opaques : Array Name := #[]
  unsafes : Array Name := #[]
  implementedBy : Array Name := #[]
  externs : Array Name := #[]
  missing : Array Name := #[]

def uses (info : ConstantInfo) : Array Name :=
  let fromExpr (e : Expr) := e.getUsedConstants
  match info with
  | .axiomInfo v => fromExpr v.type
  | .defnInfo v => fromExpr v.type ++ fromExpr v.value
  | .thmInfo v => fromExpr v.type ++ fromExpr v.value
  | .opaqueInfo v => fromExpr v.type ++ fromExpr v.value
  | .quotInfo v => fromExpr v.type
  | .ctorInfo v => fromExpr v.type ++ #[v.induct]
  | .recInfo v => fromExpr v.type ++ v.rules.toArray.flatMap (fun rule => fromExpr rule.rhs)
  | .inductInfo v => fromExpr v.type ++ v.ctors.toArray

def walk (env : Environment) (roots : Array Name) : Report := Id.run do
  let kernel := env.checked.get
  let mut report : Report := {}
  let mut todo := roots
  while h : todo.size > 0 do
    let name := todo[todo.size - 1]
    todo := todo.pop
    if report.seen.contains name then continue
    report := { report with seen := report.seen.insert name }
    match kernel.find? name with
    | none => report := { report with missing := report.missing.push name }
    | some info =>
      if info.isUnsafe then report := { report with unsafes := report.unsafes.push name }
      if info matches .axiomInfo _ then report := { report with axioms := report.axioms.push name }
      if info matches .opaqueInfo _ then report := { report with opaques := report.opaques.push name }
      if (Compiler.getImplementedBy? env name).isSome then
        report := { report with implementedBy := report.implementedBy.push name }
      if isExtern env name then report := { report with externs := report.externs.push name }
      todo := todo ++ uses info
  return report

/-- The first component of the module that declares a constant: Init, Std, Mathlib, Jaune ... -/
def origin (env : Environment) (name : Name) : String :=
  match env.getModuleIdxFor? name with
  | some index => (env.header.moduleNames[index.toNat]!).getRoot.toString
  | none => "(this module)"

def byOrigin (env : Environment) (names : Array Name) : String :=
  let counts := names.foldl (init := (∅ : Std.TreeMap String Nat)) fun table name =>
    table.insert (origin env name) (table.getD (origin env name) 0 + 1)
  ", ".intercalate (counts.toList.map fun (root, count) => s!"{root} {count}")

def core : List String := ["Init", "Std", "Lean"]

/-- The modules that declare the given constants, as names. -/
def modulesOf (env : Environment) (names : NameSet) : NameSet :=
  names.foldl (init := {}) fun found name =>
    match env.getModuleIdxFor? name with
    | some index => found.insert env.header.moduleNames[index.toNat]!
    | none => found

def byRoot (modules : NameSet) : String :=
  let counts := modules.foldl (init := (∅ : Std.TreeMap String Nat)) fun table name =>
    table.insert name.getRoot.toString (table.getD name.getRoot.toString 0 + 1)
  ", ".intercalate (counts.toList.map fun (root, count) => s!"{root} {count}")

def under (root : String) (modules : NameSet) : List Name :=
  (modules.toArray.filter fun name => name.getRoot.toString == root).qsort Name.lt |>.toList

elab "#audit " names:ident+ sentinel:(" through " ident)? : command => do
  let env := (← getEnv).setExporting false
  let roots ← liftCoreM <| names.mapM fun name => realizeGlobalConstNoOverloadWithInfo name
  let report := walk env roots
  let show' (names : Array Name) := toString (names.qsort Name.lt).toList
  let foreignOpaques := report.opaques.filter fun name => !core.contains (origin env name)
  let foreignImplementedBy := report.implementedBy.filter fun name =>
    !core.contains (origin env name)
  let modules := modulesOf env report.seen
  logInfo m!"audit of {roots.toList}\n\
    constants reached: {report.seen.size} ({byOrigin env report.seen.toArray})\n\
    axioms: {show' report.axioms}\n\
    unsafe: {show' report.unsafes}\n\
    not found: {show' report.missing}\n\
    opaque: {show' report.opaques}\n\
    opaque outside Lean's own library: {show' foreignOpaques}\n\
    with implemented_by: {report.implementedBy.size} ({byOrigin env report.implementedBy})\n\
    with implemented_by outside Lean's own library: {show' foreignImplementedBy}\n\
    with extern: {report.externs.size} ({byOrigin env report.externs})\n\
    modules that declare them: {modules.size} ({byRoot modules})\n\
    of these in Blanc: {under "Blanc" modules}\n\
    of these in Mathlib: {under "Mathlib" modules}"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  unless report.axioms.all allowed.contains do throwError "unexpected axiom"
  unless report.unsafes.isEmpty do throwError "unsafe constant"
  unless report.missing.isEmpty do throwError "constant without a declaration"
  unless foreignOpaques.isEmpty do throwError "opaque constant outside Lean's own library"
  if let some sentinel := sentinel then
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo sentinel.raw[1]
    unless report.seen.contains name do
      throwError "the walk did not reach {name}: it does not read the proofs of imported theorems"

elab "#imports " module:ident : command => do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := #[module.getId]
  while h : todo.size > 0 do
    let name := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains name then continue
    let some index := env.getModuleIdx? name | throwError "module {name} is not imported here"
    seen := seen.insert name
    todo := todo ++ env.header.moduleData[index.toNat]!.imports.map (·.module)
  logInfo m!"imports of {module.getId}, direct and indirect: {seen.size - 1} modules \
    ({byRoot (seen.erase module.getId)})\n\
    of these in Blanc: {under "Blanc" seen}\n\
    of these in Jaune: {under "Jaune" seen}\n\
    of these in Mathlib: {(under "Mathlib" seen).length} modules"

end Audit

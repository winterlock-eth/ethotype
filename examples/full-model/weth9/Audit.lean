import Lean
import weth9.Lifted

/-!
What the three theorems of `weth9/Lifted.lean` rest on, beyond `#print axioms`.

`#print axioms` reads, for an imported declaration, the list that Lean stored when it compiled
that module. This file walks every constant the theorems refer to, through all imports, and
reports what the kernel had to take on trust:

* axioms,
* `opaque` constants, which is what a `partial` definition is to the kernel,
* constants marked unsafe,
* constants with `implemented_by` or `extern`. The kernel never reads these two attributes.
  They would matter only under `native_decide`, which shows as the axiom `Lean.ofReduceBool`.

The build fails if an axiom other than the three standard ones appears, if anything is unsafe,
or if an opaque constant comes from the model or from this folder.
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

elab "#audit " names:ident+ : command => do
  let env := (← getEnv).setExporting false
  let roots ← liftCoreM <| names.mapM fun name => realizeGlobalConstNoOverloadWithInfo name
  let report := walk env roots
  let show' (names : Array Name) := toString (names.qsort Name.lt).toList
  let foreignOpaques := report.opaques.filter fun name => !core.contains (origin env name)
  let foreignImplementedBy := report.implementedBy.filter fun name =>
    !core.contains (origin env name)
  logInfo m!"audit of {roots.toList}\n\
    constants reached: {report.seen.size}\n\
    axioms: {show' report.axioms}\n\
    unsafe: {show' report.unsafes}\n\
    not found: {show' report.missing}\n\
    opaque: {show' report.opaques}\n\
    opaque outside Lean's own library: {show' foreignOpaques}\n\
    with implemented_by: {report.implementedBy.size} ({byOrigin env report.implementedBy})\n\
    with implemented_by outside Lean's own library: {show' foreignImplementedBy}\n\
    with extern: {report.externs.size} ({byOrigin env report.externs})"
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  unless report.axioms.all allowed.contains do throwError "unexpected axiom"
  unless report.unsafes.isEmpty do throwError "unsafe constant"
  unless report.missing.isEmpty do throwError "constant without a declaration"
  unless foreignOpaques.isEmpty do throwError "opaque constant outside Lean's own library"
  -- `lift_sound` names this lemma only inside its proof. Reaching it shows that the walk
  -- reads the proofs of imported theorems and not only their statements.
  unless report.seen.contains ``Blanc.Lift.lift_sound_noStateGas do
    throwError "the walk did not read the proofs of imported theorems"

end Audit

#audit Weth9.cert_check Weth9.lifted Weth9.lifted_prefix

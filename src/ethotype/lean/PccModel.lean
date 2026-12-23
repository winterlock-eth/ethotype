import PccCodec
import Lean.Data.Json

/- Load the Lean definitions that a rule pins by its CID. They arrive as data in the
   lean4export 3.1 format. Every declaration that the installed Lean also has must be the
   same. Everything else is checked by the kernel, and nothing may add an axiom. So a rule
   means exactly what its pinned definitions say, whoever wrote them. -/
open Lean
namespace PCC.Model

structure Tables where
  names : Std.HashMap Nat Name := {(0, .anonymous)}
  levels : Std.HashMap Nat Level := {(0, .zero)}
  exprs : Std.HashMap Nat Expr := {}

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
private partial def bare (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ e => some (bare e)
    | .letE n t v b true => some (.letE n (bare t) (bare v) (bare b) false)
    | _ => none

private def same (found : ConstantInfo) (want : ConstantVal) : Bool :=
  found.levelParams == want.levelParams && bare found.type == want.type

/-- Accept a constant that the installed Lean has too, if it is the same. -/
private def known (env : Kernel.Environment) (want : ConstantVal) (value : Option Expr) : Parse Bool := do
  let some found := env.find? want.name | return false
  -- Two proofs of the same statement are interchangeable. Definitions are not.
  let agrees := match found, value with
    | .defnInfo d, some v => d.safety == .safe && bare d.value == v
    | .opaqueInfo d, some v => !d.isUnsafe && bare d.value == v
    | .thmInfo _, some _ => false
    | .thmInfo _, none | .axiomInfo _, none | .inductInfo _, none | .ctorInfo _, none | .recInfo _, none | .quotInfo _, none => true
    | _, _ => false
  unless agrees && same found want do throw s!"{want.name} differs from the installed Lean"
  return true

private def add (env : Kernel.Environment) (decl : Declaration) (name : Name) : Parse Kernel.Environment :=
  match env.addDeclCore 5000000 8192 decl none with
  | .ok env => return env
  | .error _ => throw s!"the kernel rejected {name}"

private def Tables.inductive (env : Kernel.Environment) (j : Json) : Parse Kernel.Environment := do
  let (types, ctors, recs) := (← list j "types", ← list j "ctors", ← list j "recs")
  let first :: _ := types | throw "missing inductive type"
  for part in types ++ ctors ++ recs do
    if ← (← part.getObjVal? "isUnsafe").getBool? then throw "unsafe inductive type"
  let mut result := env
  unless ← known env (← t.constant first) none do
    let ctors ← ctors.mapM t.constant
    let types ← types.mapM fun j => do
      let val ← t.constant j
      let own ← t.namesOf j "ctors"
      let ctors ← own.mapM fun n => do
        let some c := ctors.find? (·.name == n) | throw "missing constructor"
        return Constructor.mk n c.type
      return InductiveType.mk val.name val.type ctors
    let val ← t.constant first
    result ← add env (.inductDecl val.levelParams (← nat first "numParams") types false) val.name
  -- The kernel derived the recursors itself. The pinned text must describe the same ones.
  for part in types ++ ctors ++ recs do
    unless ← known result (← t.constant part) none do throw "incomplete inductive type"
  return result

private def Tables.declare (env : Kernel.Environment) (row : Json) : Parse Kernel.Environment := do
  if let .ok d := row.getObjVal? "def" then
    unless (← (← d.getObjVal? "safety").getStr?) == "safe" do throw "unsafe definition"
    let val ← t.constant d
    let value ← t.expr d "value"
    if ← known env val value then return env
    return ← add env (.defnDecl { val with value, hints := ← hints (← d.getObjVal? "hints"), safety := .safe }) val.name
  if let .ok d := row.getObjVal? "thm" then
    let val ← t.constant d
    if ← known env val none then return env
    return ← add env (.thmDecl { val with value := ← t.expr d "value" }) val.name
  if let .ok d := row.getObjVal? "inductive" then return ← t.inductive env d
  for key in ["axiom", "quot", "opaque"] do
    if let .ok d := row.getObjVal? key then
      let val ← t.constant d
      let value ← if key == "opaque" then some <$> t.expr d "value" else pure none
      if ← known env val value then return env
      throw s!"{val.name} is a new {key}"
  throw "unsupported declaration"

private def step (state : Tables × Kernel.Environment) (line : String) : Parse (Tables × Kernel.Environment) := do
  let (t, env) := state
  let row ← Json.parse line
  if let .ok i := nat row "ie" then return ({ t with exprs := t.exprs.insert i (← t.newExpr row) }, env)
  if let .ok i := nat row "in" then return ({ t with names := t.names.insert i (← t.newName row) }, env)
  if let .ok i := nat row "il" then return ({ t with levels := t.levels.insert i (← t.newLevel row) }, env)
  return (t, ← t.declare env row)

/-- Add the pinned definitions to an installed environment. -/
def load (base : Kernel.Environment) (path : String) (limit : Nat := 1 <<< 24) : IO Kernel.Environment := do
  let data ← IO.FS.withFile path .read fun handle => handle.read (limit + 1).toUSize
  let some text := String.fromUTF8? data | throw <| IO.userError "invalid UTF-8 definitions"
  unless data.size ≤ limit && text.endsWith "\n" do throw <| IO.userError "invalid size or end of definitions"
  let first :: rows := (text.dropEnd 1).toString.splitOn "\n" | throw <| IO.userError "empty definitions"
  let version := do
    let info ← (← Json.parse first).getObjVal? "meta"
    (← (← info.getObjVal? "format").getObjVal? "version").getStr?
  unless version matches .ok "3.1.0" do throw <| IO.userError "unknown format of definitions"
  let mut state : Tables × Kernel.Environment := ({}, base)
  for row in rows do
    match step state row with
    | .ok next => state := next
    | .error reason => throw <| IO.userError s!"invalid definitions: {reason}"
  return state.2

end PCC.Model

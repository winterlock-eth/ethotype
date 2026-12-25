import PccCodec

/- The only untrusted inputs are runtime bytes and a backwards-referencing
   expression table. No source, declaration, tactic, or module comes from it. -/
open Lean
namespace PCC

-- Portable contracts use the EIP-170 bound. Count the original hex digits
-- separately so that leading zero bytes are part of the checked target.
def maxRuntimeBytes := 24576

-- The two fields of Demo.Code, and the same bytes one by one. The checker builds every term of the model by
-- name and uses none of its types, so it compiles without a model.
structure Runtime where
  size : Nat
  bytes : Nat
  data : ByteArray

-- Only a rule that takes plain bytes can be about a contract without any.
def readRuntime (path : String) (empty := false) : IO Runtime := do
  let limit := 2 * maxRuntimeBytes + 4  -- optional 0x and CRLF
  let data ← IO.FS.withFile path .read fun handle => handle.read (limit + 1).toUSize
  if data.size > limit then throw <| IO.userError "runtime file too large"
  let some text := String.fromUTF8? data | throw <| IO.userError "invalid UTF-8 runtime"
  let hex := (text.trimAscii.dropPrefix "0x").toString
  let n := hex.utf8ByteSize
  unless (n > 0 || empty) && n ≤ 2 * maxRuntimeBytes && n % 2 == 0 do
    throw <| IO.userError s!"expected {if empty then 0 else 1}–24576 bytes of runtime hex"
  let mut value := 0
  let mut bytes := ByteArray.empty
  let mut high := none
  for c in hex do
    unless c.isHexDigit do throw <| IO.userError "invalid runtime hex"
    let digit := if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87
    value := value * 16 + digit
    match high with
    | none => high := some digit
    | some first =>
      bytes := bytes.push (first * 16 + digit).toUInt8
      high := none
  return ⟨n / 2, value, bytes⟩

-- The generated Target module and independent verifier use the same decoder.
elab "runtimeCode%" : term => do
  let code ← readRuntime "runtime.hex"
  return mkApp2 (mkConst `Demo.Code.mk) (mkNatLit code.size) (mkNatLit code.bytes)

/- A predicate-v2 rule takes the contract as Lean's own ByteArray. The checker gives it this closed term, the
   one that Lean itself writes for such bytes (`toExpr`):

     ByteArray.mk (@List.toArray UInt8 [b₀, b₁, …])   with   bᵢ = @OfNat.ofNat UInt8 n (@UInt8.instOfNat n)

   The list is made of List.cons and List.nil, and n is the byte as a literal. Every byte is there, leading
   zeros too, and the contract without bytes is ByteArray.mk (@List.toArray UInt8 []). -/
def bytesTerm (code : Runtime) : Expr := Id.run do
  let uint8 := mkConst ``UInt8
  let byte := (Array.range 256).map fun n =>
    mkApp3 (mkConst ``OfNat.ofNat [.zero]) uint8 (mkRawNatLit n) (mkApp (mkConst ``UInt8.instOfNat) (mkRawNatLit n))
  let mut list := mkApp (mkConst ``List.nil [.zero]) uint8
  for i in [:code.data.size] do
    list := mkApp3 (mkConst ``List.cons [.zero]) uint8 byte[code.data[code.data.size - 1 - i]!.toNat]! list
  return mkApp (mkConst ``ByteArray.mk) (mkApp2 (mkConst ``List.toArray [.zero]) uint8 list)

/-- What that term names. Definitions that arrive as data must declare all of it, like everything that a
    rule uses. -/
def bytesNames : List Name :=
  [``ByteArray, ``ByteArray.mk, ``List.toArray, ``List.cons, ``List.nil, ``UInt8, ``OfNat.ofNat, ``UInt8.instOfNat]

-- The same term for the generated Target module of a rule about bytes.
elab "runtimeBytes%" : term => do
  return bytesTerm (← readRuntime "runtime.hex" (empty := true))

def predicateType (count : Nat) (bytes := false) :=
  mkForall .anonymous .default (mkConst (if bytes then ``ByteArray else `Demo.Code)) (bindInputs count (mkSort .zero))

-- A linked implementation occupies one source but contributes two arguments.
-- Its size and bytes are supplied by the kernel instantiation, never by a user.
structure Inputs where
  codes : Nat
  count : Nat  -- remaining uint256 arguments
  -- predicate-v2: the contract is a ByteArray, and no input is the code of another contract.
  bytes : Bool := false

def Inputs.arity (inputs : Inputs) : Nat := inputs.count + 2 * inputs.codes

def inputShape (header : String) : IO Inputs := do
  let version :: names := header.splitOn " " | throw <| IO.userError "invalid predicate header"
  unless version == "predicate-v1" || version == "predicate-v2" do throw <| IO.userError "invalid predicate header"
  let bytes := version == "predicate-v2"
  let codes := names.takeWhile (·.startsWith "code:")
  let scalars := names.drop codes.length
  unless names.length ≤ 8 &&
      scalars.all (fun n => !n.isEmpty && !n.startsWith "code:") do
    throw <| IO.userError "code:SLOT inputs must precede scalar inputs"
  for name in codes do
    let slots := (name.drop 5).toString.splitOn "/"
    unless slots.length ≤ 8 do throw <| IO.userError "code path too long"
    for slot in slots do
      unless slot.utf8ByteSize ≤ 78 && (nat slot).any (· < 2^256) do
        throw <| IO.userError "invalid code slot"
  if bytes && !codes.isEmpty then throw <| IO.userError "A predicate-v2 rule cannot take code:SLOT inputs yet"
  return ⟨codes.length, scalars.length, bytes⟩

-- All indexes are canonical decimals. A premise names its own runtime first,
-- followed by its code inputs, all relative to the parent theorem.
def indices (field : String) (limit length : Nat) : IO (List Nat) := do
  let fields := field.splitOn ","
  unless !fields.isEmpty && fields.length ≤ length do throw <| IO.userError "invalid index list"
  fields.mapM fun text => do
    unless text.utf8ByteSize ≤ 2 do throw <| IO.userError "invalid index"
    let some i := nat text | throw <| IO.userError "invalid index"
    unless i < limit do throw <| IO.userError "out-of-range index"
    return i

def premiseIndices (refs : List String) (codes : Nat) : IO (List (List Nat)) := do
  unless !refs.isEmpty && refs.length ≤ 8 do throw <| IO.userError "expected 1–8 premises"
  refs.mapM fun ref => do
    let [field, cid] := ref.splitOn ":" | throw <| IO.userError "invalid premise reference"
    -- The wrapper verifies CIDs against the exact predicate tables.
    unless cid.utf8ByteSize == 59 do throw <| IO.userError "invalid premise CID"
    let ids ← indices field (1 + codes) 9
    unless ids.eraseDups == ids do throw <| IO.userError "repeated code index"
    return ids

def selectIndices {α : Type} (items : Array α) (ids : List Nat) : IO (List α) :=
  ids.mapM fun i => do
    let some item := items[i]? | throw <| IO.userError "unknown index"
    return item

-- Apply the selected runtime, then each additional code's exact size and bytes.
def applyCodes (rule : Expr) (codes : List Expr) : IO Expr := do
  let runtime :: others := codes | throw <| IO.userError "missing runtime"
  return others.foldl (fun policy impl =>
    mkApp2 policy (mkApp (mkConst `Demo.Code.size) impl) (mkApp (mkConst `Demo.Code.bytes) impl))
    (mkApp rule runtime)

def conclusion (policy : Expr) (evaluator : Option Expr) (count : Nat) : Expr :=
  match evaluator with
  | none => policy
  | some f => evaluationGoal policy f count

-- Quantify over all code inputs, then all premise proofs in header order.
-- The conclusion is direct for a static rule, or an equivalence for all scalars.
def linkGoal (rule runtime : Expr) (inputs : Inputs) (premises : List Expr)
    (refs : List (List Nat)) (evaluator : Option Expr) : IO Expr := do
  unless premises.length == refs.length do throw <| IO.userError "wrong number of premises"
  let vars := (List.range inputs.codes).reverse.map mkBVar
  let codes := runtime :: vars
  let hypotheses ← (premises.zip refs).mapM fun (p, ids) => do
    applyCodes p (← selectIndices codes.toArray ids)
  let goal := conclusion (← applyCodes rule codes) evaluator inputs.count
  let body := hypotheses.foldr (fun h g =>
    mkForall .anonymous .default h (g.liftLooseBVars 0 1)) goal
  return vars.foldr (fun _ g => mkForall .anonymous .default (mkConst `Demo.Code) g) body

-- No declaration from the author enters this environment. Only kernel-checked
-- terms over the installed model can become predicates.
def readPredicate (env : Kernel.Environment) (path : String) : IO (Expr × Inputs) := do
  let (header, rows) ← readTable path
  let inputs ← inputShape header
  let some body := (decode rows).bind (·.back?) | throw <| IO.userError "invalid predicate table"
  let decl := Declaration.defnDecl {
    name := `_pcc.predicate, levelParams := [], type := predicateType inputs.arity inputs.bytes,
    value := body, hints := .abbrev, safety := .safe }
  let .ok checked := env.addDeclCore 5000000 8192 decl none
    | throw <| IO.userError "kernel rejected predicate"
  discard <| (audit checked `_pcc.predicate).run {}
  return (body, inputs)

-- A linked proof hands contracts on as Demo.Code. So a rule about plain bytes has no such proof and is no
-- premise of one.
def readLinked (env : Kernel.Environment) (path : String) : IO (Expr × Inputs) := do
  let (rule, inputs) ← readPredicate env path
  if inputs.bytes then throw <| IO.userError "A predicate-v2 rule cannot have or be part of a linked proof yet"
  return (rule, inputs)

def readPremise (env : Kernel.Environment) (path : String) : IO (Expr × Inputs) := do
  let (rule, inputs) ← readLinked env path
  unless inputs.count == 0 do throw <| IO.userError "premises cannot have scalar inputs"
  return (rule, inputs)

-- Used only in the fixed local Target.lean supplied by the developer tool.
elab "predicate%" own:(ident)? : term => do
  let (header, _) ← readTable "predicate.expr"
  let models := if (← inputShape header).codes > 0 then #[`Bytecode] else
    match own with
    | some own => #[`Bytecode, own.getId]
    | none => #[`ExitModel]
  let base ← importModules (models.map fun name => {module := name}) {}
  return (← readPredicate base.toKernelEnv "predicate.expr").1

elab "premise% " n:num : term => do
  unless n.getNat < 8 do throwError "expected a premise index from 0 to 7"
  let base ← importModules #[{module := `Bytecode}] {}
  return (← readPremise base.toKernelEnv s!"p{n.getNat}.expr").1

end PCC

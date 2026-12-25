import rules.SignerOnlyPayment

/-!
# Other statements of signer-only-payment, for review

The recommended statement is `SignerOnlyPayment` in `rules/SignerOnlyPayment.lean`. This file
holds the statements it was weighed against. Like the rule, it imports the model only.
`rules/SignerOnlyPaymentSanity.lean` proves how they relate.

1. `FromFrame`: the statement of the wallet theorem as it was first written, about any frame
   with an empty stack and no memory. Stronger. The rule is this statement for the frames
   that the machine starts for a message.
2. `Guarded` and `Bare`: the part of the rule that is about the code, without the comparison
   of the two inputs. `Bare` has no input.
3. `Named`: the answer of ECRECOVER is compared with the wallet's signer, not with the word
   in storage. Equivalent.
4. `Rejects`: a call with calldata that carries no signature of the signer over it ends with
   an error. Weaker: it says nothing about what a signed call does.
5. `Unconditional`: without the hypothesis about address 1. Stronger.
6. `Tied`: at the hand-over, the world is the world at the start of the frame with the nonce
   raised and nothing else changed. Stronger.
-/

open Jaune

namespace SignerOnlyPayment

/-! ## The part of the rule that is about the code -/

/-- The third part of the rule alone, for frames whose account holds `primary` in slot 0. The
rule is `expected ≠ 0 ∧ primary = expected ∧ Guarded code primary`. -/
def Guarded (code : ByteArray) (primary : Nat) : Prop :=
  ∀ (msg : Msg) (post : Devm) (_ : Exec 0 (initSevm msg) (initDevm msg) (.ok post)),
    msg.code = code → Covered msg.benv.stat.fork →
    msg.data.length < 2 ^ 256 →
    (signer msg).toNat = primary → Direct msg →
    if msg.data.length = 0 then post.state = (initDevm msg).state else Authorized msg post

/-- **Candidate without inputs.** Whatever word slot 0 holds, a successful call with calldata
carries a signature that ECRECOVER resolves to that word. This is what a proof for a contract
shows. It does not mention the wallet: a wallet that asks it must read slot 0 and compare it
with its signer itself, and a PASS says nothing about the state of the account. -/
def Bare (code : ByteArray) : Prop := ∀ primary, Guarded code primary

/-! ## Other forms with the two inputs -/

/-- **Candidate, equivalent: the wallet's signer is named in the conclusion.** The address
that ECRECOVER answers, as a number, is `expected`. The rule says the same with the word of
slot 0, which the second part of the rule equates with `expected`. -/
def Named (code : ByteArray) (primary expected : Nat) : Prop :=
  expected ≠ 0 ∧ primary = expected ∧
  ∀ (msg : Msg) (post : Devm) (_ : Exec 0 (initSevm msg) (initDevm msg) (.ok post)),
    msg.code = code → Covered msg.benv.stat.fork →
    msg.data.length < 2 ^ 256 →
    (signer msg).toNat = primary → Direct msg →
    if msg.data.length = 0 then post.state = (initDevm msg).state
    else msg.data.length = 160 ∧
      (Bytes.toB256 (recovered (request msg))).toNat = expected ∧ Sent msg post

/-- **Candidate, weaker: calls without the signature are rejected.** A call with calldata
that is not 160 bytes with a signature that ECRECOVER resolves to the signer ends with an
error, whatever the error. Nothing is said about a call that carries the signature: not what
it pays, and not to whom. Nothing is said about empty calldata. -/
def Rejects (code : ByteArray) (primary expected : Nat) : Prop :=
  expected ≠ 0 ∧ primary = expected ∧
  ∀ (msg : Msg) (out : Execution) (_ : Exec 0 (initSevm msg) (initDevm msg) out),
    msg.code = code → Covered msg.benv.stat.fork →
    msg.data.length < 2 ^ 256 →
    (signer msg).toNat = primary → Direct msg →
    msg.data.length ≠ 0 →
    ¬ (msg.data.length = 160 ∧ recovered (request msg) = (signer msg).toBytes) →
    ∃ error, out = .error error

/-- **Candidate, stronger: no hypothesis about address 1.** As the rule, also in a world where
the account at address 1 holds a delegation of EIP-7702. In such a world a call to address 1
runs the code that it delegates to, and that code can answer with any address. An account
that asks address 1 who signed does not satisfy this statement. -/
def Unconditional (code : ByteArray) (primary expected : Nat) : Prop :=
  expected ≠ 0 ∧ primary = expected ∧
  ∀ (msg : Msg) (post : Devm) (_ : Exec 0 (initSevm msg) (initDevm msg) (.ok post)),
    msg.code = code → Covered msg.benv.stat.fork →
    msg.data.length < 2 ^ 256 →
    (signer msg).toNat = primary →
    if msg.data.length = 0 then post.state = (initDevm msg).state else Authorized msg post

/-! ## The hand-over tied to the start of the frame -/

/-- The accounts of `parent` are the accounts at the start of the frame, with one word of
storage that may differ: slot 2 of the account. -/
def Untouched (msg : Msg) (parent : Devm) : Prop :=
  (∀ a, (parent.getAcct a).nonce = ((initDevm msg).getAcct a).nonce ∧
    (parent.getAcct a).bal = ((initDevm msg).getAcct a).bal ∧
    (parent.getAcct a).code = ((initDevm msg).getAcct a).code) ∧
  ∀ a key, (a ≠ msg.currentTarget ∨ key ≠ 2) →
    parent.getStorVal a key = (initDevm msg).getStorVal a key

/-- `Sent` with the state at the hand-over tied to the start of the frame. -/
def SentUntouched (msg : Msg) (post : Devm) : Prop :=
  ∃ (parent child : Devm) (slot : Xlot) (gas : Nat) (codeAddress : Adr) (code : ByteArray)
      (noPrecompiles : Bool),
    Untouched msg parent ∧ Xlot.Filled slot ∧
    (parent.getStorVal msg.currentTarget 2).toNat = (nonce msg).toNat + 1 ∧
    ProcessMessage
      (callMsg (initSevm msg) parent gas (word msg.data 32) msg.currentTarget
        (word msg.data 0).toAdr codeAddress true false [] code noPrecompiles)
      slot (.ok child) ∧
    child.error.isSome = false ∧ post.state = child.state

/-- **Candidate, stronger: nothing but the nonce has changed when the payment is handed
over.** The rule says of the state at the hand-over only that slot 2 holds the next nonce.
This statement adds that every balance, nonce, code and other storage word is what it was
when the frame started. With it, the world at the end of a successful call is the world at
the start with the nonce raised and the one message processed. -/
def Tied (code : ByteArray) (primary expected : Nat) : Prop :=
  expected ≠ 0 ∧ primary = expected ∧
  ∀ (msg : Msg) (post : Devm) (_ : Exec 0 (initSevm msg) (initDevm msg) (.ok post)),
    msg.code = code → Covered msg.benv.stat.fork →
    msg.data.length < 2 ^ 256 →
    (signer msg).toNat = primary → Direct msg →
    if msg.data.length = 0 then post.state = (initDevm msg).state
    else msg.data.length = 160 ∧ signer msg ≠ 0 ∧
      recovered (request msg) = (signer msg).toBytes ∧ SentUntouched msg post

/-! ## The statement about any frame -/

namespace Frame

/-- `message` of the rule for a frame: the signed bytes with a given nonce. -/
def message (s : Sevm) (nonce : B256) : Bytes :=
  [0x19, 0x00] ++ s.currentTarget.toBytes ++ s.benvStat.chainId.toB256.toBytes ++
    nonce.toBytes ++ (word s.data 0).toBytes ++ (word s.data 32).toBytes

/-- `request` of the rule for a frame. -/
def request (s : Sevm) (nonce : B256) : Bytes :=
  (message s nonce).keccak.toBytes ++ s.data.sliceD 64 96 0

/-- `Direct` of the rule for a machine state. -/
def Direct (b : Devm) : Prop := getDelegatedCodeAddress (b.getCode 1) = none

/-- `Sent` of the rule for a frame. -/
def Sent (s : Sevm) (post : Devm) (nonce : B256) : Prop :=
  ∃ (parent child : Devm) (slot : Xlot) (gas : Nat) (codeAddress : Adr) (code : ByteArray)
      (noPrecompiles : Bool),
    Xlot.Filled slot ∧
    (parent.getStorVal s.currentTarget 2).toNat = nonce.toNat + 1 ∧
    ProcessMessage
      (callMsg s parent gas (word s.data 32) s.currentTarget (word s.data 0).toAdr
        codeAddress true false [] code noPrecompiles)
      slot (.ok child) ∧
    child.error.isSome = false ∧ post.state = child.state

/-- `Authorized` of the rule for a frame that starts in the machine state `b`. -/
def Authorized (s : Sevm) (b post : Devm) : Prop :=
  s.data.length = 160 ∧ b.getStorVal s.currentTarget 0 ≠ 0 ∧
    recovered (request s (b.getStorVal s.currentTarget 2)) =
      (b.getStorVal s.currentTarget 0).toBytes ∧
    Sent s post (b.getStorVal s.currentTarget 2)

end Frame

/-- **Candidate, stronger: from any state with an empty stack and no memory.** As the rule,
but the first state is not the one a message gives. Return data, logs, the refund counter,
the recorded error and the gas may hold anything when the frame starts. No message starts a
frame so. This is the statement of the wallet theorem as it was first written, with the
rule's own names for what that statement took from Blanc. -/
def FromFrame (code : ByteArray) (primary expected : Nat) : Prop :=
  expected ≠ 0 ∧ primary = expected ∧
  ∀ (s : Sevm) (b post : Devm) (_ : Exec 0 s b (.ok post)),
    s.code = code → Covered s.benvStat.fork →
    b.stack = [] → b.memory = .empty →
    s.data.length < 2 ^ 256 →
    (b.getStorVal s.currentTarget 0).toNat = primary → Frame.Direct b →
    if s.data.length = 0 then post.state = b.state else Frame.Authorized s b post

end SignerOnlyPayment

import Jaune.ExecChronology

/-!
# signer-only-payment

"Every successful call with calldata carries a signature of the signer in storage slot 0 over
this account, this chain, the nonce, a recipient and an amount. It ends in a world that a
message of that amount to that recipient leaves."

A wallet asks this of a single-signer account before it shows the account as the user's own:
is my key the one that this account obeys, and does every call that changes anything need a
signature of my key, for this account, this chain, this nonce, a recipient and an amount?

The first part is the strong one. The second part, `Sent`, says less than "the account sends
exactly that payment and does nothing else": see its comment.

The rule uses the definitions of Jaune, the model of the EVM, and nothing else: no lifted
program, no certificate, no proof library, no particular account.

What a reader needs from the model:

* `Msg` is a message: the code to run, the calldata, caller, value, gas, the remaining call
  depth, the static flag, the block and the world state.
* `initSevm msg` and `initDevm msg` are the frame that the machine starts for a message: the
  part that stays fixed while the frame runs, and the first machine state, with an empty
  stack, no memory, no return data and the gas of the message. Every frame of the model that
  runs code starts this way, for a transaction and for a call inside one.
* `Exec pc s d out` is an execution of one frame: the code `s.code` runs from program counter
  `pc` in state `d` and ends with `out`. `out` is `.ok` after STOP, RETURN or SELFDESTRUCT,
  and after the last byte of the code, which the model reads as STOP. `out` is `.error` after
  REVERT and after an exceptional halt.
* `msg.currentTarget` is the account that the code runs for: the address that ADDRESS reads,
  the account whose storage SLOAD and SSTORE use and whose balance a CALL with value spends.
* `d.getStorVal a k` is the storage word of account `a` at key `k` in the machine state `d`,
  and `d.getCode a` is the code of `a`. `d.state` is the accounts of the world: nonce,
  balance, code and storage of each. Transient storage and logs are not part of it.
* `Bytes.keccak` is Keccak-256, and `executeEcrecover` is the precompiled contract at
  address 1.
* `callMsg s d gas value caller target codeAddress true false data code p` is the message
  that a CALL instruction sends from a frame `s` in the machine state `d`: `value` from
  `caller` to `target`, with the world state of `d`.
* `ProcessMessage m slot out` says that the machine processes the message `m` with the result
  `out`: it moves the value of `m` from the caller to the target, which fails when the
  caller's balance is too small, and then runs the code of `m`, or a precompiled contract.
  When code runs, `slot` holds the frame and what it ended with, and `Xlot.Filled slot` says
  that the frame has an execution with that end.
-/

open Jaune

namespace SignerOnlyPayment

/-- The forks the rule speaks about: Prague, Osaka and the two blob-parameter forks after
Osaka. It says nothing about earlier forks or about Amsterdam. -/
def Covered (fork : Fork) : Prop :=
  fork = .prague ∨ fork = .osaka ∨ fork = .bpo1 ∨ fork = .bpo2

/-- The calldata word that starts at byte `i`. Bytes after the end of the calldata count as
zero, as CALLDATALOAD reads them. -/
def word (data : Bytes) (i : Nat) : B256 := Bytes.toB256 (data.sliceD i 32 0)

/-- The word in storage slot 0 of the account when the frame starts: the signer. -/
def signer (msg : Msg) : B256 := (initDevm msg).getStorVal msg.currentTarget 0

/-- The word in storage slot 2 of the account when the frame starts: the nonce of the next
payment. -/
def nonce (msg : Msg) : B256 := (initDevm msg).getStorVal msg.currentTarget 2

/-- The 150 bytes that are signed, in the form of EIP-191 with version byte 0: `0x19`, `0x00`,
the 20 bytes of the account, the chain id as a word, the nonce, and the first two words of the
calldata: the recipient and the amount. The whole recipient word is signed, also the twelve
bytes above the address. -/
def message (msg : Msg) : Bytes :=
  [0x19, 0x00] ++ msg.currentTarget.toBytes ++ msg.benv.stat.chainId.toB256.toBytes ++
    (nonce msg).toBytes ++ (word msg.data 0).toBytes ++ (word msg.data 32).toBytes

/-- The 128 bytes that the account hands to ECRECOVER: the Keccak-256 of the message, and the
calldata bytes 64 to 159, which hold `v`, `r` and `s` as three words. -/
def request (msg : Msg) : Bytes :=
  (message msg).keccak.toBytes ++ msg.data.sliceD 64 96 0

/-- The machine that the model starts for a message with `input` as calldata and the charge
of ECRECOVER as gas. The precompiled contract reads nothing else of a machine. -/
def recoveryMachine (input : Bytes) : Evm :=
  initEvm { (default : Msg) with data := input, gas := gasEcrecover }

/-- What the precompiled contract ECRECOVER answers for `input` when its charge is paid: the
recovered address as a word of 32 bytes, or no bytes when `v` is neither 27 nor 28, when `r`
or `s` is zero or not below the order of the curve, or when no key fits. -/
def recovered (input : Bytes) : Bytes :=
  match executeEcrecover (recoveryMachine input) with
  | .ok _ output => output
  | .error _ _ => []

/-- A call to address 1 reaches the precompiled contract: when the frame starts, the account
at address 1 holds no delegation of EIP-7702. With such a delegation the machine runs the
code that address 1 delegates to in place of ECRECOVER. Setting one takes a signature by the
key of address 1. -/
def Direct (msg : Msg) : Prop := getDelegatedCodeAddress ((initDevm msg).getCode 1) = none

/-- What the rule says about the payment itself. There is a machine state `parent` in which
storage slot 2 of the account holds the nonce plus one, as a number. From the world state of
`parent` the machine processes a message from the account to the address in the first
calldata word, with the second calldata word as value, with no calldata, and with the value to
be moved. The result records no error, and the world state at the end of the frame is the
world state that this message leaves.

The address is the low 160 bits of the first calldata word. The gas of the message, the code
that runs for it, the address that code is taken from and whether precompiled contracts are
switched off for it are not said: some exist. So this does not say that the code of the
recipient is what ran.

Of `parent` this says the word in slot 2 and nothing else. It does not say that the frame was
ever in that state, and it does not say that the balances, the code and the other storage
words are in `parent` what they were when the frame started. So this is less than "the account
handed the payment over and did nothing before". `Tied` in
`rules/SignerOnlyPaymentCandidates.lean` says more and is not proved for any account. -/
def Sent (msg : Msg) (post : Devm) : Prop :=
  ∃ (parent child : Devm) (slot : Xlot) (gas : Nat) (codeAddress : Adr) (code : ByteArray)
      (noPrecompiles : Bool),
    Xlot.Filled slot ∧
    (parent.getStorVal msg.currentTarget 2).toNat = (nonce msg).toNat + 1 ∧
    ProcessMessage
      (callMsg (initSevm msg) parent gas (word msg.data 32) msg.currentTarget
        (word msg.data 0).toAdr codeAddress true false [] code noPrecompiles)
      slot (.ok child) ∧
    child.error.isSome = false ∧ post.state = child.state

/-- What a successful call with calldata is. The calldata has exactly 160 bytes: recipient,
amount, `v`, `r`, `s`. The signer is not zero. ECRECOVER answers for the request with exactly
the 32 bytes of the signer's word. And `Sent` holds, with what it leaves unsaid. -/
def Authorized (msg : Msg) (post : Devm) : Prop :=
  msg.data.length = 160 ∧ signer msg ≠ 0 ∧
    recovered (request msg) = (signer msg).toBytes ∧ Sent msg post

end SignerOnlyPayment

open SignerOnlyPayment in
/-- **signer-only-payment.** `expected` is the signer that the wallet expects, and `primary`
is the word that storage slot 0 of the account holds, both as numbers. The rule says three
things.

The signer is not zero, and slot 0 holds it.

Take any message that runs `code` for an account whose slot 0 holds that word when the frame
starts, in a world where address 1 holds no delegation. Take any execution of the frame that
the machine starts for it and that ends without an error. If the calldata is empty, the
accounts of the world are at the end what they were at the start: the account keeps what it
was sent. If the calldata is not empty, the call is `Authorized`: 160 bytes of calldata, a
signature that ECRECOVER resolves to the signer, over this account, this chain, the nonce in
slot 2, the recipient word and the amount, and `Sent`: the world at the end is one that a
message of that amount to the recipient leaves, from some state in which slot 2 holds the
next nonce.

Caller, value, gas, depth, static or not, the rest of the world state and the block are
arbitrary. The frame can be the first of a transaction or a call inside one. A DELEGATECALL
into the code counts, with the storage and the balance of the account that made it.

A number of 2^160 or more is no address, and ECRECOVER answers with an address or with
nothing. So when the rule holds for such a signer, no call with calldata succeeds. No storage
word is 2^256 or more: for such a number as both inputs the third part speaks about no frame.
A checker reads `primary` from storage and never asks that.

The calldata is shorter than 2^256 bytes, as all calldata is. The model's CALLDATASIZE wraps
at 2^256, so without this bound a message that cannot exist could reach the code path for
empty calldata. -/
def SignerOnlyPayment (code : ByteArray) (primary expected : Nat) : Prop :=
  expected ≠ 0 ∧ primary = expected ∧
  ∀ (msg : Msg) (post : Devm) (_ : Exec 0 (initSevm msg) (initDevm msg) (.ok post)),
    msg.code = code → Covered msg.benv.stat.fork →
    msg.data.length < 2 ^ 256 →
    (signer msg).toNat = primary → Direct msg →
    if msg.data.length = 0 then post.state = (initDevm msg).state else Authorized msg post

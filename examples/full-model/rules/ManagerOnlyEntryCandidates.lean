import rules.ManagerOnlyEntry

/-!
# Other statements of manager-only-entry, for review

The recommended statement is `ManagerOnlyEntry` in `rules/ManagerOnlyEntry.lean`, checked for
Ethereum mainnet as `ManagerOnlyEntryMainnet`. This file holds the statements it was weighed
against. Like the rule, it imports the model only. `rules/ManagerOnlyEntrySanity.lean` proves
how they relate.

Four of them are ways to give the rule to a checker that knows two shapes: a rule without
inputs with a proof of the rule or of its negation, and a rule with inputs with a proof that
it holds exactly for the inputs an evaluator accepts.

1. `ManagerOnlyEntry code manager` with the manager as input. The proof must then also show
   that the rule fails for every other number. That needs `Live code`: a call of a callback
   that succeeds, built on the model for this code.
2. `ManagerOnlyEntryMainnet code`, without an input. One rule for each chain.
3. `Unnamed code`, without an input and without an address.
4. `Named code manager` and `Marked code manager`: the manager as input, joined with a
   condition that the evaluator decides, so that no successful call has to be built.
-/

open Jaune

namespace ManagerOnlyEntry

/-! ## Ways to give the rule to the checker -/

/-- Some call of a callback succeeds. With this, `ManagerOnlyEntry code` holds for at most
one number. Without it, it holds for every number. -/
def Live (code : ByteArray) : Prop :=
  ∃ (msg : Msg) (post : Devm), Nonempty (Exec 0 (initSevm msg) (initDevm msg) (.ok post)) ∧
    msg.code = code ∧ Covered msg.benv.stat.fork ∧
    msg.data.length < 2 ^ 256 ∧ Selected msg.data

/-- **Candidate 3, weaker: no named manager.** There is one address that every successful
call of a callback comes from. The rule does not say which. A hook that takes its callbacks
from an account of its author satisfies this. -/
def Unnamed (code : ByteArray) : Prop :=
  ∃ manager : Nat, ManagerOnlyEntry code manager

/-- **Candidate 4, equivalent to the mainnet rule for the right input: the input is compared
with the address in the rule.** The rule holds for one input at most, whatever the code, so
a proof for both directions needs no successful call. It is still one rule for each chain. -/
def Named (code : ByteArray) (manager : Nat) : Prop :=
  manager = mainnetManager ∧ ManagerOnlyEntry code manager

/-- The numbers `c` for which the code holds the instructions `PUSH32 c, AND, CALLER, SUB`,
read from the given bytes on. The data of a PUSH is skipped. The first argument bounds the
number of instructions read. -/
def comparandsFrom : Nat → Bytes → List Nat
  | 0, _ => []
  | _, [] => []
  | fuel + 1, op :: rest =>
    if op = 0x7f then
      (if (rest.drop 32).take 3 = [0x16, 0x33, 0x03] then [(Bytes.toB256 (rest.take 32)).toNat]
       else []) ++ comparandsFrom fuel (rest.drop 32)
    else if 0x60 ≤ op ∧ op ≤ 0x7e then comparandsFrom fuel (rest.drop (op.toNat - 0x5f))
    else comparandsFrom fuel rest

/-- The numbers that the code compares with the caller in the way solc's optimizer writes
`msg.sender != address(constant)`. A fact about the bytes, not about what they do. -/
def callerComparands (code : ByteArray) : List Nat :=
  comparandsFrom code.size code.data.toList

/-- **Candidate 4, stronger, not recommended: the input is compared with a pattern in the
bytes.** The code compares the caller with `manager` in one fixed sequence of instructions and
with nothing else in that sequence, and the rule holds. The evaluator can decide the first
part from the bytes, so a proof for both directions needs no successful call.

The first part is about how one compiler writes the comparison. A hook that satisfies the
rule with `EQ` in place of `SUB`, with the manager in storage, or from another compiler fails
this statement for every input. A verdict FAIL would then not mean that a callback is open. -/
def Marked (code : ByteArray) (manager : Nat) : Prop :=
  (callerComparands code ≠ [] ∧ ∀ c ∈ callerComparands code, c = manager) ∧
    ManagerOnlyEntry code manager

/-! ## Other forms of the statement -/

/-- **The recommended statement in a second form: other callers are rejected.** A call of a
callback by any account other than the manager ends with an error. Equivalent to
`ManagerOnlyEntry`. -/
def Rejects (code : ByteArray) (manager : Nat) : Prop :=
  ∀ (msg : Msg) (out : Execution) (_ : Exec 0 (initSevm msg) (initDevm msg) out),
    msg.code = code → Covered msg.benv.stat.fork →
    msg.data.length < 2 ^ 256 → Selected msg.data →
    msg.caller.toNat ≠ manager → ∃ error, out = .error error

/-- `unlockCallback(bytes)`, the function through which the pool manager calls back an
account that has unlocked it. It is not part of `IHooks`. -/
def unlockCallback : Bytes := [0x91, 0xdd, 0x73, 0x46]

/-- **Candidate, stronger: the unlock callback too.** As `ManagerOnlyEntry`, for the ten
callbacks and `unlockCallback`. -/
def WithUnlock (code : ByteArray) (manager : Nat) : Prop :=
  ∀ (msg : Msg) (post : Devm) (_ : Exec 0 (initSevm msg) (initDevm msg) (.ok post)),
    msg.code = code → Covered msg.benv.stat.fork →
    msg.data.length < 2 ^ 256 → (Selected msg.data ∨ msg.data.take 4 = unlockCallback) →
    msg.caller.toNat = manager

/-- **Candidate, weaker in form: the last state records no error.** As `ManagerOnlyEntry`,
with the hypothesis `post.error = none` of the sibling sketches. The model writes that field
only when it settles a frame after its execution, so for a frame that a message starts the
hypothesis should always hold. That is not proved here. -/
def Clean (code : ByteArray) (manager : Nat) : Prop :=
  ∀ (msg : Msg) (post : Devm) (_ : Exec 0 (initSevm msg) (initDevm msg) (.ok post)),
    msg.code = code → Covered msg.benv.stat.fork →
    msg.data.length < 2 ^ 256 → Selected msg.data → post.error = none →
    msg.caller.toNat = manager

/-- **Candidate, stronger: from any state with an empty stack and no memory.** As
`ManagerOnlyEntry`, but the first state is not the one a message gives. Return data, logs,
the refund counter and the recorded error may hold anything when the frame starts. No message
starts a frame so. -/
def FromFreshState (code : ByteArray) (manager : Nat) : Prop :=
  ∀ (s : Sevm) (b post : Devm) (_ : Exec 0 s b (.ok post)),
    s.code = code → Covered s.benvStat.fork →
    b.stack = [] → b.memory = .empty →
    s.data.length < 2 ^ 256 → Selected s.data →
    s.caller.toNat = manager

/-- **The sketch of the hand-over.** As `FromFreshState`, with `post.error = none` and
without the bound on the calldata. Without the bound, calldata of 2^256 bytes or more counts,
which no message has: see the comment of the rule. -/
def Sketch (code : ByteArray) (manager : Nat) : Prop :=
  ∀ (s : Sevm) (b post : Devm) (_ : Exec 0 s b (.ok post)),
    s.code = code → Covered s.benvStat.fork →
    b.stack = [] → b.memory = .empty → post.error = none →
    Selected s.data → s.caller.toNat = manager

end ManagerOnlyEntry

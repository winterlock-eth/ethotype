import rules.QuietTransfer

/-!
# Other statements of quiet-transfer, for review

The recommended statement is `QuietTransfer` in `rules/QuietTransfer.lean`. This file holds
the statements it was weighed against. Like the rule, it imports the model only.
`rules/QuietTransferSanity.lean` proves how they relate.
-/

open Jaune

namespace QuietTransfer

/-- At this point of an execution the instruction starts a message whose code the machine
then runs. A message that the machine answers without running code does not count: a call to
a precompiled contract, and a value transfer that fails on entry. A call to an account
without code does count: the machine enters it and stops at once. -/
def Enters (n : Exec.Deriv) : Prop :=
  ∃ frame resume pc child,
    Evm.step ⟨n.pc, n.sevm, n.devm⟩ = .spawn frame resume pc ∧ frame.enter = .run child

/-- **Candidate B, weaker: no other code runs.** As `QuietTransfer`, but a call that a
precompiled contract answers is allowed. -/
def NoForeignCode (code : ByteArray) : Prop :=
  ∀ (msg : Msg) (out : Execution) (run : Exec 0 (initSevm msg) (initDevm msg) out),
    msg.code = code → Covered msg.benv.stat.fork →
    msg.data.length < 2 ^ 256 → Selected msg.data →
    ∀ n ∈ Exec.rawNodes run, ¬ Enters n

/-- **Candidate C, weaker: successful executions only.** As `QuietTransfer`, but only for
executions that end with STOP, RETURN or SELFDESTRUCT. An execution that calls and then
reverts or runs out of gas is not covered. This is the shape of the sibling sketches. -/
def OnSuccess (code : ByteArray) : Prop :=
  ∀ (msg : Msg) (post : Devm) (run : Exec 0 (initSevm msg) (initDevm msg) (.ok post)),
    msg.code = code → Covered msg.benv.stat.fork →
    msg.data.length < 2 ^ 256 → Selected msg.data →
    ∀ n ∈ Exec.rawNodes run, ¬ Calls n

/-- **Candidate D, stronger: from any state with an empty stack and no memory.** As
`QuietTransfer`, but the first state is not the one a message gives. Return data, logs, the
refund counter and the recorded error may hold anything when the frame starts. No message
starts a frame so. A token could fail this and still satisfy the rule, if its code reads
RETURNDATASIZE before its first call and expects zero. -/
def FromFreshState (code : ByteArray) : Prop :=
  ∀ (s : Sevm) (b : Devm) (out : Execution) (run : Exec 0 s b out),
    s.code = code → Covered s.benvStat.fork →
    b.stack = [] → b.memory = .empty →
    s.data.length < 2 ^ 256 → Selected s.data →
    ∀ n ∈ Exec.rawNodes run, ¬ Calls n

/-- The derivation of an execution uses only the two constructors that involve no message:
`halt`, the last instruction, and `cont`, an instruction that continues in the same frame. -/
def Flat : {pc : Nat} → {s : Sevm} → {d : Devm} → {out : Execution} → Exec pc s d out → Prop
  | _, _, _, _, .halt _ => True
  | _, _, _, _, .cont _ next => Flat next
  | _, _, _, _, .doneErr _ _ _ => False
  | _, _, _, _, .doneOk _ _ _ _ => False
  | _, _, _, _, .runErr _ _ _ _ => False
  | _, _, _, _, .runOk _ _ _ _ _ => False

/-- **The recommended statement in a second form: the derivation uses no call step.**
Equivalent to `QuietTransfer`. It reads off the six constructors of `Exec` and needs neither
`Exec.rawNodes` nor a statement about `Evm.step`. -/
def ByShape (code : ByteArray) : Prop :=
  ∀ (msg : Msg) (out : Execution) (run : Exec 0 (initSevm msg) (initDevm msg) out),
    msg.code = code → Covered msg.benv.stat.fork →
    msg.data.length < 2 ^ 256 → Selected msg.data →
    Flat run

end QuietTransfer

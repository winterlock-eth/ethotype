import lib.Signed
import Blanc.Lift.WalkKitSupport

/-!
# Sanity of the signer-only-payment statement

Nothing here proves the rule for an account. The lemmas show that the statement means what it
is meant to say:

* that the signed message has 150 bytes and the request 128 (`message_length`,
  `request_length`);
* how the candidate statements relate (`rule_iff_guarded`, `named_iff`, `rejects_of_rule`,
  `rule_of_unconditional`, `rule_of_tied`);
* what the two inputs do: the rule fails for the signer zero and for a word in slot 0 that is
  not the signer, whatever the code (`not_rule_of_zero`, `not_rule_of_ne`). For code that
  satisfies `Bare` the rule holds for exactly the inputs that the evaluator accepts
  (`iff_of_bare`). For a number of 2^256 or more, which no storage word is, the rule holds for
  any code (`rule_of_large`);
* that the evaluator accepts some inputs and refuses others (`evaluate_same`,
  `evaluate_other`, `evaluate_zero`), and what the rule says for each kind: for accepted
  inputs it is the statement about the code (`rule_iff_of_accepted`), for refused inputs it
  fails for any code (`not_rule_of_refused`);
* that for any code, any word in slot 0 and any calldata a message of the kind the rule
  speaks about exists and has an execution (`entry_exists`);
* that the rule speaks about every frame the machine enters for a call, not only about the
  first frame of a transaction (`rule_child`);
* that the rule fails for some code (`open_not_rule`) and holds for other code only because
  no call succeeds (`shut_iff`).

`lib/Signed.lean` holds what a proof for an account uses too: that the rule's own forks,
calldata words and answer of ECRECOVER are Blanc's (`covered_iff`, `word_eq`, `recovered_eq`),
that the answer is no bytes or one address word (`recovered_spectrum`) and is what the
model's precompiled contract answers on any machine that holds the input and the charge
(`executeEcrecover_recovered`), and that the candidate about any frame implies the rule
(`rule_of_frame`).

No theorem here shows a successful payment. That takes a signature, and the kernel would have
to recover an address from one.
-/

open Jaune Blanc Blanc.Lift

namespace SignerOnlyPayment

/-! ## The layout of what is signed -/

/-- The signed message has 150 bytes. -/
theorem message_length (msg : Msg) : (message msg).length = 150 := by
  simp only [message, List.length_append, List.length_cons, List.length_nil,
    B256.length_toBytes]
  rfl

/-- The request to ECRECOVER has 128 bytes. -/
theorem request_length (msg : Msg) : (request msg).length = 128 := by
  simp only [request, List.length_append, B256.length_toBytes, List.length_sliceD]

/-! ## The candidates -/

/-- The rule is the comparison of the inputs and the part about the code. -/
theorem rule_iff_guarded (code : ByteArray) (primary expected : Nat) :
    SignerOnlyPayment code primary expected ↔
      expected ≠ 0 ∧ primary = expected ∧ Guarded code primary :=
  Iff.rfl

/-- A word that ECRECOVER answers, read as a number, is the signer as a number exactly when
the answer is the 32 bytes of the signer's word, for a signer that is not zero. -/
theorem recovered_iff (input : Bytes) {word : B256} (nonzero : word ≠ 0) :
    (Bytes.toB256 (recovered input)).toNat = word.toNat ↔ recovered input = word.toBytes := by
  constructor
  · intro same
    have eq := B256.toNat_inj _ _ same
    rcases recovered_spectrum input with none | ⟨a, some⟩
    · rw [none] at eq
      exact absurd eq.symm nonzero
    · rw [some, B256.toB256_toBytes] at eq
      rw [some, eq]
  · intro same
    rw [same, B256.toB256_toBytes]

/-- The candidate that names the wallet's signer in the conclusion says the same as the
rule. -/
theorem named_iff (code : ByteArray) (primary expected : Nat) :
    Named code primary expected ↔ SignerOnlyPayment code primary expected := by
  have nonzero {msg : Msg} (positive : expected ≠ 0) (same : primary = expected)
      (slot : (signer msg).toNat = primary) : signer msg ≠ 0 := by
    intro zero
    rw [zero] at slot
    exact positive (same ▸ slot.symm)
  constructor
  · rintro ⟨positive, same, all⟩
    refine ⟨positive, same, fun msg post run image fork size slot direct => ?_⟩
    have found := all msg post run image fork size slot direct
    by_cases empty : msg.data.length = 0
    · rw [ite_eq_left empty] at found ⊢
      exact found
    · rw [ite_eq_right empty] at found ⊢
      obtain ⟨length, answer, sent⟩ := found
      have signed := nonzero positive same slot
      exact ⟨length, signed,
        (recovered_iff _ signed).mp (answer.trans (slot.trans same).symm), sent⟩
  · rintro ⟨positive, same, all⟩
    refine ⟨positive, same, fun msg post run image fork size slot direct => ?_⟩
    have found := all msg post run image fork size slot direct
    by_cases empty : msg.data.length = 0
    · rw [ite_eq_left empty] at found ⊢
      exact found
    · rw [ite_eq_right empty] at found ⊢
      obtain ⟨length, signed, answer, sent⟩ := found
      exact ⟨length, ((recovered_iff _ signed).mpr answer).trans (slot.trans same), sent⟩

/-- The rule implies the candidate that speaks only about calls without the signature. -/
theorem rejects_of_rule {code : ByteArray} {primary expected : Nat}
    (rule : SignerOnlyPayment code primary expected) : Rejects code primary expected := by
  refine ⟨rule.1, rule.2.1, fun msg out run image fork size slot direct nonempty unsigned => ?_⟩
  cases out with
  | error error => exact ⟨error, rfl⟩
  | ok post =>
    have found := rule.2.2 msg post run image fork size slot direct
    rw [ite_eq_right nonempty] at found
    exact absurd ⟨found.1, found.2.2.1⟩ unsigned

/-- The candidate without the hypothesis about address 1 implies the rule. -/
theorem rule_of_unconditional {code : ByteArray} {primary expected : Nat}
    (all : Unconditional code primary expected) : SignerOnlyPayment code primary expected :=
  ⟨all.1, all.2.1, fun msg post run image fork size slot _ =>
    all.2.2 msg post run image fork size slot⟩

/-- The candidate that ties the hand-over to the start of the frame implies the rule. -/
theorem rule_of_tied {code : ByteArray} {primary expected : Nat}
    (tied : Tied code primary expected) : SignerOnlyPayment code primary expected := by
  refine ⟨tied.1, tied.2.1, fun msg post run image fork size slot direct => ?_⟩
  have found := tied.2.2 msg post run image fork size slot direct
  by_cases empty : msg.data.length = 0
  · rw [ite_eq_left empty] at found ⊢
    exact found
  · rw [ite_eq_right empty] at found ⊢
    obtain ⟨length, signed, answer, parent, child, slot, gas, codeAddress, code, flag, -, filled,
      next, processed, clean, final⟩ := found
    exact ⟨length, signed, answer, parent, child, slot, gas, codeAddress, code, flag, filled,
      next, processed, clean, final⟩

/-! ## The two inputs -/

/-- The word in slot 0 is the wallet's signer: accepted. -/
theorem evaluate_same : evaluate 7 7 = true := by decide

/-- The word in slot 0 is another signer: refused. -/
theorem evaluate_other : evaluate 7 8 = false := by decide

/-- No signer and an empty slot: refused. -/
theorem evaluate_zero : evaluate 0 0 = false := by decide

/-- The rule fails for the signer zero, whatever the code and the word in slot 0. -/
theorem not_rule_of_zero (code : ByteArray) (primary : Nat) :
    ¬ SignerOnlyPayment code primary 0 :=
  fun rule => rule.1 rfl

/-- The rule fails when slot 0 holds another word than the signer, whatever the code. -/
theorem not_rule_of_ne (code : ByteArray) {primary expected : Nat} (other : primary ≠ expected) :
    ¬ SignerOnlyPayment code primary expected :=
  fun rule => other rule.2.1

/-- What the rule says for inputs that the evaluator accepts, such as 7 and 7: its third part,
the statement about every frame of the code whose account holds that word in slot 0. -/
theorem rule_iff_of_accepted (code : ByteArray) {primary expected : Nat}
    (accepted : evaluate primary expected = true) :
    SignerOnlyPayment code primary expected ↔ Guarded code primary := by
  have ⟨positive, same⟩ : expected ≠ 0 ∧ primary = expected := of_decide_eq_true accepted
  exact ⟨fun rule => rule.2.2, fun guarded => ⟨positive, same, guarded⟩⟩

/-- What the rule says for inputs that the evaluator refuses, such as 7 and 8, or 0 and 0:
it fails, whatever the code. -/
theorem not_rule_of_refused (code : ByteArray) {primary expected : Nat}
    (refused : evaluate primary expected = false) :
    ¬ SignerOnlyPayment code primary expected := by
  intro rule
  have accepted : evaluate primary expected = true := decide_eq_true ⟨rule.1, rule.2.1⟩
  rw [refused] at accepted
  exact Bool.noConfusion accepted

/-- For code that satisfies the candidate without inputs, the rule holds for exactly the
inputs that the evaluator accepts. This is the theorem a checker wants. -/
theorem iff_of_bare {code : ByteArray} (bare : Bare code) (primary expected : Nat) :
    SignerOnlyPayment code primary expected ↔ evaluate primary expected = true := by
  simp only [evaluate, decide_eq_true_eq]
  exact ⟨fun rule => ⟨rule.1, rule.2.1⟩, fun ⟨positive, same⟩ => ⟨positive, same, bare primary⟩⟩

/-- No storage word is 2^256 or more. For such a number as both inputs the third part of the
rule speaks about no frame, and the rule holds for any code. A checker reads `primary` from
storage, so it never asks this. -/
theorem rule_of_large (code : ByteArray) {expected : Nat} (large : 2 ^ 256 ≤ expected) :
    SignerOnlyPayment code expected expected := by
  refine ⟨by omega, rfl, fun msg _ _ _ _ _ slot _ => ?_⟩
  have bound := (signer msg).toNat_lt
  omega

/-! ## The frames the rule speaks about -/

/-- Every frame has an execution: the model is total. -/
theorem runs (pc : Nat) (s : Sevm) (b : Devm) : ∃ out, Nonempty (Exec pc s b out) :=
  ⟨exec ⟨pc, s, b⟩, (exec_iff_exec_eq pc s b _).mpr rfl⟩

/-- A message for any code, any word in slot 0 of the account and any calldata: under Prague,
with 100,000 gas and one more level of calls allowed, in a world that holds nothing but that
word. The account is address 0. -/
def someMessage (code : ByteArray) (key : B256) (data : Bytes) : Msg :=
  { (default : Msg) with
    code := code, data := data, gas := 100000, depth := 1,
    benv := { (default : Benv) with
      state := State.setStorVal .empty 0 0 key,
      stat := { (default : BenvStat) with fork := .prague } } }

/-- The signer of that message is the given word. -/
theorem someMessage_signer (code : ByteArray) (key : B256) (data : Bytes) :
    signer (someMessage code key data) = key := by
  show ((State.setStorVal .empty 0 0 key).get 0).stor.get 0 = key
  rw [State.setStorVal_get_self]
  exact Stor.get_set_self _ _ _

/-- Address 1 holds no code in that world, so no delegation. -/
theorem someMessage_direct (code : ByteArray) (key : B256) (data : Bytes) :
    Direct (someMessage code key data) := by
  show getDelegatedCodeAddress ((State.setStorVal .empty 0 0 key).get 1).code = none
  rw [State.setStorVal_get_ne _ (by decide)]
  decide

/-- For any code, any word in slot 0 and any calldata there is a message that meets every
hypothesis of the rule but the outcome, and its frame has an execution. Whether that
execution ends without an error depends on the code. -/
theorem entry_exists (code : ByteArray) (key : B256) (data : Bytes)
    (short : data.length < 2 ^ 256) :
    ∃ (msg : Msg) (out : Execution), Nonempty (Exec 0 (initSevm msg) (initDevm msg) out) ∧
      msg.code = code ∧ Covered msg.benv.stat.fork ∧ msg.data.length < 2 ^ 256 ∧
      signer msg = key ∧ Direct msg ∧ msg.data = data := by
  obtain ⟨out, run⟩ :=
    runs 0 (initSevm (someMessage code key data)) (initDevm (someMessage code key data))
  exact ⟨_, out, run, rfl, .inl rfl, short, someMessage_signer code key data,
    someMessage_direct code key data, rfl⟩

/-- The rule at a call site. When an instruction of any frame starts a message and the machine
enters `code` for it, for an account whose slot 0 holds the signer, then what the rule says of
a message holds of that frame: with empty calldata a successful end leaves the accounts, and
with calldata it is authorized. A wallet's account is called in such a frame when a relayer
contract submits the payment. -/
theorem rule_child {code : ByteArray} {primary expected : Nat}
    (rule : SignerOnlyPayment code primary expected)
    {frame : Jaune.Frame} {child : Evm} (entered : frame.enter = .run child)
    (image : child.sta.code = code) (fork : Covered child.sta.benvStat.fork)
    (size : child.sta.data.length < 2 ^ 256)
    (slot : (child.dyna.getStorVal child.sta.currentTarget 0).toNat = primary)
    (direct : Frame.Direct child.dyna) {post : Devm}
    (run : Exec child.pc child.sta child.dyna (.ok post)) :
    if child.sta.data.length = 0 then post.state = child.dyna.state
    else Frame.Authorized child.sta child.dyna post := by
  obtain ⟨benv, -, rfl⟩ := Frame.enter_run_inv entered
  exact rule.2.2 _ post run image fork size slot direct

/-! ## A contract that fails the rule and one that satisfies it for lack of successes -/

/-- The shortest contract: STOP. Every call succeeds, with or without a signature. -/
def «open» : ByteArray := ⟨#[0x00]⟩

/-- A call of `open` with one byte of calldata succeeds. -/
theorem open_succeeds (key : B256) :
    Nonempty (Exec 0 (initSevm (someMessage «open» key [0])) (initDevm (someMessage «open» key [0]))
      (.ok (initDevm (someMessage «open» key [0])))) :=
  ⟨.halt (Evm.step_last (l := .stop) (show ByteArray.getInst «open» 0 = _ from rfl))⟩

/-- The rule fails for `open`, whatever the inputs below 2^256: when slot 0 holds the signer,
a call with one byte of calldata succeeds, and one byte is no signed payment. -/
theorem open_not_rule (primary expected : Nat) (word : expected < 2 ^ 256) :
    ¬ SignerOnlyPayment «open» primary expected := by
  rintro ⟨-, rfl, guarded⟩
  obtain ⟨run⟩ := open_succeeds primary.toB256
  have slot : (signer (someMessage «open» primary.toB256 [0])).toNat = primary := by
    rw [someMessage_signer, B256.toNat_toB256_of_lt word]
  have found := guarded _ _ run rfl (.inl rfl) (show (1 : Nat) < 2 ^ 256 by decide) slot
    (someMessage_direct _ _ _)
  have nonempty : (someMessage «open» primary.toB256 [0]).data.length ≠ 0 :=
    show ([0] : Bytes).length ≠ 0 by decide
  rw [ite_eq_right nonempty] at found
  exact absurd found.1 (show ([0] : Bytes).length ≠ 160 by decide)

/-- A contract that never succeeds: REVERT. -/
def shut : ByteArray := ⟨#[0xfd]⟩

/-- No frame that runs `shut` ends without an error. -/
theorem shut_fails {msg : Msg} {post : Devm} (image : msg.code = shut)
    (run : Exec 0 (initSevm msg) (initDevm msg) (.ok post)) : False := by
  have last : Linst.At (initSevm msg).code 0 .revert := by
    show ByteArray.getInst msg.code 0 = _
    rw [image]
    rfl
  exact Linst.not_run_revert_ok (Exec.last_inv run last).symm

/-- `shut` satisfies the candidate without inputs: no call succeeds. -/
theorem shut_bare : Bare shut :=
  fun _ _ _ run image _ _ _ _ => (shut_fails image run).elim

/-- For `shut` the rule holds for exactly the inputs that the evaluator accepts, as it does
for a single-signer account. The rule alone does not say that a payment can be made: an
account that refuses every call satisfies it. -/
theorem shut_iff (primary expected : Nat) :
    SignerOnlyPayment shut primary expected ↔ evaluate primary expected = true :=
  iff_of_bare shut_bare primary expected

#print axioms message_length
#print axioms request_length
#print axioms named_iff
#print axioms rejects_of_rule
#print axioms rule_of_tied
#print axioms rule_iff_of_accepted
#print axioms not_rule_of_refused
#print axioms iff_of_bare
#print axioms rule_of_large
#print axioms entry_exists
#print axioms rule_child
#print axioms open_not_rule
#print axioms shut_iff

end SignerOnlyPayment

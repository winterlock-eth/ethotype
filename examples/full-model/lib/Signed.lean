import rules.SignerOnlyPaymentCandidates
import Blanc.Lift.Ecrecover

/-!
# signer-only-payment in Blanc's terms

The rule `SignerOnlyPayment` imports the model only, so it has its own definitions for three
things that Blanc defines too: the forks, the reader of a calldata word and the answer of
ECRECOVER. This file proves that they are Blanc's, and that the rule follows from the
statement about any frame with an empty stack and no memory. A proof for an account starts
there. The file also holds the evaluator that such a proof gives to the checker. Everything
here holds for any code.
-/

open Jaune Blanc Blanc.Lift

namespace SignerOnlyPayment

/-- The forks of the rule are the forks that Blanc's lifting theorems cover. -/
theorem covered_iff (fork : Fork) : Covered fork ↔ CoveredFork fork := by
  unfold Covered CoveredFork coveredForks
  simp only [List.mem_cons, List.not_mem_nil, or_false]

/-- `word` is Blanc's reader of a calldata word. -/
theorem word_eq (s : Sevm) (i : B256) : word s.data i.toNat = Sevm.dataWord s i := rfl

/-- `recovered` is Blanc's `ecrecoverOutput`. The two run the precompiled contract on
different machines with the same calldata and the same gas. -/
theorem recovered_eq (input : Bytes) : recovered input = ecrecoverOutput input := by
  have paid : gasEcrecover ≤ (recoveryMachine input).dyna.gasLeft := Nat.le_refl _
  unfold recovered
  rw [executeEcrecover_eq paid]
  rfl

/-- ECRECOVER answers with no bytes or with one address as a word. -/
theorem recovered_spectrum (input : Bytes) :
    recovered input = [] ∨ ∃ a : Adr, recovered input = a.toB256.toBytes := by
  rw [recovered_eq]
  exact ecrecoverOutput_spectrum input

/-- On any machine that holds the charge, the precompiled contract answers `recovered` of the
machine's calldata. So `recovered` does not depend on the machine that its definition names. -/
theorem executeEcrecover_recovered {evm : Evm} (paid : gasEcrecover ≤ evm.dyna.gasLeft) :
    executeEcrecover evm = .ok gasEcrecover (recovered evm.sta.data) := by
  rw [recovered_eq]
  exact executeEcrecover_eq paid

/-- The candidate about any fresh frame implies the rule: the first state of a message has an
empty stack and no memory. -/
theorem rule_of_frame {code : ByteArray} {primary expected : Nat}
    (frame : FromFrame code primary expected) : SignerOnlyPayment code primary expected :=
  ⟨frame.1, frame.2.1, fun msg post run image fork size slot direct =>
    frame.2.2 (initSevm msg) (initDevm msg) post run image fork rfl rfl size slot direct⟩

/-- The inputs for which the rule can hold: the signer is not zero and slot 0 holds it. A
proof for an account shows that the rule holds for exactly these. -/
def evaluate (primary expected : Nat) : Bool := decide (expected ≠ 0 ∧ primary = expected)

#print axioms covered_iff
#print axioms recovered_eq
#print axioms executeEcrecover_recovered
#print axioms rule_of_frame

end SignerOnlyPayment

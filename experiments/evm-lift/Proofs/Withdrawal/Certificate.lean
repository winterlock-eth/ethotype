import Proofs.Withdrawal.Liveness
import Proofs.Authorization.Certificate

namespace Payment

theorem spendCertificate (primary expected : Nat) :
    spending Blanc.Lift.PccSingle.code primary expected ↔ evaluate primary expected = true := by
  constructor
  · exact fun h => (certificate primary expected).mp h.1
  · intro ok
    have safety := (certificate primary expected).mpr ok
    refine ⟨safety, fun s b image slot fresh fork direct ready => ?_⟩
    apply liveness image fresh fork direct _ ready
    intro zero
    apply safety.1
    rw [← safety.2.1, ← slot, zero]
    rfl

#print axioms spendCertificate
end Payment

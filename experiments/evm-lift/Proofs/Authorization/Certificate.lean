import Proofs.Authorization.Payment

namespace Payment

def evaluate (primary expected : Nat) : Bool :=
  decide (expected ≠ 0 ∧ primary = expected)

theorem certificate (primary expected : Nat) :
    property Blanc.Lift.PccSingle.code primary expected ↔ evaluate primary expected = true := by
  simp only [evaluate, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨nz, eq⟩
    exact ⟨nz, eq, fun _ _ _ image _ fresh fork bound direct run =>
      payment image fresh fork bound direct run⟩

#print axioms certificate
end Payment

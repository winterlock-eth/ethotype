import Target

def evaluate (primary _secondary expected : Nat) : Bool :=
  decide (expected ≠ 0 ∧ primary = expected)

theorem certificate (primary secondary expected : Nat) :
    Target.property Target.runtime primary secondary expected ↔
      evaluate primary secondary expected = true := by
  simp only [evaluate, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  · rintro ⟨hne, rfl⟩
    refine ⟨hne, rfl, fun s => ?_⟩
    constructor
    · exact fun h => h.2.2.2
    · rintro rfl
      exact ⟨rfl, hne, ⟨rfl, rfl⟩, rfl⟩

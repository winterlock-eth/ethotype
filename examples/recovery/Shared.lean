import Target

def evaluate (primary secondary expected : Nat) : Bool :=
  decide (expected ≠ 0 ∧ primary = expected ∧ (secondary = 0 ∨ secondary = expected))

theorem certificate (primary secondary expected : Nat) :
    Target.property Target.runtime primary secondary expected ↔
      evaluate primary secondary expected = true := by
  simp only [evaluate, decide_eq_true_eq]
  constructor
  · intro h
    refine ⟨h.1, h.2.1, ?_⟩
    by_cases zero : secondary = 0
    · exact Or.inl zero
    · exact Or.inr ((h.2.2 secondary).mp
        ⟨rfl, zero, ⟨rfl, rfl⟩, Or.inr rfl⟩)
  · rintro ⟨hne, rfl, same⟩
    refine ⟨hne, rfl, fun s => ?_⟩
    constructor
    · rintro ⟨_, nz, _, eq | eq⟩
      · exact eq
      · exact eq.trans (same.resolve_left (fun zero => nz (eq.trans zero)))
    · rintro rfl
      exact ⟨rfl, hne, ⟨rfl, rfl⟩, Or.inl rfl⟩

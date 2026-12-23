import Target

-- Derive the outsider guarantee from the existing Guarded proof.
theorem certificate (hp : Target.p0 Target.runtime) : Target.property Target.runtime := by
  intro owner caller balance outside
  have result := hp owner caller balance
  rw [ite_eq_right outside] at result
  exact result

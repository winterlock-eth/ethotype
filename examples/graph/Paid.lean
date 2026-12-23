import Target

-- Reuse the same Guarded proof for the owner's payment.
theorem certificate (hp : Target.p0 Target.runtime) : Target.property Target.runtime := by
  intro owner balance
  have result := hp owner owner balance
  rw [ite_eq_left (rfl : owner = owner)] at result
  exact result

import Target

-- SLOAD then CALLER puts the caller on top.
theorem certificate : Target.property Target.runtime := by
  intro owner caller balance
  change (if caller = owner then some balance else some 0) =
    some (if caller = owner then balance else 0)
  split <;> rfl

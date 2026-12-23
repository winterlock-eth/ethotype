import Target

-- CALLER then SLOAD puts the owner on top.
theorem certificate : Target.property Target.runtime := by
  intro owner caller balance
  change (if owner = caller then some balance else some 0) =
    some (if caller = owner then balance else 0)
  by_cases same : owner = caller
  · simp [same]
  · simp [same, Ne.symm same]

import Target
theorem certificate : Target.property Target.runtime := by
  unfold Target.property
  decide +kernel

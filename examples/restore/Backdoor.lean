import Target

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

-- A single counterexample refutes the universal rule. Neither device signed.
theorem certificate : ¬ Target.property Target.runtime := by
  intro followsRule
  have adminAlone := followsRule false false true
  change some true = some false at adminAlone
  contradiction

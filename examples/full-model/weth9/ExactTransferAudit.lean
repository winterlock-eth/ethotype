import lib.Audit
import weth9.ExactTransferFacts
import rules.ExactTransferSanity

/-!
What the theorems about `exact-transfer` rest on: the two facts about WETH9 and the checks of
the statement. See `lib/Audit.lean` for what the walk reports and when it fails.
-/

-- WETH9. `Success.run_of_exec` names `lift_sound`, and that names `lift_sound_noStateGas`
-- only inside its proof.
#audit Weth9.reads Weth9.transfer_requires Weth9.unpaid through Blanc.Lift.lift_sound_noStateGas

-- The token of the sanity file and the contract that fails the rule.
#audit ExactTransfer.tiny_rule ExactTransfer.still_not_rule ExactTransfer.shut_rule through Blanc.Lift.lift_sound_noStateGas

#imports weth9.ExactTransferFacts

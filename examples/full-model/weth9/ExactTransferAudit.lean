import lib.Audit
import weth9.ExactTransferFacts
import weth9.ExactTransfer
import rules.ExactTransferSanity

/-!
What the theorems about `exact-transfer` rest on: the theorem for WETH9, the two facts it is
built from, and the checks of the statement. See `lib/Audit.lean` for what the walk reports
and when it fails.
-/

-- WETH9. `Success.run_of_exec` names `lift_sound`, and that names `lift_sound_noStateGas`
-- only inside its proof.
#audit Weth9.reads Weth9.transfer_requires Weth9.unpaid through Blanc.Lift.lift_sound_noStateGas

-- The token of the sanity file and the contract that fails the rule.
#audit ExactTransfer.tiny_rule ExactTransfer.still_not_rule ExactTransfer.shut_rule through Blanc.Lift.lift_sound_noStateGas

#imports weth9.ExactTransferFacts

-- The theorem. It names `Weth9.reads` and `Weth9.moves`, and both reach `lift_sound` through
-- `Success.run_of_exec`.
#audit Weth9.exact_transfer through Blanc.Lift.lift_sound_noStateGas

#imports weth9.ExactTransfer

import lib.Audit
import weth9.Lifted
import weth9.QuietTransfer

/-!
What the theorems about WETH9 rest on. See `lib/Audit.lean` for what the walk reports and
when it fails.
-/

-- The certificate and what Blanc's soundness theorems give for it.
-- `lift_sound` names `lift_sound_noStateGas` only inside its proof.
#audit Weth9.cert_check Weth9.lifted Weth9.lifted_prefix through Blanc.Lift.lift_sound_noStateGas

-- The theorem. `QuietTransfer.quiet_of_no_reach` names `reach_of_parentPrefix_noStateGas`
-- only inside its proof.
#audit Weth9.quiet_transfer through Blanc.Lift.reach_of_parentPrefix_noStateGas

#imports weth9.QuietTransfer

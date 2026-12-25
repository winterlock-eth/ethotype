import lib.Audit
import dai.Lifted
import dai.QuietTransfer

/-!
What the theorems about DAI rest on. See `lib/Audit.lean` for what the walk reports and when it
fails.
-/

-- The certificate and what Blanc's soundness theorems give for it.
-- `lift_sound` names `lift_sound_noStateGas` only inside its proof.
#audit Dai.cert_check Dai.lifted Dai.lifted_prefix through Blanc.Lift.lift_sound_noStateGas

-- The theorem. `QuietTransfer.quiet_of_no_reach` names `reach_of_parentPrefix_noStateGas`
-- only inside its proof.
#audit Dai.quiet_transfer through Blanc.Lift.reach_of_parentPrefix_noStateGas

#imports dai.QuietTransfer

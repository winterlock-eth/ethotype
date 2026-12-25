import lib.Audit
import dai.Lifted

/-!
What the facts about DAI rest on. See `lib/Audit.lean` for what the walk reports and when it
fails.
-/

-- The certificate and what Blanc's soundness theorems give for it.
-- `lift_sound` names `lift_sound_noStateGas` only inside its proof.
#audit Dai.cert_check Dai.lifted Dai.lifted_prefix through Blanc.Lift.lift_sound_noStateGas

#imports dai.Lifted

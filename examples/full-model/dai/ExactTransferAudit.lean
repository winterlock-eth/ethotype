import lib.Audit
import dai.ExactTransferFacts
import dai.ExactTransfer
import dai.ExactTransferTerm

/-!
What the theorems about `exact-transfer` for DAI rest on: the theorem, the two facts it is
built from, and its published form. See `lib/Audit.lean` for what the walk reports and when
it fails.
-/

-- The two parts. `Success.run_of_exec` names `lift_sound`, and that names
-- `lift_sound_noStateGas` only inside its proof.
#audit Dai.reads Dai.moves through Blanc.Lift.lift_sound_noStateGas

#imports dai.ExactTransferFacts

-- The theorem. It names `Dai.reads` and `Dai.moves`, and both reach `lift_sound` through
-- `Success.run_of_exec`.
#audit Dai.exact_transfer through Blanc.Lift.lift_sound_noStateGas

-- The published form. It names `Dai.exact_transfer` and the equivalence of the two forms.
#audit Dai.exact_transfer_term through Blanc.Lift.lift_sound_noStateGas

#imports dai.ExactTransfer

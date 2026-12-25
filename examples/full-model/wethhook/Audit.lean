import lib.Audit
import wethhook.Lifted
import wethhook.ManagerOnlyEntry

/-!
What the theorems about WETHHook rest on. See `lib/Audit.lean` for what the walk reports and
when it fails.
-/

-- The certificate and what Blanc's soundness theorems give for it.
-- `lift_sound` names `lift_sound_noStateGas` only inside its proof.
#audit Wethhook.cert_check Wethhook.lifted Wethhook.lifted_prefix through Blanc.Lift.lift_sound_noStateGas

-- The theorem. `Success.run_of_exec` names `lift_sound`, and that names
-- `lift_sound_noStateGas` only inside its proof.
#audit Wethhook.manager_only_entry through Blanc.Lift.lift_sound_noStateGas

#imports wethhook.ManagerOnlyEntry

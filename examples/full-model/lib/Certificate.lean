import lib.OwnChain
import Blanc.Lift.Cursor

/-!
# From a checked certificate to quiet-transfer

For bytes whose lifting certificate Lean's kernel has checked, a frame calls only if the
lifted program can walk from its first tree to a call instruction. What is left to prove
for a token is that this walk does not exist on the two selectors.

Nothing here mentions a token.
-/

open Jaune Blanc Blanc.Lift

namespace QuietTransfer

/-- The forks of the rule are forks that Blanc's lifting theorems cover. -/
theorem Covered.blanc {fork : Fork} (covered : Covered fork) : CoveredFork fork := by
  unfold CoveredFork coveredForks
  rcases covered with rfl | rfl | rfl | rfl <;> decide

/-- Take bytes with a checked certificate and a frame that runs them from the first
instruction on a covered fork, in any first state and with any outcome. If the lifted program
cannot walk from its first tree in that state to a call instruction, then no point of the
execution starts a message. -/
theorem quiet_of_no_reach {code : ByteArray} {c : Cert} (check : Cert.check code c = true)
    {s : Sevm} {b : Devm} {out : Execution} (run : Exec 0 s b out)
    (image : s.code = code) (fork : Covered s.benvStat.fork)
    (never : ∀ T, Reach (StepIn ⟨0, s, b, out, run⟩) c.prog s ((Cursor.start c).conf b) T →
      AtExec T → False) :
    ∀ n ∈ Exec.rawNodes run, ¬ Calls n := by
  apply quiet_of_own_chain
  rintro n chain ⟨frame, resume, pc, step⟩
  obtain ⟨x, here, -, -⟩ := Evm.step_spawn_inv step
  obtain ⟨κ, reach, ok⟩ := reach_of_parentPrefix_noStateGas check
    (R := ⟨0, s, b, out, run⟩) rfl image fork.blanc.rules_stateGas_none chain
  obtain ⟨g, tree, -⟩ := ok.tree_of_exec here
  exact never _ reach ⟨x, g, tree⟩

#print axioms quiet_of_no_reach

end QuietTransfer

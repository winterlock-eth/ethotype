import account.Authorization
import account.Accept
import Blanc.Lift.MutableCallPost

/-!
A copy of `experiments/evm-lift/Proofs/Authorization/Transfer.lean`: the proof of the wallet
theorem as it was first written. Changed for this folder: the imports; `PccSingle` is
`PccAccount`. Nothing else.
-/

open Jaune Blanc Blanc.Lift OwnerEvm Blanc.Lift.PccAccount
namespace Payment
set_option maxHeartbeats 850000

private theorem inc {n : B256} (nz : (1 : B256) + n ≠ 0) :
    ((1 : B256) + n).toNat = n.toNat + 1 := by
  have bound := n.toNat_lt
  have ne : ((1 : B256) + n).toNat ≠ (0 : B256).toNat := fun eq => nz (B256.toNat_inj _ _ eq)
  rw [B256.toNat_add, B256.toNat_one, Nat.lo, B256.toNat_zero] at ne
  rw [B256.toNat_add, B256.toNat_one, Nat.lo]
  omega

private theorem handoff {s : Sevm} {b : Devm} {M : Mem} {gas : Nat} {n : B256} {post : Devm}
    (fork : CoveredFork s.benvStat.fork)
    (changed : (b.getStorVal s.currentTarget 2).toNat = n.toNat + 1)
    (path : SFunc.RunCut cert.prog s [] (St b [] M gas) t_0065_c0 (.done (.halted post))) : Sent s post n := by
  ow at path
  obtain ⟨afterCall, step, tail⟩ := ric_next path
  obtain ⟨flag, effect⟩ := ri_call_post fork step
  rw [St.self effect.stack (rfl : afterCall.memory = _)] at tail
  ow at tail
  obr tail with ok
  have done := ric_stop tail
  have final : post.state = afterCall.state := by
    injection done with h
    injection h with h
    rw [h]
    rfl
  have good := nonzero ok
  have recover {g : B256} {fuel : Nat} {d : Devm}
      (call : Ninst.Run s (St b [g, Sevm.dataWord s 0, Sevm.dataWord s 32, 0, 0, 0, 0] M fuel)
        (.exec .call) d) (stack : d.stack = [flag]) (endState : post.state = d.state) : Sent s post n := by
    have ops := pref_append [g, Sevm.dataWord s 0, Sevm.dataWord s 32, 0, 0, 0, 0] ([] : List B256)
    rcases of_run_call_val_with_depth_frame (xs := []) ops call fork with bad | entered
    · rw [stack] at bad
      exact (good (pref_head_unique bad.1 (pref_append [flag] [])).symm).elim
    obtain ⟨parent, child, xl, dp, na, code, avail, pc, _, _, _, state, _, _, _, _, filled,
      processed, clean, _, settled, _⟩ := entered
    refine ⟨parent, child, xl, _, na, code, dp, filled, ?_, processed, clean, endState.trans settled⟩
    unfold Devm.getStorVal Devm.getAcct
    rw [state]
    exact changed
  exact recover step effect.stack final

theorem transfer {s : Sevm} {b : Devm} {M : Mem} {gas : Nat} {post : Devm}
    (fork : CoveredFork s.benvStat.fork)
    (path : SFunc.RunCut cert.prog s [] (St b [] M gas) t_0057_c0 (.done (.halted post))) :
    Sent s post (b.getStorVal s.currentTarget 2) := by
  have hS := fork.shanghaiOnwards
  ow at path
  obr path with ok
  apply handoff fork _ path
  change ((Devm.getStor (afterSstore s (afterSload s b 2) 2
    (1 + b.getStorVal s.currentTarget 2)) s.currentTarget).get 2).toNat = _
  rw [afterSstore_getStor_self, Stor.get_set_ite, ite_eq_left rfl]
  exact inc (nonzero ok)
end Payment

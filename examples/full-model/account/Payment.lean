import account.Recovery
import account.Transfer

/-!
A copy of `experiments/evm-lift/Proofs/Authorization/Payment.lean`: the proof of the wallet
theorem as it was first written. Changed for this folder: the imports; `PccSingle` is
`PccAccount`; `lifted` is `Account.lifted` of `account/Lifted.lean`; `code` in the statement of
`payment` is written `PccAccount.code`, which Lean 4.36 needs there. Nothing else.
-/

open Jaune Blanc Blanc.Lift OwnerEvm Blanc.Lift.PccAccount
namespace Payment
set_option maxHeartbeats 450000

private theorem canonical {input : Bytes} {owner : B256}
    (h : Bytes.toB256 (ecrecoverOutput input) = owner) (nz : owner ≠ 0) :
    ecrecoverOutput input = owner.toBytes := by
  rcases ecrecoverOutput_spectrum input with bad | ⟨a,ok⟩
  · rw [bad] at h
    exact (nz h.symm).elim
  · rw [ok, B256.toB256_toBytes] at h
    exact ok.trans (congrArg B256.toBytes h)

private theorem guard {s : Sevm} {b : Devm} {x : B256} {m : Mem} {gas : Nat} {post : Devm}
    (fork : CoveredFork s.benvStat.fork)
    (path : SFunc.RunCut cert.prog s [] (St b [x] m gas) t_0050_c0 (.done (.halted post))) :
    x = b.getStorVal s.currentTarget 0 ∧ Sent s post (b.getStorVal s.currentTarget 2) := by
  refine ⟨guard_slot fork path, ?_⟩
  have hS := fork.shanghaiOnwards
  ow at path
  obr path with passes
  have sent := transfer fork path
  rw [afterSload_getStorVal] at sent
  exact sent

theorem payment {s : Sevm} {b d : Devm} (image : s.code = PccAccount.code)
    (fresh : b.stack = [] ∧ b.memory = .empty) (fork : CoveredFork s.benvStat.fork)
    (bound : s.data.length < 2^256)
    (direct : Direct b) (run : Exec 0 s b (.ok d)) : Outcome s b d := by
  have hS := fork.shanghaiOnwards
  obtain ⟨f, hf, srun⟩ := Account.lifted image fork run
  have hf0 : cert.prog[0]? = some t_0000_c0 := rfl
  rw [hf0] at hf
  cases hf
  rw [St.self fresh.1 fresh.2] at srun
  have path := SFunc.Run.cut srun
  clear srun
  ow at path
  rcases ric_branch path with ⟨test, _, path⟩ | ⟨test, _, path⟩
  · ow at path
    obr path with empty
    onorm at empty
    have zero : s.data.length = 0 := by omega
    rw [Outcome, ite_eq_left zero]
    ow at path
    have done := ric_stop path
    injection done with h
    injection h with h
    rw [h]
    rfl
  have length : s.data.length = 160 := by
    onorm at test
    omega
  rw [Outcome, ite_eq_right (show s.data.length ≠ 0 by omega)]
  constructor
  · exact length
  ow at path
  obtain ⟨_, step, path⟩ := ric_next path
  obtain ⟨_, rfl⟩ := ri_mstore8 step
  clear step
  ow at path
  okec at path
  ow at path
  ocall path with mid flag out hp len ans kept
  rw [← hp.memory] at path
  ow at path
  obr path with ok
  have one : flag = 1 := hp.flag.resolve_left (nonzero ok)
  rw [one] at hp ans
  clear kept
  ow at path
  obr path with nonzeroWord
  obtain ⟨matchKey, sent⟩ := guard fork path
  have owner : Bytes.toB256 (mid.memory.read 160 32).1 = b.getStorVal s.currentTarget 0 :=
    matchKey.trans (unchanged hp.stor 0)
  have nz : b.getStorVal s.currentTarget 0 ≠ 0 := fun h => nonzero nonzeroWord (owner.trans h)
  have recov := recovered (n := b.getStorVal s.currentTarget 2) (mid := mid) (out := out)
    fork direct (ans rfl) hp
  refine ⟨nz, canonical (recov.symm.trans owner) nz, ?_⟩
  have same : mid.getStorVal s.currentTarget 2 = b.getStorVal s.currentTarget 2 :=
    unchanged hp.stor 2
  rw [same] at sent
  exact sent

#print axioms payment
end Payment

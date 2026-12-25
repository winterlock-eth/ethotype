import account.Lifted
import OwnerEvm.Walk
import OwnerEvm.Norm

/-!
A copy of `experiments/evm-lift/Proofs/Authorization/Accept.lean`: the proof of the wallet
theorem as it was first written. Changed for this folder: the imports; `PccSingle` is
`PccAccount`; `lifted` is `Account.lifted` of `account/Lifted.lean`. Nothing else.
-/

open Jaune Blanc Blanc.Lift OwnerEvm
set_option maxHeartbeats 850000

theorem nonzero {x : B256} (h : B256.eqCheck x 0 = 0) : x ≠ 0 := by
  intro hx
  subst x
  exact (by decide : B256.eqCheck 0 0 ≠ 0) h

theorem unchanged {s : Sevm} {b m : Devm}
    (h : ∀ a, m.getStor a = (afterSload s b 2).getStor a) (k : Nat) :
    m.getStorVal s.currentTarget k.toB256 = b.getStorVal s.currentTarget k.toB256 := by
  rw [getStorVal_eq_sto, getStorVal_eq_sto, sto_of_stor h, sto_afterSload]

namespace Blanc.Lift.PccAccount
theorem guard_slot {s : Sevm} {b : Devm} {x : B256} {m : Mem} {gas : Nat} {r : Seg}
    (fork : CoveredFork s.benvStat.fork)
    (path : SFunc.RunCut cert.prog s [] (St b [x] m gas) t_0050_c0 r) :
    x = b.getStorVal s.currentTarget 0 := by
  have hS := fork.shanghaiOnwards
  ow at path
  obr path with passes
  by_contra h
  have ne := Ne.symm h
  change B256.eqCheck (B256.eqCheck (b.getStorVal s.currentTarget 0) x) 0 = 0 at passes
  simp [B256.eqCheck, ne] at passes
  exact (by decide : (1 : B256) ≠ 0) passes
#print axioms guard_slot
theorem accepted {s : Sevm} {b d : Devm} (image : s.code = code)
    (fresh : b.stack = [] ∧ b.memory = .empty) (fork : CoveredFork s.benvStat.fork)
    (bound : s.data.length < 2^256) (nonempty : s.data.length ≠ 0)
    (run : Exec 0 s b (.ok d)) :
    s.data.length = 160 ∧ ∃ (mid : Devm) (mem : Mem) (out : Bytes),
      StaticAnswered s (afterSload s b 2) (1 : B256).toAdr (mem.read 0 128).1 out ∧
      StaticCallPost (afterSload s b 2) mid [] mem 0 128 160 32 1 out ∧
      let x := Bytes.toB256 (mid.memory.read 160 32).1
      x ≠ 0 ∧ x = b.getStorVal s.currentTarget 0 := by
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
    omega
  constructor
  · onorm at test
    omega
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
  have matchKey := guard_slot fork path
  refine ⟨mid, _, out, ans rfl, hp, nonzero nonzeroWord, ?_⟩
  exact matchKey.trans (unchanged hp.stor 0)
#print axioms accepted
end Blanc.Lift.PccAccount

import Proofs.Withdrawal.Base
open Jaune Blanc Blanc.Lift OwnerEvm Blanc.Lift.PccSingle
namespace Payment
set_option maxHeartbeats 450000
variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat}

-- The empty recipient consumes no child gas. Include the maximum address
-- access and new-account costs even when the recipient already exists.
private theorem sendStep {toW value : B256}
    (fork : CoveredFork s.benvStat.fork) (dynamic : s.isStatic = false) (depth : s.depth ≠ 0)
    (positive : value ≠ 0) (funded : ¬ b.getBal s.currentTarget < value)
    (plain : b.getCode toW.toAdr = ByteArray.empty)
    (ordinary : s.benvStat.rules.isPrecomp toW.toAdr = false)
    (floor : 37000 ≤ G) (bound : G < 2^256) (M : Mem) :
    ∃ post, Ninst.RunCompiled s
      (St b [G.toB256,toW,value,0,0,0,0] M G) (.exec .call) post ∧
      post.stack = [1] ∧ 16 ≤ post.gasLeft ∧ post.error = b.error ∧
      ∃ mid, b.state.subBal s.currentTarget value = some mid ∧
        post.state = mid.addBal toW.toAdr value := by
  let base := St b [] M G
  let d := addAccessedAddress base toW.toAdr
  have route : accessDelegation d toW.toAdr = (false,toW.toAdr,ByteArray.empty,0,d) := by
    have h : d.state.getCode toW.toAdr = ByteArray.empty := plain
    unfold accessDelegation
    dsimp only
    rw [h]
    rfl
  let acc := accessCost toW.toAdr b.accessedAddresses
  let create := if ¬ (d.getAcct toW.toAdr).Empty then 0 else gNewAccount
  let fee := acc + create + gasCallValue
  have cost : fee ≤ 36600 := by
    have ha : acc ≤ 2600 := accessCost_le
    have hc : create ≤ 25000 := by unfold create gNewAccount; split <;> decide
    unfold fee gasCallValue
    omega
  have nz : value.toNat ≠ 0 := fun h => positive (B256.toNat_inj _ _ (h.trans B256.toNat_zero.symm))
  let left := except64th (G - fee)
  have split : calculateMsgCallGas value.toNat G.toB256.toNat d.gasLeft 0 fee =
      (left + fee, left + gCallStipend) := by
    rw [B256.toNat_toB256_of_lt bound]
    exact calculateMsgCallGas_all nz (Nat.le_refl G) (show fee ≤ G by omega)
  have covered : left + fee + 0 ≤ G := by unfold left except64th; omega
  have ext : base.extCost [(0,0),(0,0)] = 0 := by
    change calculateMemoryGasCost M.size - calculateMemoryGasCost M.size = 0
    exact Nat.sub_self _
  obtain ⟨post, run, stk, _, gas, err, _, _, _, _, _, effect⟩ :=
    Ninst.runCompiled_call_nonzero_codeFree
      (devm := St b [G.toB256,toW,value,0,0,0,0] M G) (s := [])
      (gw := G.toB256) (cw := toW) (vw := value) (iiw := 0) (isw := 0) (oiw := 0) (osw := 0)
      (acc := acc) (create := create) (fork.callEra false) rfl positive ext route rfl rfl
      split covered dynamic funded depth ordinary rfl (by decide)
  refine ⟨post,run,stk,?_,err,effect⟩
  rw [gas]
  unfold gCallStipend
  omega


theorem send {origin : Devm} (fork : CoveredFork s.benvStat.fork)
    (ready : Ready s origin) (gas : 38000 ≤ G) (bound : G < 2^256)
    (plain : b.getCode (Sevm.dataWord s 0).toAdr = ByteArray.empty)
    (funded : ¬ b.getBal s.currentTarget < Sevm.dataWord s 32)
    (clean : b.error = none)
    (state : b.state = origin.state.setStorVal s.currentTarget 2
      (1 + origin.getStorVal s.currentTarget 2)) :
    Finishes s (St b [] M G) t_0065_c0 (Paid s origin) := by
  have push := fork.rules_push0
  unfold t_0065_c0
  refine splitGas 21 (by omega) fun g hg => ?_
  walkP 9
  obtain ⟨afterCall, step, stk, remaining, err, mid, debit, credit⟩ :=
    sendStep (G := g) fork ready.dynamic ready.depth ready.positive funded plain ready.ordinary
      (by omega) (by omega) M
  refine back (fun _ h => .next step h) ?_
  rw [St.self stk (rfl : afterCall.memory = _)]
  payP 16
  walkP 2
  stepP rx_bz (by decide)
  rw [state] at debit
  exact ⟨_,rx_stop,err.trans clean,mid,debit,credit⟩
end Payment

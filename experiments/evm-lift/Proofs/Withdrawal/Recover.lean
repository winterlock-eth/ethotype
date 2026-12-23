import Proofs.Withdrawal.Base
open Jaune Blanc Blanc.Lift OwnerEvm
namespace Payment
set_option maxHeartbeats 450000

private theorem recoverGas {G fee : Nat} (gas : 6000 ≤ G) (bound : G < 2^256) (cost : fee ≤ 2600) :
    ∃ charge child, calculateMsgCallGas 0 G.toB256.toNat G 3 fee = (charge,child) ∧
      charge + 3 ≤ G ∧ gasEcrecover ≤ child ∧
      G - (charge+3) + (child - gasEcrecover) = G - (fee+3003) := by
  let c := except64th (G - 3 - fee)
  have hc : c ≤ G - 3 - fee := by unfold c except64th; omega
  have minEq : min G (except64th (G - 3 - fee)) = c := Nat.min_eq_right (by change c ≤ G; omega)
  refine ⟨c+fee,c,?_,by omega,?_,?_⟩
  · rw [B256.toNat_toB256_of_lt bound]
    simp only [calculateMsgCallGas, ite_eq_right (show ¬ G < fee + 3 by omega), minEq,
      ite_true, Nat.add_zero]
  · unfold gasEcrecover c except64th
    omega
  · unfold gasEcrecover c except64th
    omega

-- A direct call enters the actual precompile and settles synchronously.
private theorem enter {s : Sevm} {p : Devm} {gas : Nat} {code : ByteArray} {out : Bytes}
    (fork : CoveredFork s.benvStat.fork) (paid : gasEcrecover ≤ gas)
    (answer : ecrecoverOutput (p.memory.read 0 128).1 = out) :
    let msg := staticcallSpawnMsg s p gas 1 1 0 128 code false
    let d := (initEvm (msg.withBenv msg.benv)).dyna
    (Frame.ofCall msg).enter = .done (.ok ((d.withGasLeft (gas - gasEcrecover)).withOutput out)) := by
  let msg := staticcallSpawnMsg s p gas 1 1 0 128 code false
  let ev := initEvm (msg.withBenv msg.benv)
  let child := (ev.dyna.withGasLeft (gas - gasEcrecover)).withOutput out
  have bt : msg.benvAfterTransfer = .ok msg.benv := Msg.benvAfterTransfer_of_value_zero rfl
  have pre : (!((msg.withBenv msg.benv).disablePrecompiles) &&
      decide ((msg.withBenv msg.benv).benv.stat.rules.isPrecomp 1)) = true := ecrecover_active fork
  have run : executePrecomp ev 1 = .ok child := by
    change applyPrecompResult ev (executeEcrecover ev) = _
    rw [executeEcrecover_eq (show gasEcrecover ≤ ev.dyna.gasLeft from paid)]
    have outEq : ecrecoverOutput ev.sta.data = out := answer
    rw [outEq]
    rfl
  change (Frame.ofCall msg).enter = .done (.ok child)
  rw [Frame.enter_eq_done_executePrecomp (benv := msg.benv) (adr := 1) bt rfl pre]
  change FrameEntry.done ((Frame.ofCall msg).settle (executePrecomp ev 1)) = _
  rw [run]
  have sweep : msg.benv.stat.rules.settle.touchedSweep = false :=
    fork.shanghaiOnwards.rules_touchedSweep
  have clean : child.error = none := rfl
  rw [Frame.settle_eq_settleMsg_handleErrorWith, executeCode.handleErrorWith_ok]
  simp only [Frame.settleMsg, Frame.ofCall, Bool.false_eq_true, ↓reduceIte,
    processMessage.settle, Except.bind_ok, clean, Option.isSome_none,
    Devm.recordTouch_of_not_touchedSweep sweep]

theorem recoverStep {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {owner : B256}
    (fork : CoveredFork s.benvStat.fork) (depth : s.depth ≠ 0) (direct : Direct b)
    (gas : 6000 ≤ G) (bound : G < 2^256) (size : M.size = 160)
    (answer : ecrecoverOutput (M.read 0 128).1 = owner.toBytes) :
    ∃ post, Ninst.RunCompiled s (St b [G.toB256,1,0,128,160,32] M G) (.exec .staticcall) post ∧
      post.stack = [1] ∧ post.state = b.state ∧ post.error = b.error ∧
      G ≤ post.gasLeft + 5603 ∧ post.gasLeft ≤ G ∧
      post.memory = (M.extends [(0,128),(160,32)]).write 160 owner.toBytes := by
  let base := St b [] M G
  let d := addAccessedAddress base 1
  let fee := accessCost 1 b.accessedAddresses
  have route : accessDelegation d 1 = (false,1,b.getCode 1,0,d) := by
    have h : getDelegatedCodeAddress (d.state.getCode 1) = none := direct
    unfold accessDelegation
    dsimp only
    rw [h]
    rfl
  have ext : base.extCost [(0,128),(160,32)] = 3 := by
    unfold Devm.extCost
    rw [St.memory,size]
    rfl
  have cost : fee ≤ 2600 := accessCost_le
  obtain ⟨charge,childGas,split,covered,paid,remaining⟩ := recoverGas gas bound cost
  let p := callSpawnParent d (charge+3) 0 128 160 32
  let msg := staticcallSpawnMsg s p childGas 1 1 0 128 (b.getCode 1) false
  let child := ((initEvm (msg.withBenv msg.benv)).dyna.withGasLeft
    (childGas - gasEcrecover)).withOutput owner.toBytes
  have entered : (Frame.ofCall msg).enter = .done (.ok child) :=
    enter (s := s) (p := p) (code := b.getCode 1) fork paid answer
  have resume := Resume.run_call_ok (parent := p) (child := child) (oi := 160) (os := 32)
    rfl (show ([] : List B256).length < 1024 by decide)
  refine ⟨_,Ninst.runCompiled_staticcall_doneFrame (s := []) (gw := G.toB256) (tw := 1)
    (iiw := 0) (isw := 128) (oiw := 160) (osw := 32) (acc := fee)
    (fork.callEra false) rfl ext route rfl split covered depth entered resume,
    rfl,rfl,rfl,?_,?_,?_⟩
  · change G ≤ G - (charge+3) + (childGas - gasEcrecover) + 5603
    omega
  · change G - (charge+3) + (childGas - gasEcrecover) ≤ G
    omega
  · change p.memory.write 160 (owner.toBytes.take 32) = _
    rw [List.take_of_length_le (le_of_eq (toBytes_length _))]
    rfl
end Payment

import Proofs.Withdrawal.Guard
import Proofs.Withdrawal.Input
open Jaune Blanc Blanc.Lift OwnerEvm Blanc.Lift.PccSingle
namespace Payment
set_option maxHeartbeats 130000
variable {s : Sevm} {b : Devm}

private theorem credited {post : Devm} (ready : Ready s b) (paid : Paid s b post) :
    Credited s b post := by
  let recipient := (Sevm.dataWord s 0).toAdr
  let amount := Sevm.dataWord s 32
  let value := 1 + b.getStorVal s.currentTarget 2
  let updated := b.state.setStorVal s.currentTarget 2 value
  obtain ⟨_, mid, debit, credit⟩ := paid
  have bal : updated.bal recipient = b.getBal recipient := by
    have h := afterSstore_getBal (sevm := s) (b := b) (key := 2) (value := value) recipient
    change (afterSstore s b 2 value).state.bal recipient = _ at h
    rw [write_state] at h
    exact h
  have unchanged : mid.bal recipient = b.getBal recipient := by
    change updated.subBal s.currentTarget amount = some mid at debit
    unfold State.subBal at debit
    split at debit
    · contradiction
    · injection debit with h
      rw [← h]
      unfold State.bal
      rw [State.setBal_get_ne ready.distinct.symm]
      exact bal
  change (post.state.bal recipient).toNat = (b.getBal recipient).toNat + amount.toNat
  change post.state = mid.addBal recipient amount at credit
  rw [credit]
  change (((mid.setBal recipient (mid.bal recipient + amount)).get recipient).bal).toNat = _
  rw [State.setBal_get_self, Acct.clearIfEmpty_bal]
  change (mid.bal recipient + amount).toNat = _
  rw [unchanged]
  exact B256.toNat_add_eq_of_nof _ _ ready.fits

private theorem resume {G : Nat} {m : Mem} (fork : CoveredFork s.benvStat.fork)
    (dir : Direct (afterSload s b 2)) (ready : Ready s b)
    (owner : b.getStorVal s.currentTarget 0 ≠ 0) (gas : 72500 ≤ G) (bound : G < 2^256)
    (wf : Mem.Wf m) (size : m.size = 160)
    (valid : ecrecoverOutput (m.read 0 128).1 = (b.getStorVal s.currentTarget 0).toBytes) :
    Finishes s (St (afterSload s b 2) [G.toB256,1,0,128,160,32] m G) confirm (Paid s b) := by
  let key := b.getStorVal s.currentTarget 0
  obtain ⟨d, step, stk, state, err, left, le, mem⟩ :=
    recoverStep (G := G) fork ready.depth dir (by omega) bound size valid
  have extended : (m.extends [(0,128),(160,32)]).size = 192 := by
    unfold Mem.extends
    rw [size]
    rfl
  have size' : d.memory.size = 192 := by
    rw [mem]
    exact Mem.size_write_word_of_le extended (by decide)
  have read : Bytes.toB256 (d.memory.read 160 32).1 = key := by
    rw [mem, Mem.read_write_word_of_wf (Mem.Wf.extends _ wf), B256.toB256_toBytes]
  clear valid mem extended wf size
  unfold confirm
  refine back (fun _ h => .next step h) ?_
  rw [St.self stk (rfl : d.memory = _)]
  payP 16
  stepP rx_iszero rfl (by decide)
  stepP rx_push rfl (by decide)
  stepP rx_bz (by decide)
  exact accept fork ready (by omega) (by omega) (state.trans (read_state ..))
    (err.trans ((read_error ..).trans ready.clean)) owner size' read

private theorem finish {G : Nat} (fork : CoveredFork s.benvStat.fork)
    (direct : Direct b) (ready : Ready s b) (owner : b.getStorVal s.currentTarget 0 ≠ 0)
    (gas : 72500 ≤ G) (bound : G < 2^256) :
    Finishes s (St (afterSload s b 2) [G.toB256,1,0,128,160,32]
      (payload s (b.getStorVal s.currentTarget 2)) G) confirm (Paid s b) := by
  let n := b.getStorVal s.currentTarget 2
  let m := payload s n
  let key := b.getStorVal s.currentTarget 0
  have valid : ecrecoverOutput (m.read 0 128).1 = key.toBytes := by
    unfold m
    rw [payload_eq,recovery_input]
    exact ready.signed
  have dir : Direct (afterSload s b 2) := by
    unfold Direct
    rw [afterSload_getCode]
    exact direct
  have wf : Mem.Wf m := by unfold m; rw [payload_eq]; exact scratch_wf s n
  have size : m.size = 160 := payload_size s n
  exact resume fork dir ready owner gas bound wf size valid

theorem liveness (image : s.code = code) (fresh : b.stack = [] ∧ b.memory = .empty)
    (fork : CoveredFork s.benvStat.fork) (direct : Direct b)
    (owner : b.getStorVal s.currentTarget 0 ≠ 0) (ready : Ready s b) : Live s b := by
  obtain ⟨post, path, paid⟩ := dispatch (b := b) fork ready.length ready.budget ready.bounded
    (fun _ gas bound => finish fork direct ready owner gas bound)
  rw [← St.self fresh.1 fresh.2] at path
  obtain ⟨run⟩ := lift_exact cert_check jumps image fork.shanghaiOnwards ⟨t_0000_c0,rfl,path⟩
  exact ⟨post,⟨run⟩,paid,credited ready paid,fun _ e => Exec.result_unique e run⟩

#print axioms liveness
end Payment

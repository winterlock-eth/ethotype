import Proofs.Withdrawal.Recover
open Jaune Blanc Blanc.Lift OwnerEvm Blanc.Lift.PccSingle
namespace Payment
set_option maxHeartbeats 450000

def prepare (s : Sevm) : Mem :=
  let m := Mem.empty.write 0 s.currentTarget.toB256.toBytes
  let m := m.write 10 [0x19]
  m.write 32 s.benvStat.chainId.toB256.toBytes

theorem prepared_size (s : Sevm) : (prepare s).size = 64 := by
  unfold prepare
  dsimp only
  rw [Mem.size_write_word_at,Mem.size_write_cons,Mem.size_write_word_at]
  rfl

theorem frame_size (s : Sevm) (n : B256) : (frame s n).size = 160 := by
  have h : ((prepare s).write 64 n.toBytes).size = 96 := by
    rw [Mem.size_write_word_at, prepared_size]; rfl
  change (((prepare s).write 64 n.toBytes).write 96 (s.data.sliceD 0 64 0)).size = 160
  rw [Mem.size_write_of_size h (by decide) (List.length_sliceD ..)]
  rfl

def payload (s : Sevm) (n : B256) : Mem :=
  let m := frame s n
  (m.write 0 (m.read 10 150).1.keccak.toBytes).write 32 (s.data.sliceD 64 96 0)

theorem payload_eq (s : Sevm) (n : B256) : payload s n = scratch s n := by
  unfold scratch payload
  dsimp only
  rw [Mem.read_snd_eq_self (by rw [frame_size];rfl)]

theorem payload_size (s : Sevm) (n : B256) : (payload s n).size = 160 := by
  have size : ((frame s n).write 0 ((frame s n).read 10 150).1.keccak.toBytes).size = 160 := by
    rw [Mem.size_write_word_at,frame_size];rfl
  unfold payload
  dsimp only
  rw [Mem.size_write_of_size size (by decide) (List.length_sliceD ..)]
  rfl

def confirm : SFunc :=
  .next (.exec .staticcall) (.next (.reg .iszero) (.next (.push [0x0c] (by decide))
    (.branch t_0048_c0 t_000c_c0)))

theorem dispatch {s : Sevm} {b : Devm} {G : Nat} {Q : Devm → Prop}
    (fork : CoveredFork s.benvStat.fork) (len : s.data.length = 160)
    (gas : 75000 ≤ G) (bound : G < 2^256)
    (k : ∀ g, 72500 ≤ g → g < 2^256 →
      Finishes s (St (afterSload s b 2) [g.toB256,1,0,128,160,32]
        (payload s (b.getStorVal s.currentTarget 2)) g) confirm Q) :
    Finishes s (St b [] .empty G) t_0000_c0 Q := by
  have push := fork.rules_push0
  have chain := rules_chainid fork
  unfold t_0000_c0
  payP 21
  stepP rx_calldatasize (by decide)
  walkP 3
  stepP rx_bs (by rw [len]; decide)
  unfold t_0012_c0
  payP 34
  walkP 3
  stepP rx_mstoreN (c := 6) rfl rfl rfl rfl
  walkP 2
  stepP rx_mstore8 (c := 3) (by rw [St.extCost_eq (n := 32) (by rw [Mem.size_write_word_at]; rfl)]; rfl) rfl
  walkP 2
  stepP rx_mstoreN (c := 6) rfl (by rw [Mem.size_write_cons, Mem.size_write_word_at]) rfl rfl
  walkP 1
  refine load fork (by omega) (by decide) fun g _ _ => ?_
  refine splitGas 140 (by omega) fun g' hg => ?_
  walkP 1
  stepP rx_mstoreN (c := 6) rfl (prepared_size s) rfl rfl
  walkP 3
  stepP rx_calldatacopy (c := 15) (by rw [St.extCost_eq (n := 96)
    (by rw [Mem.size_write_word_at,prepared_size];rfl)];rfl) rfl
  walkP 2
  stepP rx_keccakN (c := 60) (i' := 10) (sz' := 150) rfl rfl
    (frame_size s (b.getStorVal s.currentTarget 2)) (by decide) (by decide) rfl rfl (by decide)
  walkP 1
  stepP rx_mstoreN (c := 3) rfl (frame_size s (b.getStorVal s.currentTarget 2)) rfl rfl
  walkP 3
  stepP rx_calldatacopy (c := 12) (by rw [St.extCost_eq (n := 160)
    (by rw [Mem.size_write_word_at,frame_size];rfl)];rfl) rfl
  walkP 6
  exact k g' (by omega) (by omega)

end Payment

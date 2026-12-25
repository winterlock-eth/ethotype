import account.Accept
import account.Authorization

/-!
A copy of `experiments/evm-lift/Proofs/Authorization/Payload.lean`: the proof of the wallet
theorem as it was first written. Changed for this folder: the imports. Nothing else.
-/

open Jaune Blanc Blanc.Lift OwnerEvm
namespace Payment
set_option maxHeartbeats 900000

def frame (s : Sevm) (nonce : B256) : Mem :=
  let m := Mem.empty.write 0 s.currentTarget.toB256.toBytes
  let m := m.write 10 [0x19]
  let m := m.write 32 s.benvStat.chainId.toB256.toBytes
  let m := m.write 64 nonce.toBytes
  m.write 96 (s.data.sliceD 0 64 0)

def scratch (s : Sevm) (nonce : B256) : Mem :=
  let r := (frame s nonce).read 10 150
  (r.2.write 0 r.1.keccak.toBytes).write 32 (s.data.sliceD 64 96 0)

private theorem before {m : Mem} (wf : Mem.Wf m) (bs : Bytes) {i j n : Nat} (h : i+n ≤ j) :
    ((m.write j bs).read i n).1 = (m.read i n).1 := by
  rw [((Mem.reads_data m).write wf _ _).read, slice_write_before _ _ h, (Mem.reads_data m).read]

private theorem beyond {m : Mem} (wf : Mem.Wf m) (bs : Bytes) {i j n : Nat} (h : j+bs.length ≤ i) :
    ((m.write j bs).read i n).1 = (m.read i n).1 := by
  rw [((Mem.reads_data m).write wf _ _).read, Bytes.sliceD_writeAt_after _ _ _ _ _ h,
      (Mem.reads_data m).read]

private theorem own {m : Mem} (wf : Mem.Wf m) (bs : Bytes) (j : Nat) {n : Nat} (h : bs.length = n) :
    ((m.write j bs).read j n).1 = bs := by
  subst n
  rw [((Mem.reads_data m).write wf _ _).read, slice_write_self]

private theorem splitRead (m : Mem) (i n k : Nat) :
    (m.read i (n+k)).1 = (m.read i n).1 ++ (m.read (i+n) k).1 := by
  rw [(Mem.reads_data m).read, slice_split, (Mem.reads_data m).read, (Mem.reads_data m).read]

private theorem header (a : Adr) :
    (((Mem.empty.write 0 a.toB256.toBytes).write 10 [0x19]).read 10 22).1 =
      [0x19, 0] ++ a.toBytes := by
  rw [splitRead _ 10 1 21, own (Mem.wf_empty.write _ _) [0x19] 10 (n := 1) rfl,
      beyond (Mem.wf_empty.write _ _) _ (by decide),
      (Mem.reads_empty.write Mem.wf_empty _ _).read,
      Bytes.sliceD_writeAt_inside _ _ _ _ _ (by decide) (by rw [toBytes_length])]
  have hi : (a.1.toUInt64 >>> 32).toUInt32 = 0 := by
    rw [← UInt32.toNat_inj, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
    change (a.1.toNat >>> 32) % 4294967296 = 0
    rw [Nat.shiftRight_eq_zero _ _ (UInt32.toNat_lt a.1)]
  simp only [Adr.toBytes, Adr.toB256, B256.toBytes, B128.toBytes, UInt64.toBytes,
    hi, UInt32.toUInt32_toUInt64]
  rfl

theorem hash_input (s : Sevm) (n : B256) : ((frame s n).read 10 150).1 = message s n := by
  have w := (Mem.wf_empty.write 0 s.currentTarget.toB256.toBytes).write 10 [0x19]
  have c := w.write 32 s.benvStat.chainId.toB256.toBytes
  have v := c.write 64 n.toBytes
  unfold frame message
  dsimp only
  rw [splitRead _ 10 86 64, before v _ (by decide), own v _ _ (List.length_sliceD ..),
      splitRead _ 10 54 32, before c _ (by decide), Mem.read_write_word_of_wf c,
      splitRead _ 10 22 32, before w _ (by decide), Mem.read_write_word_of_wf w, header]
  unfold Sevm.dataWord
  rw [Bytes.toBytes_toB256_of_length (List.length_sliceD ..),
    Bytes.toBytes_toB256_of_length (List.length_sliceD ..), List.append_assoc,
    slice_split s.data 0 32 32]
  rfl

set_option maxHeartbeats 85000
theorem frame_wf (s : Sevm) (n : B256) : Mem.Wf (frame s n) :=
  ((((Mem.wf_empty.write 0 s.currentTarget.toB256.toBytes).write 10 [0x19]).write 32
    s.benvStat.chainId.toB256.toBytes).write 64 n.toBytes).write 96 (s.data.sliceD 0 64 0)

theorem scratch_wf (s : Sevm) (n : B256) : Mem.Wf (scratch s n) :=
  (((frame_wf s n).extend 10 150).write 0 ((frame s n).read 10 150).1.keccak.toBytes).write 32 (s.data.sliceD 64 96 0)

private theorem input_window (m : Mem) (wf : Mem.Wf m) (digest : B256) (sig : Bytes)
    (len : sig.length = 96) :
    (((m.write 0 digest.toBytes).write 32 sig).read 0 128).1 = digest.toBytes ++ sig := by
  rw [splitRead _ 0 32 96, before (wf.write _ _) _ (by decide),
      Mem.read_write_word_of_wf wf, own (wf.write _ _) _ _ len]

theorem recovery_input (s : Sevm) (n : B256) :
    ((scratch s n).read 0 128).1 = request s n := by
  have wf : Mem.Wf ((frame s n).read 10 150).2 := (frame_wf s n).extend 10 150
  exact (input_window _ wf ((frame s n).read 10 150).1.keccak (s.data.sliceD 64 96 0) (List.length_sliceD ..)).trans
    (congrArg (fun bytes : Bytes => bytes.keccak.toBytes ++ s.data.sliceD 64 96 0) (hash_input s n))

private theorem outside (m : Mem) (wf : Mem.Wf m) (digest : B256) (sig : Bytes)
    (len : sig.length = 96) :
    (((m.write 0 digest.toBytes).write 32 sig).read 160 32).1 = (m.read 160 32).1 := by
  rw [beyond (wf.write _ _) _ (by rw [len]; decide), beyond wf _ (by rw [toBytes_length]; decide)]

private theorem unused_frame (s : Sevm) (n : B256) :
    ((frame s n).read 160 32).1 = (Mem.empty.read 160 32).1 := by
  have w := (Mem.wf_empty.write 0 s.currentTarget.toB256.toBytes).write 10 [0x19]
  have c := w.write 32 s.benvStat.chainId.toB256.toBytes
  unfold frame
  dsimp only
  rw [beyond (c.write _ _) _ (by rw [List.length_sliceD]),
      beyond c _ (by rw [toBytes_length]; decide), beyond w _ (by rw [toBytes_length]; decide),
      beyond (Mem.wf_empty.write _ _) _ (by decide), beyond Mem.wf_empty _ (by rw [toBytes_length]; decide)]

private theorem after_read (m : Mem) :
    ((m.read 10 150).2.read 160 32).1 = (m.read 160 32).1 := rfl

private theorem empty_word : Bytes.toB256 (Mem.empty.read 160 32).1 = 0 := by decide

theorem unused (s : Sevm) (n : B256) :
    Bytes.toB256 ((scratch s n).read 160 32).1 = 0 := by
  have wf : Mem.Wf ((frame s n).read 10 150).2 := (frame_wf s n).extend 10 150
  have h := (outside _ wf ((frame s n).read 10 150).1.keccak (s.data.sliceD 64 96 0) (List.length_sliceD ..))
  exact (congrArg Bytes.toB256 (h.trans ((after_read _).trans (unused_frame s n)))).trans empty_word
end Payment

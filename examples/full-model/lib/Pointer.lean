import Blanc.Lift.ExactWalkSolc

/-!
# The free memory pointer of a Solidity runtime

Code that solc compiles keeps the address of its free memory in the word at 0x40. It writes
that word once, at the start, and then reads it before it writes a result or the data of a log
entry. Where a proof has to say what a RETURN gives back, it has to know that the word at 0x40
still holds what the start wrote.

`Held p n M` says that the memory `M` has `n` bytes and that its word at 0x40 is `p`. Writes
of a word below 0x40 and from 0x60 on keep it. Blanc has this as `FpMem` for `p = 0x60`,
which the solc 0.4 of WETH9 writes, with the one growing write at 96. The solc 0.5 of DAI
writes `p = 0x80`. The lemmas here follow Blanc's, for any `p` and for a growing write at any
multiple of 32.

No definition and no statement here mentions a contract.
-/

open Jaune Blanc Blanc.Lift

namespace Pointer

/-- The memory `M` has `n` bytes, a multiple of 32 and at least 96, and its word at 0x40
is `p`. -/
structure Held (p : B256) (n : Nat) (M : Mem) : Prop where
  size : M.size = n
  whole : n % 32 = 0
  covers : 96 ≤ n
  wf : Mem.Wf M
  image : ∃ bs, Mem.Reads M bs ∧ bs.sliceD 64 32 0 = p.toBytes

/-- The memory after `mstore(0x40, p)` on empty memory, the first three instructions of a
solc runtime. -/
theorem init (p : B256) : Held p 96 (Mem.empty.write 64 p.toBytes) := by
  refine ⟨?_, by decide, le_refl _, Mem.wf_empty.write _ _,
    ⟨_, Mem.reads_empty.write Mem.wf_empty 64 _, sliceD_word_same _ _ _⟩⟩
  rw [Mem.size_write_word_at]
  rfl

variable {p : B256} {n : Nat} {M : Mem}

/-- A word written inside the memory, below 0x40 or from 0x60 on, keeps the pointer and the
size. -/
theorem Held.write (held : Held p n M) (i : Nat) (v : B256) (inside : i + 32 ≤ n)
    (apart : i + 32 ≤ 64 ∨ 96 ≤ i) : Held p n (M.write i v.toBytes) := by
  obtain ⟨bs, reads, word⟩ := held.image
  refine ⟨?_, held.whole, held.covers, held.wf.write _ _,
    ⟨Bytes.writeAt bs i v.toBytes, reads.write held.wf i _, ?_⟩⟩
  · rw [Mem.size_write_word_at, held.size]
    simp only [inside, ↓reduceIte]
  · rw [Bytes.readWord_writeAt_of_disjoint _ _ _ _ (by omega)]
    exact word

/-- A word written at or past the end of the memory, at a multiple of 32: the memory grows to
hold it and the pointer stays. This is the write of a result at the free memory. -/
theorem Held.extend (held : Held p n M) (i : Nat) (v : B256) (past : n ≤ i)
    (aligned : i % 32 = 0) : Held p (i + 32) (M.write i v.toBytes) := by
  obtain ⟨bs, reads, word⟩ := held.image
  have covers := held.covers
  refine ⟨?_, by omega, by omega, held.wf.write _ _,
    ⟨Bytes.writeAt bs i v.toBytes, reads.write held.wf i _, ?_⟩⟩
  · have outside : ¬ i + 32 ≤ n := by omega
    have round : (i + 32) % 32 = 0 := by omega
    rw [Mem.size_write_word_at, held.size]
    simp only [outside, ↓reduceIte, ceil32, round]
  · rw [Bytes.readWord_writeAt_of_disjoint _ _ _ _ (by omega)]
    exact word

/-- MLOAD of 0x40 reads the pointer. -/
theorem Held.pointer (held : Held p n M) : (M.read 64 32).1 = p.toBytes := by
  obtain ⟨bs, reads, word⟩ := held.image
  rw [reads.read]
  exact word

/-- A read inside the memory leaves the memory as it is. -/
theorem Held.read_self (held : Held p n M) {i sz : Nat} (inside : i + sz ≤ n) :
    (M.read i sz).2 = M :=
  Mem.read_snd_eq_self (by rw [held.size]; exact memExtSize_of_le held.whole inside)

#print axioms init
#print axioms Held.write
#print axioms Held.extend
#print axioms Held.pointer
#print axioms Held.read_self

end Pointer

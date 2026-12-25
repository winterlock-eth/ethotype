import Blanc.CommonProofs.Walk
import Jaune.MulDiv

/-!
# The selector word of a dispatcher

A dispatcher compiled by solc starts by putting the selector on the stack: the first four
bytes of the calldata as a number. Two instruction sequences do this.

* Newer solc, for an EVM that has SHR:
  `PUSH1 0 CALLDATALOAD PUSH1 0xe0 SHR`. See `word_shr`.
* Older solc, and newer solc for an EVM without SHR:
  `PUSH1 0 CALLDATALOAD PUSH29 0100…00 SWAP1 DIV PUSH4 ffffffff AND`. See `word_div`.

Both lemmas ask that the calldata has at least four bytes and name those bytes. Nothing here
mentions a contract. Other sequences, for example Vyper's, need their own lemma.
-/

open Jaune Blanc

namespace Selector

/-- The word that old solc divides by: PUSH29 01 00 … 00, the number 2^224. -/
abbrev unit224 : Bytes :=
  [0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- The mask that old solc applies: PUSH4 ff ff ff ff. -/
abbrev mask32 : Bytes := [0xff, 0xff, 0xff, 0xff]

theorem shift224_limbs (x : B256) :
    x >>> 224 = (show B256 from ⟨⟨0, 0⟩, ⟨0, x.1.1 >>> 32⟩⟩) := by
  rcases x with ⟨⟨x3, x2⟩, ⟨x1, x0⟩⟩
  change B256.shiftRight (⟨⟨_, _⟩, ⟨_, _⟩⟩ : B256) 224 = _
  simp only [B256.shiftRight]
  change (⟨0, B128.shiftRight ⟨_, _⟩ 96⟩ : B256) = _
  simp only [B128.shiftRight]
  dsimp only [B128]
  norm_num only
  simp only [ite_true, ite_false]
  rfl

theorem toNat_limbs (x : B256) :
    x.toNat = x.1.1.toNat * 2 ^ 192 + x.1.2.toNat * 2 ^ 128 + x.2.1.toNat * 2 ^ 64 +
      x.2.2.toNat := by
  rcases x with ⟨⟨x3, x2⟩, ⟨x1, x0⟩⟩
  have h2 := UInt64.toNat_lt x2
  have h0 := UInt64.toNat_lt x0
  have low : x1.toNat <<< 64 ||| x0.toNat < 2 ^ 128 := B128.toNat_lt (x := (x1, x0))
  simp only [B256.toNat, B128.toNat]
  rw [← Nat.shiftLeft_add_eq_or_of_lt low, ← Nat.shiftLeft_add_eq_or_of_lt h0,
    ← Nat.shiftLeft_add_eq_or_of_lt h2]
  simp only [Nat.shiftLeft_eq]
  omega

/-- Division by 2^224 is a shift by 224 bits. -/
theorem div_unit224 (x : B256) : x / Bytes.toB256 unit224 = x >>> 224 := by
  have nonzero : Bytes.toB256 unit224 ≠ 0 := by decide
  have unit : (Bytes.toB256 unit224).toNat = 2 ^ 224 := by decide
  apply B256.toNat_inj
  rw [B256.toNat_div nonzero, unit, shift224_limbs, toNat_limbs x]
  rcases x with ⟨⟨x3, x2⟩, ⟨x1, x0⟩⟩
  have h3 := UInt64.toNat_lt x3
  have h2 := UInt64.toNat_lt x2
  have h1 := UInt64.toNat_lt x1
  have h0 := UInt64.toNat_lt x0
  have shifted : (x3 >>> 32).toNat = x3.toNat / 2 ^ 32 := by
    rw [UInt64.toNat_shiftRight]
    exact Nat.shiftRight_eq_div_pow _ _
  rw [toNat_limbs]
  show _ = (0 : UInt64).toNat * 2 ^ 192 + (0 : UInt64).toNat * 2 ^ 128 +
    (0 : UInt64).toNat * 2 ^ 64 + (x3 >>> 32).toNat
  rw [shifted]
  simp only [UInt64.toNat_zero]
  omega

/-- The mask of four bytes keeps a word that was shifted down by 224 bits. -/
theorem mask32_shift224 (x : B256) :
    Bytes.toB256 mask32 &&& (x >>> 224) = x >>> 224 := by
  have mask : Bytes.toB256 mask32 = (show B256 from ⟨⟨0, 0⟩, ⟨0, 0xffffffff⟩⟩) := by decide
  rw [shift224_limbs, mask]
  rcases x with ⟨⟨x3, x2⟩, ⟨x1, x0⟩⟩
  have kept : (0xffffffff : UInt64) &&& (x3 >>> 32) = x3 >>> 32 := by
    apply UInt64.toNat.inj
    have small : (x3 >>> 32).toNat < 2 ^ 32 := by
      rw [UInt64.toNat_shiftRight]
      have h3 := UInt64.toNat_lt x3
      have : x3.toNat >>> 32 = x3.toNat / 2 ^ 32 := Nat.shiftRight_eq_div_pow _ _
      show x3.toNat >>> 32 < 2 ^ 32
      omega
    rw [UInt64.toNat_and, Nat.and_comm]
    show (x3 >>> 32).toNat &&& (2 ^ 32 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt small]
  show (show B256 from ⟨⟨(0 : UInt64) &&& 0, (0 : UInt64) &&& 0⟩,
    ⟨(0 : UInt64) &&& 0, (0xffffffff : UInt64) &&& (x3 >>> 32)⟩⟩) = _
  rw [kept]
  rfl

/-- The selector word that new solc computes with `PUSH1 0 CALLDATALOAD PUSH1 0xe0 SHR`:
the first four bytes of the calldata. -/
theorem word_shr {s : Sevm} {a b c d : UInt8} (take : s.data.take 4 = [a, b, c, d]) :
    Sevm.dataWord s 0 >>> 224 = Bytes.toB256 [a, b, c, d] := by
  have split : s.data = [a, b, c, d] ++ s.data.drop 4 := by
    rw [← take]
    exact (List.take_append_drop 4 s.data).symm
  have padded : s.data.takeD 4 0 = [a, b, c, d] := by
    rw [split]
    rfl
  have := Sevm.selector_eq_toB256_takeD_four s
  rw [padded] at this
  exact this

/-- The selector word that old solc computes with
`PUSH1 0 CALLDATALOAD PUSH29 0100…00 SWAP1 DIV PUSH4 ffffffff AND`:
the first four bytes of the calldata. -/
theorem word_div {s : Sevm} {a b c d : UInt8} (take : s.data.take 4 = [a, b, c, d]) :
    Bytes.toB256 mask32 &&& (Sevm.dataWord s 0 / Bytes.toB256 unit224) =
      Bytes.toB256 [a, b, c, d] := by
  rw [div_unit224, mask32_shift224, word_shr take]

#print axioms word_shr
#print axioms word_div

end Selector

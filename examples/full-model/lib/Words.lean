import Blanc.Lift.InvWalkStep

/-!
# Word facts that a walk of a token needs

Small facts about the words on the stack and about the scratch memory, as the walk of a
Solidity token meets them: a comparison of a word with itself, an ISZERO that answered a word
that is not zero, the hash of a mapping key whose slot was written first, and a tactic that
brings a stack back into the form of a list after SWAPs.

Nothing here mentions a contract. The proof for WETH9 has the same facts under other names in
`weth9/ExactTransferFacts.lean`. They stay there: the published proofs of WETH9 name them.
-/

open Jaune Blanc Blanc.Lift

/-- Put a stack back into the form of a list after SWAPs. -/
macro "relist" " at " h:ident : tactic =>
  `(tactic| simp only [List.set_cons_zero, List.set_cons_succ, Fin.isValue, Fin.coe_ofNat_eq_mod,
    Nat.reduceMod] at $h:ident)

namespace Words

/-- `x == x` is one. -/
theorem eqCheck_same (x : B256) : B256.eqCheck x x = 1 := by
  simp only [B256.eqCheck, ↓reduceIte]

/-- ISZERO answered a word that is not zero: its operand was zero. -/
theorem zero_of_iszero {x : B256} (flag : B256.eqCheck x 0 ≠ 0) : x = 0 := by
  by_contra other
  simp only [B256.eqCheck, other, ↓reduceIte, ne_eq, not_true_eq_false] at flag

/-- A mapping key from its scratch writes in the order of a getter: the slot at 0x20 first,
then the key at 0. -/
theorem keccak_slot_first (μ : Mem) (key base : B256) :
    (((μ.write (Bytes.toB256 [0x20]).toNat base.toBytes).write (Bytes.toB256 [0x00]).toNat
      key.toBytes).read (Bytes.toB256 [0x00]).toNat (Bytes.toB256 [0x40]).toNat).1.keccak =
      mapSlot key base :=
  congrArg Bytes.keccak (Mem.read_two_word_writes_at_raw_right_first μ 0 key base)

#print axioms eqCheck_same
#print axioms zero_of_iszero
#print axioms keccak_slot_first

end Words

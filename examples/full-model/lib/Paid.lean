import rules.ExactTransfer
import lib.Stored
import Blanc.Lift.InvWalkStep

/-!
# From two writes to exact-transfer

The step from a walk to the rule. A walk of a `transfer` ends with two facts in the terms of
`lib/Stored.lean`: one write that lowers the word of the caller by the amount, and one write
that raises the word of the recipient by the amount. `paid_of_stored` turns the two into what
the rule says about the frame, for the case that the two words differ and for the case that
they are one word.

The file also joins the names of the rule with the names of Blanc: the calldata word that
CALLDATALOAD reads and the hash of a mapping key.
-/

open Jaune Blanc Blanc.Lift

namespace ExactTransfer

open Storage

/-- A frame has paid if it lowers the word of the caller by the amount, which that word
covers, then raises the word of the recipient by the amount, and changes nothing else. -/
theorem paid_of_stored {base : B256} {msg : Msg} {mid post : Devm}
    (enough : argument msg.data 36 ≤
      (initDevm msg).getStorVal msg.currentTarget (sender base msg))
    (debit : Stored msg.currentTarget (sender base msg)
      ((initDevm msg).getStorVal msg.currentTarget (sender base msg) - argument msg.data 36)
      (initDevm msg) mid)
    (credit : Stored msg.currentTarget (receiver base msg)
      (mid.getStorVal msg.currentTarget (receiver base msg) + argument msg.data 36) mid post) :
    Paid base msg post ∧ Untouched base msg post := by
  have covers := B256.toNat_le_toNat enough
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro apart
    constructor
    · show (post.getStorVal msg.currentTarget (sender base msg)).toNat +
        (argument msg.data 36).toNat = _
      rw [credit.there apart, debit.here, B256.toNat_sub_eq_of_le _ _ enough]
      exact Nat.sub_add_cancel covers
    · intro room
      show (post.getStorVal msg.currentTarget (receiver base msg)).toNat = _
      rw [credit.here, debit.there (Ne.symm apart), B256.toNat_add]
      exact Nat.mod_eq_of_lt room
  · intro same
    refine ⟨covers, ?_⟩
    show (post.getStorVal msg.currentTarget (sender base msg)).toNat = _
    rw [same] at debit ⊢
    rw [credit.here, debit.here, B256.sub_add_cancel]
    rfl
  · intro key notSender notReceiver
    rw [credit.there notReceiver, debit.there notSender]
  · intro owner key other
    rw [credit.elsewhere other, debit.elsewhere other]
  · intro a
    obtain ⟨n1, b1, c1⟩ := debit.fields a
    obtain ⟨n2, b2, c2⟩ := credit.fields a
    exact ⟨n2.trans n1, b2.trans b1, c2.trans c1⟩
  · exact credit.transient.trans debit.transient
  · exact credit.deletions.trans debit.deletions

/-- The rule's forks are Blanc's. -/
theorem covered_blanc {fork : Fork} (covered : Covered fork) : CoveredFork fork := by
  unfold CoveredFork coveredForks
  rcases covered with rfl | rfl | rfl | rfl <;> decide

/-- CALLDATALOAD of byte 4 reads the first argument. -/
theorem word4 (msg : Msg) :
    Sevm.dataWord (initSevm msg) (Bytes.toB256 [0x04]) = argument msg.data 4 := rfl

/-- CALLDATALOAD of byte 36 reads the second argument. -/
theorem word36 (msg : Msg) :
    Sevm.dataWord (initSevm msg) (Bytes.toB256 [0x24]) = argument msg.data 36 := rfl

/-- The hash of the caller's key is the rule's key of the sender. -/
theorem slot_sender (base : B256) (msg : Msg) :
    mapSlot (initSevm msg).caller.toB256 base = sender base msg := rfl

/-- The hash of the masked first argument is the rule's key of that account. -/
theorem slot_account (base : B256) (msg : Msg) :
    mapSlot (argument msg.data 4).toAdr.toB256 base = slot base (account msg.data) := rfl

end ExactTransfer

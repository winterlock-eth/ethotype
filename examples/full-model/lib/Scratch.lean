import Blanc.Lift.InvWalkStep

/-!
# The scratch memory of a mapping key, as solc 0.4 writes it

Solidity hashes the key of `m[holder]` from 64 bytes of memory: the holder at 0, the slot of
`m` at 0x20. Blanc's `keccak_scratch` reads that hash as `mapSlot holder slot` when the two
offsets and the length are pushed as constants. solc 0.4 does not push them. It computes the
second offset as `0x20 + 0` and the length as `0x20 + (0x20 + 0)`, and it masks the holder to
160 bits twice. The three lemmas here bring such a state into the form that `keccak_scratch`
takes. They are about words and say nothing about a particular contract.
-/

open Jaune Blanc Blanc.Lift

namespace Scratch

/-- The second scratch offset as solc 0.4 computes it: `0x20 + 0`. -/
theorem added_32 : Bytes.toB256 [0x20] + Bytes.toB256 [0x00] = Bytes.toB256 [0x20] := by decide

/-- The scratch length as solc 0.4 computes it: `0x20 + (0x20 + 0)`. -/
theorem added_64 :
    Bytes.toB256 [0x20] + (Bytes.toB256 [0x20] + Bytes.toB256 [0x00]) = Bytes.toB256 [0x40] := by
  decide

/-- A word masked to 160 bits twice is the word of its address. -/
theorem masked_twice (x : B256) :
    (Bytes.toB256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] &&&
    (Bytes.toB256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] &&& x)) = x.toAdr.toB256 := by
  rw [ff20_and_word x, ff20_and_word, toAdr_toB256]

end Scratch

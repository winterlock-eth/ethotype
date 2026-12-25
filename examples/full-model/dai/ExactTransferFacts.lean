import rules.ExactTransferCandidates
import dai.QuietTransfer
import lib.CutRoute
import lib.Success
import lib.Paid
import lib.Words
import lib.Pointer

/-!
# DAI and exact-transfer: the dispatcher, and what `balanceOf` answers

`Dai.exact_transfer : ExactTransfer Dai.code` is in `dai/ExactTransfer.lean`. The rule has two
parts. This file holds what both walks share and the first part.

**The dispatcher: `Dai.dispatched`.** A successful execution whose calldata begins with a
selector that the comparisons send to an entry goes on in the tree of that entry, with the
selector word alone on the stack and a memory that holds only the free memory pointer, 0x80.
The walk passes the 19 instructions before the comparisons. A message with ether and calldata
shorter than four bytes end with REVERT there, so neither is a successful execution. The
bound on the calldata length is not used: whatever the size word is, below four it reverts.

**No ether: `Dai.unpaid`.** The first half of that is the candidate `Unpaid` of
`rules/ExactTransferCandidates.lean` for DAI: a successful `transfer` carries no ether.

**`Reads`, proved: `Dai.reads`.** `balanceOf` answers with the word of the holder in the
mapping at slot 2. After the dispatcher the walk passes three trees:

    entry 54   `balanceOf`: rejects calldata without room for the argument, reads the
               argument, calls entry 29, then writes the word at the free memory pointer and
               returns 32 bytes
    entry 29   the getter of the mapping: hashes the holder's key, loads its word

`Moves` is `Dai.moves` in `dai/ExactTransfer.lean`.
-/

open Jaune Blanc Blanc.Lift

namespace Dai

open PccDai
open ExactTransfer (covered_blanc word4 slot_account)

/-- The slot of `balanceOf` in DAI. -/
abbrev balances : B256 := Bytes.toB256 [0x02]

/-- The free memory pointer that the first three instructions of DAI write. -/
abbrev free : B256 := Bytes.toB256 [0x80]

/-! ## What the kernel computes from the certificate -/

/-- Entries 10, 34, 4, 5, 36 and 37 hold no STOP, RETURN or SELFDESTRUCT and refer only to each
other: a run that enters them comes back or fails. -/
theorem transfer_halts : NoHaltSet cert.prog [10, 34, 4, 5, 36, 37] = true := by decide +kernel

/-- The comparisons of the dispatcher send `70a08231`, `balanceOf`, to entry 54. -/
theorem balanceOf_route :
    Selector.route (Bytes.toB256 [0x70, 0xa0, 0x82, 0x31]) (Selector.afterNexts 4 t_001a_c0) =
      some (Bytes.toB256 [0x70, 0xa0, 0x82, 0x31], 54) := by decide +kernel

/-- Entry 29, the getter of `balanceOf`, holds no STOP, RETURN or SELFDESTRUCT and refers to no
entry. -/
theorem getter_halts : NoHaltSet cert.prog [29] = true := by decide +kernel

/-! ## The dispatcher -/

/-- **The dispatcher of DAI.** A run of the first tree that ends the frame with success, on
calldata that begins with the four bytes `a b c d`, goes on in the tree of the entry that the
comparisons send them to. The message carries no ether. The stack holds the selector word and
the memory holds the free memory pointer and nothing else. -/
theorem dispatched {msg : Msg} {post : Devm} {a b c d : UInt8}
    (take : msg.data.take 4 = [a, b, c, d]) {j : Nat} {g : SFunc}
    (sent : Selector.route (Bytes.toB256 [a, b, c, d]) (Selector.afterNexts 4 t_001a_c0) =
      some (Bytes.toB256 [a, b, c, d], j))
    (entry : cert.prog[j]? = some g)
    (run : SFunc.RunCut cert.prog (initSevm msg) [] (St (initDevm msg) [] .empty msg.gas)
      t_0000_c0 (.done (.halted post))) :
    msg.value = 0 ∧ ∃ G, SFunc.RunCut cert.prog (initSevm msg) []
      (St (initDevm msg) [Bytes.toB256 [a, b, c, d]]
        (Mem.empty.write (Bytes.toB256 [0x40]).toNat free.toBytes) G) g
      (.done (.halted post)) := by
  -- PUSH1 80, PUSH1 40, MSTORE, CALLVALUE, DUP1, ISZERO, PUSH2 0010, JUMPI
  winv 7 at run
  rcases ric_branch run with ⟨-, _, run⟩ | ⟨unpaid, _, run⟩
  · exact (SFunc.RunCutP.false_of_noOk run (by decide)).elim
  refine ⟨Words.zero_of_iszero unpaid, ?_⟩
  -- JUMPDEST, POP, PUSH1 04, CALLDATASIZE, LT, PUSH2 0142, JUMPI: the arm that jumps reverts
  winv 6 at run
  rcases ric_branch run with ⟨-, _, run⟩ | ⟨-, _, run⟩
  swap
  · exact (SFunc.RunCutP.false_of_noOk run (by decide)).elim
  -- PUSH1 00, CALLDATALOAD, PUSH1 e0, SHR
  winv 4 at run
  rw [show (Bytes.toB256 [0xe0]).toNat = 224 from by decide,
    show Sevm.dataWord (initSevm msg) (Bytes.toB256 [0x00]) = Sevm.dataWord (initSevm msg) 0
      from rfl, Selector.word_shr (s := initSevm msg) take] at run
  obtain ⟨g', G', entry', run⟩ := Selector.run_of_route sent run
  rw [show cert.prog[(Bytes.toB256 [a, b, c, d], j).2]? = cert.prog[j]? from rfl, entry] at entry'
  cases entry'
  exact ⟨_, run⟩

/-- DAI satisfies the candidate `Unpaid`: its dispatcher rejects ether before it reads the
selector. -/
theorem unpaid : ExactTransfer.Unpaid Dai.code :=
  fun _ _ sent => sent.run.elim fun run => by
    obtain ⟨f, entry, h⟩ := Success.run_of_exec cert_fits sent.image (covered_blanc sent.fork) run
    obtain rfl : t_0000_c0 = f := Option.some.inj entry
    exact (dispatched sent.selected transfer_route
      (show cert.prog[38]? = some t_06b4_c38 from rfl) h).1

/-! ## The walk of `balanceOf` -/

/-- **`balanceOf` of DAI answers with the word of the holder in the mapping at slot 2.**
This is `Reads` for DAI, the companion fact of the rule. -/
theorem reads : ExactTransfer.Reads Dai.code balances := by
  intro msg post run image fork _ selected
  have covered := covered_blanc fork
  have shanghai : ShanghaiOnwards (initSevm msg).benvStat.fork := covered.shanghaiOnwards
  obtain ⟨f, entry, h⟩ := Success.run_of_exec cert_fits image covered run
  obtain rfl : t_0000_c0 = f := Option.some.inj entry
  obtain ⟨-, _, h⟩ := dispatched selected balanceOf_route
    (show cert.prog[54]? = some t_0449_c54 from rfl) h
  have fp : Pointer.Held free 96 (Mem.empty.write (Bytes.toB256 [0x40]).toNat free.toBytes) :=
    Pointer.init free
  generalize Mem.empty.write (Bytes.toB256 [0x40]).toNat free.toBytes = M0 at fp h
  -- entry 54: JUMPDEST, PUSH2 048b, PUSH1 04, DUP1, CALLDATASIZE, SUB, PUSH1 20, DUP2, LT,
  -- ISZERO, PUSH2 045f, JUMPI: the arm that does not jump reverts
  winv 11 at h
  rcases ric_branch h with ⟨-, _, h⟩ | ⟨-, _, h⟩
  · exact (SFunc.RunCutP.false_of_noOk h (by decide)).elim
  -- JUMPDEST and 19 instructions that read the argument
  winv 20 at h
  relist at h
  rw [ff20_and_word, word4] at h
  -- the call of entry 29
  obtain ⟨_, ⟨D, callee, h⟩ | ⟨D, callee, -⟩⟩ :=
    ric_call (show cert.prog[29]? = some t_128f_c29 from rfl) h
  swap
  · exact (Success.no_success_entry getter_halts (by decide)
      (show cert.prog[29]? = some t_128f_c29 from rfl) callee.cut).elim
  have inner := callee.cut
  clear callee
  -- entry 29: JUMPDEST, PUSH1 02, PUSH1 20, MSTORE, DUP1, PUSH1 00, MSTORE, PUSH1 40, PUSH1 00,
  -- KECCAK256
  have fp1 : Pointer.Held free 96
      ((M0.write (Bytes.toB256 [0x20]).toNat (Bytes.toB256 [0x02]).toBytes).write
        (Bytes.toB256 [0x00]).toNat (ExactTransfer.argument msg.data 4).toAdr.toB256.toBytes) :=
    (fp.write 32 _ (by decide) (by decide)).write 0 _ (by decide) (by decide)
  winv 10 at inner
  rw [Words.keccak_slot_first, slot_account,
    show ((((M0.write (Bytes.toB256 [0x20]).toNat (Bytes.toB256 [0x02]).toBytes).write
      (Bytes.toB256 [0x00]).toNat (ExactTransfer.argument msg.data 4).toAdr.toB256.toBytes).read
      (Bytes.toB256 [0x00]).toNat (Bytes.toB256 [0x40]).toNat).2) = _
      from fp1.read_self (show 0 + 64 ≤ 96 by decide)] at inner
  generalize (M0.write (Bytes.toB256 [0x20]).toNat (Bytes.toB256 [0x02]).toBytes).write
      (Bytes.toB256 [0x00]).toNat (ExactTransfer.argument msg.data 4).toAdr.toB256.toBytes = M1
      at fp1 inner
  -- PUSH1 00, SWAP2, POP, SWAP1, POP, SLOAD
  winv 5 at inner
  relist at inner
  obtain ⟨d, step, inner⟩ := ric_next inner
  obtain ⟨_, rfl⟩ := ri_sload shanghai step
  clear step
  -- DUP2 and the jump back
  winv 1 at inner
  obtain ⟨_, returned⟩ := ric_ret inner
  obtain rfl := Outcome.returned.inj (Seg.done.inj returned)
  clear returned inner
  -- JUMPDEST, PUSH1 40, MLOAD: the free memory pointer is 0x80
  winv 3 at h
  rw [show (M1.read (Bytes.toB256 [0x40]).toNat 32).1 = _ from fp1.pointer,
    show (M1.read (Bytes.toB256 [0x40]).toNat 32).2 = _
      from fp1.read_self (show 64 + 32 ≤ 96 by decide),
    B256.toB256_toBytes] at h
  -- DUP1, DUP3, DUP2, MSTORE: the word goes to 0x80, past the end of the memory
  winv 4 at h
  show post.output = ((initDevm msg).getStorVal (initSevm msg).currentTarget
    (ExactTransfer.slot balances (ExactTransfer.account msg.data))).toBytes
  generalize (initDevm msg).getStorVal (initSevm msg).currentTarget
    (ExactTransfer.slot balances (ExactTransfer.account msg.data)) = v at h ⊢
  have fp2 : Pointer.Held free 160 (M1.write 128 v.toBytes) :=
    fp1.extend 128 v (by decide) (by decide)
  rw [show M1.write (B256.toNat free) v.toBytes = M1.write 128 v.toBytes from rfl] at h
  -- PUSH1 20, ADD, SWAP2, POP, POP, PUSH1 40, MLOAD: the pointer again
  winv 7 at h
  relist at h
  rw [show ((M1.write 128 v.toBytes).read (Bytes.toB256 [0x40]).toNat 32).1 = _ from fp2.pointer,
    show ((M1.write 128 v.toBytes).read (Bytes.toB256 [0x40]).toNat 32).2 = _
      from fp2.read_self (show 64 + 32 ≤ 160 by decide),
    B256.toB256_toBytes] at h
  -- DUP1, SWAP2, SUB, SWAP1, RETURN: 32 bytes from 0x80
  winv 4 at h
  relist at h
  obtain ⟨output, -⟩ := Storage.halted_return h
  rw [output]
  exact Storage.read_written M1 128 v

#print axioms dispatched
#print axioms unpaid
#print axioms reads

end Dai

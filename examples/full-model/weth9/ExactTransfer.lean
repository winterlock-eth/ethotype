import weth9.ExactTransferFacts
import lib.Scratch

/-!
# WETH9 satisfies exact-transfer

`Weth9.exact_transfer : ExactTransfer Weth9.code`, for the 3,124 bytes in `weth9/Code.lean`.

The rule is `∃ base, Reads code base ∧ Moves code base`. The slot is 3. `Reads` is
`Weth9.reads` in `weth9/ExactTransferFacts.lean`. This file proves `Moves`: what a successful
`transfer` leaves.

A successful `transfer` passes six trees of the certificate. The proof has one lemma for
each tree that is entered by an internal call, from the inside out:

    entry5     the tree that writes. For any source, recipient and amount on the stack: a
               run that returns has stored the source's word minus the amount, then the
               recipient's word plus the amount, has logged once, and has left `true` on the
               stack.
    entry11    the body of `transferFrom` with the caller as the source: the caller's word
               covers the amount, the allowance is not looked at, and the run goes on through
               entry 4 into entry 5.
    entry17    pushes the caller as the source, calls entry 11, and returns what it returned.
    moves      the dispatcher and entry 30 up to the call of entry 17, and after the return
               the 22 nodes that write `true` to memory and RETURN.

The lemmas speak about the world in the two relations of `lib/Stored.lean`: `Stored` for the
two SSTOREs, `Kept` for the SLOADs, the LOG3 and the RETURN. `ExactTransfer.paid_of_stored`
in `lib/Paid.lean` turns the two `Stored` facts into `Paid` and `Untouched`. No lemma reads
the memory: the rule does not speak about the log or about what `transfer` returns, so the
only memory that matters is the 64 bytes under each KECCAK256, and `keccak_scratch` reads
those whatever the memory was.
-/

open Jaune Blanc Blanc.Lift

namespace Weth9

open PccWeth9
open Storage
open Scratch (added_32 added_64 masked_twice)
open ExactTransfer (covered_blanc word4 word36 slot_sender slot_account)

/-! ## Entry 5: the two writes -/

/-- **Entry 5.** The stack holds a word that is dropped, the amount, the recipient, the
source and the place to return to. A run that returns has lowered the source's word in the
mapping at slot 3 by the amount, then raised the recipient's word by the amount, modulo
2^256 both, and has changed nothing else in the world. The recipient's word is read after
the source's is written. `true` is on the stack. -/
theorem entry5 {sevm : Sevm} (shanghai : ShanghaiOnwards sevm.benvStat.fork) {b D : Devm}
    {z wad dst src back : B256} {S : List B256} {M : Mem} {G : Nat}
    (run : SFunc.RunCut cert.prog sevm [] (St b (z :: wad :: dst :: src :: back :: S) M G)
      t_08cf_c5 (.done (.returned D))) :
    ∃ mid core M' G', D = St core (Bytes.toB256 [0x01] :: S) M' G' ∧
      Stored sevm.currentTarget (mapSlot src.toAdr.toB256 balances)
        (b.getStorVal sevm.currentTarget (mapSlot src.toAdr.toB256 balances) - wad) b mid ∧
      Stored sevm.currentTarget (mapSlot dst.toAdr.toB256 balances)
        (mid.getStorVal sevm.currentTarget (mapSlot dst.toAdr.toB256 balances) + wad) mid core := by
  -- JUMPDEST and 18 instructions that write the source and 3 to memory, KECCAK256
  winv 19 at run
  rw [added_64, added_32, masked_twice] at run
  winv 1 at run
  rw [keccak_scratch] at run
  generalize ((((M.write (Bytes.toB256 [0x00]).toNat src.toAdr.toB256.toBytes).write
    (Bytes.toB256 [0x20]).toNat (Bytes.toB256 [0x03]).toBytes).read (Bytes.toB256 [0x00]).toNat
    (Bytes.toB256 [0x40]).toNat).2) = M1 at run
  -- PUSH1 00, DUP3, DUP3, SLOAD
  winv 3 at run
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_sload shanghai step
  clear step
  -- SUB, SWAP3, POP, POP, DUP2, SWAP1, SSTORE
  winv 6 at run
  restack at run
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_sstore shanghai step
  clear step
  have debit := (stored_afterSstore sevm (afterSload sevm b (mapSlot src.toAdr.toB256 balances))
    (mapSlot src.toAdr.toB256 balances)
    (b.getStorVal sevm.currentTarget (mapSlot src.toAdr.toB256 balances) - wad)).before
    (kept_afterSload sevm b _)
  generalize afterSstore sevm (afterSload sevm b (mapSlot src.toAdr.toB256 balances))
    (mapSlot src.toAdr.toB256 balances)
    (b.getStorVal sevm.currentTarget (mapSlot src.toAdr.toB256 balances) - wad) = mid at debit run
  -- POP and 18 instructions that write the recipient and 3 to memory, KECCAK256
  winv 19 at run
  rw [added_64, added_32, masked_twice] at run
  winv 1 at run
  rw [keccak_scratch] at run
  generalize ((((M1.write (Bytes.toB256 [0x00]).toNat dst.toAdr.toB256.toBytes).write
    (Bytes.toB256 [0x20]).toNat (Bytes.toB256 [0x03]).toBytes).read (Bytes.toB256 [0x00]).toNat
    (Bytes.toB256 [0x40]).toNat).2) = M2 at run
  -- PUSH1 00, DUP3, DUP3, SLOAD
  winv 3 at run
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_sload shanghai step
  clear step
  -- ADD, SWAP3, POP, POP, DUP2, SWAP1, SSTORE
  winv 6 at run
  restack at run
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_sstore shanghai step
  clear step
  have credit := (stored_afterSstore sevm (afterSload sevm mid (mapSlot dst.toAdr.toB256 balances))
    (mapSlot dst.toAdr.toB256 balances)
    (mid.getStorVal sevm.currentTarget (mapSlot dst.toAdr.toB256 balances) + wad)).before
    (kept_afterSload sevm mid _)
  generalize afterSstore sevm (afterSload sevm mid (mapSlot dst.toAdr.toB256 balances))
    (mapSlot dst.toAdr.toB256 balances)
    (mid.getStorVal sevm.currentTarget (mapSlot dst.toAdr.toB256 balances) + wad) = last
    at credit run
  -- POP and 25 instructions that put the topics and the amount in place, LOG3
  winv 26 at run
  restack at run
  winv 1 at run
  -- PUSH1 01, SWAP1, POP, SWAP4, SWAP3, POP, POP, POP and the jump back
  winv 8 at run
  restack at run
  obtain ⟨_, returned⟩ := ric_ret run
  obtain rfl := Outcome.returned.inj (Seg.done.inj returned)
  exact ⟨mid, _, _, _, rfl, debit, credit.after (kept_addLog _ _)⟩


/-! ## Entries 11 and 4: the `require`, and the allowance that is not looked at -/

/-- **Entry 11 with the caller as the source.** A run that returns started from a caller's
word that covers the amount, and has done what entry 5 does. The branch on
`src != msg.sender` goes to entry 4 with a zero, and entry 4 goes to entry 5: the two trees
that read and lower the allowance are not entered. -/
theorem entry11 {sevm : Sevm} (shanghai : ShanghaiOnwards sevm.benvStat.fork) {b D : Devm}
    {wad dst back : B256} {S : List B256} {M : Mem} {G : Nat}
    (run : SFunc.RunCut cert.prog sevm [] (St b (wad :: dst :: sevm.caller.toB256 :: back :: S) M G)
      t_068c_c11 (.done (.returned D))) :
    wad ≤ b.getStorVal sevm.currentTarget (mapSlot sevm.caller.toB256 balances) ∧
    ∃ mid core M' G', D = St core (Bytes.toB256 [0x01] :: S) M' G' ∧
      Stored sevm.currentTarget (mapSlot sevm.caller.toB256 balances)
        (b.getStorVal sevm.currentTarget (mapSlot sevm.caller.toB256 balances) - wad) b mid ∧
      Stored sevm.currentTarget (mapSlot dst.toAdr.toB256 balances)
        (mid.getStorVal sevm.currentTarget (mapSlot dst.toAdr.toB256 balances) + wad) mid core := by
  -- JUMPDEST and 19 instructions that write the caller and 3 to memory, KECCAK256
  winv 20 at run
  rw [added_64, added_32, masked_twice, toAdr_toB256] at run
  winv 1 at run
  rw [keccak_scratch] at run
  generalize ((((M.write (Bytes.toB256 [0x00]).toNat sevm.caller.toB256.toBytes).write
    (Bytes.toB256 [0x20]).toNat (Bytes.toB256 [0x03]).toBytes).read (Bytes.toB256 [0x00]).toNat
    (Bytes.toB256 [0x40]).toNat).2) = M1 at run
  -- SLOAD
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_sload shanghai step
  clear step
  -- LT, ISZERO, ISZERO, ISZERO, PUSH2 06dc, JUMPI: the arm that does not jump reverts
  winv 5 at run
  rcases ric_branch run with ⟨-, _, run⟩ | ⟨enough, _, run⟩
  · exact (SFunc.RunCutP.false_of_noOk run (by decide)).elim
  have covers := le_of_ltCheck_zero (lt_zero_of_checks enough)
  clear enough
  refine ⟨covers, ?_⟩
  -- JUMPDEST, CALLER, PUSH20, AND, DUP5, PUSH20, AND, EQ, ISZERO, DUP1, ISZERO, PUSH2 07b4, JUMPI:
  -- the source is the caller, so the allowance is not looked at
  winv 12 at run
  rw [ff20_and_word, eqCheck_self, show B256.eqCheck 1 0 = 0 from by decide,
    show B256.eqCheck 0 0 = 1 from by decide] at run
  rcases ric_branchTo (List.not_mem_nil) (show cert.prog[4]? = some t_07b4_c4 from rfl) run with
    ⟨other, -⟩ | ⟨-, _, run⟩
  · exact absurd other (by decide)
  -- entry 4: JUMPDEST, ISZERO, PUSH2 08cf, JUMPI
  winv 3 at run
  rw [show B256.eqCheck 0 0 = 1 from by decide] at run
  rcases ric_branchTo (List.not_mem_nil) (show cert.prog[5]? = some t_08cf_c5 from rfl) run with
    ⟨other, -⟩ | ⟨-, _, run⟩
  · exact absurd other (by decide)
  -- entry 5
  obtain ⟨mid, core, M', G', rfl, debit, credit⟩ := entry5 shanghai run
  rw [toAdr_toB256] at debit
  rw [(kept_afterSload sevm b _).word] at debit
  exact ⟨mid, core, M', G', rfl, debit.before (kept_afterSload sevm b _), credit⟩

/-! ## Entry 17: `transfer` calls `transferFrom` with the caller as the source -/

/-- **Entry 17.** The stack holds the amount, the recipient and the place to return to. A run
that returns has done what entry 11 does for the caller, and `true` is on the stack. -/
theorem entry17 {sevm : Sevm} (shanghai : ShanghaiOnwards sevm.benvStat.fork) {b D : Devm}
    {wad dst back : B256} {S : List B256} {M : Mem} {G : Nat}
    (run : SFunc.RunCut cert.prog sevm [] (St b (wad :: dst :: back :: S) M G)
      t_0bce_c17 (.done (.returned D))) :
    wad ≤ b.getStorVal sevm.currentTarget (mapSlot sevm.caller.toB256 balances) ∧
    ∃ mid core M' G', D = St core (Bytes.toB256 [0x01] :: S) M' G' ∧
      Stored sevm.currentTarget (mapSlot sevm.caller.toB256 balances)
        (b.getStorVal sevm.currentTarget (mapSlot sevm.caller.toB256 balances) - wad) b mid ∧
      Stored sevm.currentTarget (mapSlot dst.toAdr.toB256 balances)
        (mid.getStorVal sevm.currentTarget (mapSlot dst.toAdr.toB256 balances) + wad) mid core := by
  -- JUMPDEST, PUSH1 00, PUSH2 0bdb, CALLER, DUP5, DUP5, PUSH2 068c and the call of entry 11
  winv 7 at run
  obtain ⟨_, ⟨D', callee, run⟩ | ⟨D', -, halted⟩⟩ :=
    ric_call (show cert.prog[11]? = some t_068c_c11 from rfl) run
  swap
  · cases halted
  obtain ⟨covers, mid, core, M', G', rfl, debit, credit⟩ := entry11 shanghai callee.cut
  refine ⟨covers, mid, core, ?_⟩
  -- JUMPDEST, SWAP1, POP, SWAP3, SWAP2, POP, POP and the jump back
  winv 7 at run
  restack at run
  obtain ⟨_, returned⟩ := ric_ret run
  obtain rfl := Outcome.returned.inj (Seg.done.inj returned)
  exact ⟨_, _, rfl, debit, credit⟩

/-! ## The theorem -/

/-- **`transfer` of WETH9 moves the amount from the caller's word to the recipient's and
leaves everything else.** This is `Moves` for WETH9 with the mapping at slot 3. -/
theorem moves : ExactTransfer.Moves Weth9.code balances := by
  intro msg post run image fork size selected
  have covered := covered_blanc fork
  have shanghai : ShanghaiOnwards (initSevm msg).benvStat.fork := covered.shanghaiOnwards
  have four : 4 ≤ msg.data.length := by
    have length := congrArg List.length selected
    simp only [List.length_take, ExactTransfer.transfer, List.length_cons, List.length_nil]
      at length
    omega
  obtain ⟨f, entry, h⟩ := Success.run_of_exec cert_fits image covered run
  obtain rfl : t_0000_c0 = f := Option.some.inj entry
  -- PUSH1 60, PUSH1 40, MSTORE, PUSH1 04, CALLDATASIZE, LT, PUSH2 00af, JUMPI
  winv 7 at h
  rcases ric_branch h with ⟨-, _, h⟩ | ⟨short, -⟩
  swap
  · exact absurd (Success.size_not_lt size four) short
  -- PUSH1 00, CALLDATALOAD, PUSH29 0100…00, SWAP1, DIV, PUSH4 ffffffff, AND
  winv 7 at h
  rw [show Sevm.dataWord (initSevm msg) (Bytes.toB256 [0x00]) = Sevm.dataWord (initSevm msg) 0
      from rfl, Selector.word_div (s := initSevm msg) selected] at h
  obtain ⟨g, G', entry, h⟩ := Selector.run_of_route transfer_route h
  obtain rfl : t_0370_c30 = g := Option.some.inj entry
  -- entry 30: JUMPDEST, CALLVALUE, ISZERO, PUSH2 037b, JUMPI
  winv 4 at h
  rcases ric_branch h with ⟨-, _, h⟩ | ⟨-, _, h⟩
  · exact (SFunc.RunCutP.false_of_noOk h (by decide)).elim
  -- JUMPDEST and 24 instructions that read the two arguments
  winv 25 at h
  restack at h
  rw [show Bytes.toB256 [0x20] + Bytes.toB256 [0x04] = Bytes.toB256 [0x24] from by decide,
    ff20_and_word, word4, word36] at h
  -- the call of entry 17
  obtain ⟨_, ⟨D, callee, h⟩ | ⟨D, callee, -⟩⟩ :=
    ric_call (show cert.prog[17]? = some t_0bce_c17 from rfl) h
  swap
  · exact (Success.no_success_entry transfer_halts (by decide)
      (show cert.prog[17]? = some t_0bce_c17 from rfl) callee.cut).elim
  obtain ⟨covers, mid, core, M', G', rfl, debit, credit⟩ := entry17 shanghai callee.cut
  rw [slot_sender] at covers debit
  rw [toAdr_toB256, slot_account] at credit
  -- JUMPDEST and 21 instructions that write `true` to memory, RETURN
  winv 22 at h
  restack at h
  obtain ⟨-, kept⟩ := halted_return h
  exact ExactTransfer.paid_of_stored covers debit (credit.after kept)

/-- **WETH9 satisfies exact-transfer.** -/
theorem exact_transfer : ExactTransfer Weth9.code := ⟨balances, reads, moves⟩

#print axioms exact_transfer

end Weth9

-- The statement is the rule of `rules/ExactTransfer.lean` for the bytes of `weth9/Code.lean`.
example : ExactTransfer Weth9.code := Weth9.exact_transfer

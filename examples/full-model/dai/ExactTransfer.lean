import dai.ExactTransferFacts
import lib.Scratch

/-!
# DAI satisfies exact-transfer

`Dai.exact_transfer : ExactTransfer Dai.code`, for the 7,904 bytes in `dai/Code.lean`.

The rule is `∃ base, Reads code base ∧ Moves code base`. The slot is 2. `Reads` is `Dai.reads`
in `dai/ExactTransferFacts.lean`. This file proves `Moves`: what a successful `transfer`
leaves.

`transfer(dst, wad)` of DAI is `transferFrom(msg.sender, dst, wad)`. A successful `transfer`
passes eight trees of the certificate. The proof has one lemma for each tree that is entered
by an internal call, from the inside out:

    entry36    `sub`: the difference of two words, for a run that returns.
    entry37    `add`: the sum of two words, for a run that returns.
    entry5     the tree that writes. For any source, recipient and amount on the stack: a
               run that returns has stored the source's word minus the amount, then the
               recipient's word plus the amount, has logged once, and has left `true` on the
               stack.
    entry34    the body of `transferFrom` with the caller as the source: the caller's word
               covers the amount, the allowance is not looked at, and the run goes on through
               entry 4 into entry 5.
    entry10    pushes the caller as the source, calls entry 34, and returns what it returned.
    moves      the dispatcher and entry 38 up to the call of entry 10, and after the return
               the 22 instructions that write `true` to memory and RETURN.

`sub` and `add` revert when the result wraps around. The proof does not use that: the rule
asks for the recipient's word only when the sum is below 2^256, and the `require` in entry 34
already says that the caller's word covers the amount.

The lemmas speak about the world in the two relations of `lib/Stored.lean`: `Stored` for the
two SSTOREs, `Kept` for the SLOADs, the LOG3 and the RETURN. `ExactTransfer.paid_of_stored`
in `lib/Paid.lean` turns the two `Stored` facts into `Paid` and `Untouched`. No lemma reads
the memory: the rule does not speak about the log or about what `transfer` returns, so the
only memory that matters is the 64 bytes under each KECCAK256, and `keccak_scratch` reads
those whatever the memory was.
-/

open Jaune Blanc Blanc.Lift

namespace Dai

open PccDai
open Storage
open Scratch (added_32 added_64 masked_twice)
open ExactTransfer (covered_blanc word4 word36 slot_sender slot_account)

/-! ## Entries 36 and 37: `sub` and `add` -/

/-- **Entry 36, `sub`.** The stack holds `y`, `x` and the place to return to. A run that
returns has left `x - y` on the stack and has changed nothing else. -/
theorem entry36 {sevm : Sevm} {b D : Devm} {y x back : B256} {S : List B256} {M : Mem} {G : Nat}
    (run : SFunc.RunCut cert.prog sevm [] (St b (y :: x :: back :: S) M G) t_1e77_c36
      (.done (.returned D))) :
    ∃ G', D = St b ((x - y) :: S) M G' := by
  -- JUMPDEST, PUSH1 00, DUP3, DUP3, DUP5, SUB, SWAP2, POP, DUP2, GT, ISZERO, PUSH2 1e8b, JUMPI:
  -- the arm that does not jump reverts
  winv 12 at run
  relist at run
  rcases ric_branch run with ⟨-, _, run⟩ | ⟨-, _, run⟩
  · exact (SFunc.RunCutP.false_of_noOk run (by decide)).elim
  -- JUMPDEST, SWAP3, SWAP2, POP, POP and the jump back
  winv 5 at run
  relist at run
  obtain ⟨_, returned⟩ := ric_ret run
  obtain rfl := Outcome.returned.inj (Seg.done.inj returned)
  exact ⟨_, rfl⟩

/-- **Entry 37, `add`.** The stack holds `y`, `x` and the place to return to. A run that
returns has left `x + y` on the stack and has changed nothing else. -/
theorem entry37 {sevm : Sevm} {b D : Devm} {y x back : B256} {S : List B256} {M : Mem} {G : Nat}
    (run : SFunc.RunCut cert.prog sevm [] (St b (y :: x :: back :: S) M G) t_1e91_c37
      (.done (.returned D))) :
    ∃ G', D = St b ((x + y) :: S) M G' := by
  -- JUMPDEST, PUSH1 00, DUP3, DUP3, DUP5, ADD, SWAP2, POP, DUP2, LT, ISZERO, PUSH2 1ea5, JUMPI:
  -- the arm that does not jump reverts
  winv 12 at run
  relist at run
  rcases ric_branch run with ⟨-, _, run⟩ | ⟨-, _, run⟩
  · exact (SFunc.RunCutP.false_of_noOk run (by decide)).elim
  -- JUMPDEST, SWAP3, SWAP2, POP, POP and the jump back
  winv 5 at run
  relist at run
  obtain ⟨_, returned⟩ := ric_ret run
  obtain rfl := Outcome.returned.inj (Seg.done.inj returned)
  exact ⟨_, rfl⟩

/-! ## Entry 5: the two writes -/

/-- **Entry 5.** The stack holds a word that is dropped, the amount, the recipient, the
source and the place to return to. A run that returns has lowered the source's word in the
mapping at slot 2 by the amount, then raised the recipient's word by the amount, modulo
2^256 both, and has changed nothing else in the world. The recipient's word is read after
the source's is written. `true` is on the stack. -/
theorem entry5 {sevm : Sevm} (shanghai : ShanghaiOnwards sevm.benvStat.fork) {b D : Devm}
    {z wad dst src back : B256} {S : List B256} {M : Mem} {G : Nat}
    (run : SFunc.RunCut cert.prog sevm [] (St b (z :: wad :: dst :: src :: back :: S) M G)
      t_0db2_c5 (.done (.returned D))) :
    ∃ mid core M' G', D = St core (Bytes.toB256 [0x01] :: S) M' G' ∧
      Stored sevm.currentTarget (mapSlot src.toAdr.toB256 balances)
        (b.getStorVal sevm.currentTarget (mapSlot src.toAdr.toB256 balances) - wad) b mid ∧
      Stored sevm.currentTarget (mapSlot dst.toAdr.toB256 balances)
        (mid.getStorVal sevm.currentTarget (mapSlot dst.toAdr.toB256 balances) + wad) mid core := by
  -- JUMPDEST, PUSH2 0dfb and 17 instructions that write the source and 2 to memory, KECCAK256
  winv 19 at run
  rw [added_64, added_32, masked_twice] at run
  winv 1 at run
  rw [keccak_scratch] at run
  generalize ((((M.write (Bytes.toB256 [0x00]).toNat src.toAdr.toB256.toBytes).write
    (Bytes.toB256 [0x20]).toNat (Bytes.toB256 [0x02]).toBytes).read (Bytes.toB256 [0x00]).toNat
    (Bytes.toB256 [0x40]).toNat).2) = M1 at run
  -- SLOAD
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_sload shanghai step
  clear step
  -- DUP4, PUSH2 1e77 and the call of entry 36: the source's word minus the amount
  winv 2 at run
  obtain ⟨_, ⟨D', callee, run⟩ | ⟨D', -, halted⟩⟩ :=
    ric_call (show cert.prog[36]? = some t_1e77_c36 from rfl) run
  swap
  · cases halted
  obtain ⟨_, rfl⟩ := entry36 callee.cut
  clear callee
  -- JUMPDEST and 17 instructions that write the source and 2 to memory, KECCAK256
  winv 18 at run
  rw [added_64, added_32, masked_twice] at run
  winv 1 at run
  rw [keccak_scratch] at run
  generalize ((((M1.write (Bytes.toB256 [0x00]).toNat src.toAdr.toB256.toBytes).write
    (Bytes.toB256 [0x20]).toNat (Bytes.toB256 [0x02]).toBytes).read (Bytes.toB256 [0x00]).toNat
    (Bytes.toB256 [0x40]).toNat).2) = M2 at run
  -- DUP2, SWAP1, SSTORE
  winv 2 at run
  relist at run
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
  -- POP, PUSH2 0e87 and 17 instructions that write the recipient and 2 to memory, KECCAK256
  winv 19 at run
  rw [added_64, added_32, masked_twice] at run
  winv 1 at run
  rw [keccak_scratch] at run
  generalize ((((M2.write (Bytes.toB256 [0x00]).toNat dst.toAdr.toB256.toBytes).write
    (Bytes.toB256 [0x20]).toNat (Bytes.toB256 [0x02]).toBytes).read (Bytes.toB256 [0x00]).toNat
    (Bytes.toB256 [0x40]).toNat).2) = M3 at run
  -- SLOAD
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_sload shanghai step
  clear step
  -- DUP4, PUSH2 1e91 and the call of entry 37: the recipient's word plus the amount
  winv 2 at run
  obtain ⟨_, ⟨D', callee, run⟩ | ⟨D', -, halted⟩⟩ :=
    ric_call (show cert.prog[37]? = some t_1e91_c37 from rfl) run
  swap
  · cases halted
  obtain ⟨_, rfl⟩ := entry37 callee.cut
  clear callee
  -- JUMPDEST and 17 instructions that write the recipient and 2 to memory, KECCAK256
  winv 18 at run
  rw [added_64, added_32, masked_twice] at run
  winv 1 at run
  rw [keccak_scratch] at run
  generalize ((((M3.write (Bytes.toB256 [0x00]).toNat dst.toAdr.toB256.toBytes).write
    (Bytes.toB256 [0x20]).toNat (Bytes.toB256 [0x02]).toBytes).read (Bytes.toB256 [0x00]).toNat
    (Bytes.toB256 [0x40]).toNat).2) = M4 at run
  -- DUP2, SWAP1, SSTORE
  winv 2 at run
  relist at run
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
  relist at run
  winv 1 at run
  -- PUSH1 01, SWAP1, POP, SWAP4, SWAP3, POP, POP, POP and the jump back
  winv 8 at run
  relist at run
  obtain ⟨_, returned⟩ := ric_ret run
  obtain rfl := Outcome.returned.inj (Seg.done.inj returned)
  exact ⟨mid, _, _, _, rfl, debit, credit.after (kept_addLog _ _)⟩

/-! ## Entries 34 and 4: the `require`, and the allowance that is not looked at -/

/-- **Entry 34 with the caller as the source.** A run that returns started from a caller's
word that covers the amount, and has done what entry 5 does. The branch on
`src != msg.sender` goes to entry 4 with a zero, and entry 4 goes to entry 5: the trees that
read and lower the allowance are not entered. -/
theorem entry34 {sevm : Sevm} (shanghai : ShanghaiOnwards sevm.benvStat.fork) {b D : Devm}
    {wad dst back : B256} {S : List B256} {M : Mem} {G : Nat}
    (run : SFunc.RunCut cert.prog sevm [] (St b (wad :: dst :: sevm.caller.toB256 :: back :: S) M G)
      t_0a25_c34 (.done (.returned D))) :
    wad ≤ b.getStorVal sevm.currentTarget (mapSlot sevm.caller.toB256 balances) ∧
    ∃ mid core M' G', D = St core (Bytes.toB256 [0x01] :: S) M' G' ∧
      Stored sevm.currentTarget (mapSlot sevm.caller.toB256 balances)
        (b.getStorVal sevm.currentTarget (mapSlot sevm.caller.toB256 balances) - wad) b mid ∧
      Stored sevm.currentTarget (mapSlot dst.toAdr.toB256 balances)
        (mid.getStorVal sevm.currentTarget (mapSlot dst.toAdr.toB256 balances) + wad) mid core := by
  -- JUMPDEST and 19 instructions that write the caller and 2 to memory, KECCAK256
  winv 20 at run
  rw [added_64, added_32, masked_twice, toAdr_toB256] at run
  winv 1 at run
  rw [keccak_scratch] at run
  generalize ((((M.write (Bytes.toB256 [0x00]).toNat sevm.caller.toB256.toBytes).write
    (Bytes.toB256 [0x20]).toNat (Bytes.toB256 [0x02]).toBytes).read (Bytes.toB256 [0x00]).toNat
    (Bytes.toB256 [0x40]).toNat).2) = M1 at run
  -- SLOAD
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_sload shanghai step
  clear step
  -- LT, ISZERO, PUSH2 0adc, JUMPI: the arm that does not jump reverts
  winv 3 at run
  rcases ric_branch run with ⟨-, _, run⟩ | ⟨enough, _, run⟩
  · exact (SFunc.RunCutP.false_of_noOk run (by decide)).elim
  have covers := le_of_ltCheck_zero (Words.zero_of_iszero enough)
  clear enough
  refine ⟨covers, ?_⟩
  -- JUMPDEST, CALLER, PUSH20, AND, DUP5, PUSH20, AND, EQ, ISZERO, DUP1, ISZERO, PUSH2 0bb4, JUMPI:
  -- the source is the caller, so the allowance is not looked at
  winv 12 at run
  rw [ff20_and_word, Words.eqCheck_same, show B256.eqCheck 1 0 = 0 from by decide,
    show B256.eqCheck 0 0 = 1 from by decide] at run
  rcases ric_branchTo (List.not_mem_nil) (show cert.prog[4]? = some t_0bb4_c4 from rfl) run with
    ⟨other, -⟩ | ⟨-, _, run⟩
  · exact absurd other (by decide)
  -- entry 4: JUMPDEST, ISZERO, PUSH2 0db2, JUMPI
  winv 3 at run
  rw [show B256.eqCheck 0 0 = 1 from by decide] at run
  rcases ric_branchTo (List.not_mem_nil) (show cert.prog[5]? = some t_0db2_c5 from rfl) run with
    ⟨other, -⟩ | ⟨-, _, run⟩
  · exact absurd other (by decide)
  -- entry 5
  obtain ⟨mid, core, M', G', rfl, debit, credit⟩ := entry5 shanghai run
  rw [toAdr_toB256] at debit
  rw [(kept_afterSload sevm b _).word] at debit
  exact ⟨mid, core, M', G', rfl, debit.before (kept_afterSload sevm b _), credit⟩

/-! ## Entry 10: `transfer` calls `transferFrom` with the caller as the source -/

/-- **Entry 10.** The stack holds the amount, the recipient and the place to return to. A run
that returns has done what entry 34 does for the caller, and `true` is on the stack. -/
theorem entry10 {sevm : Sevm} (shanghai : ShanghaiOnwards sevm.benvStat.fork) {b D : Devm}
    {wad dst back : B256} {S : List B256} {M : Mem} {G : Nat}
    (run : SFunc.RunCut cert.prog sevm [] (St b (wad :: dst :: back :: S) M G)
      t_1df4_c10 (.done (.returned D))) :
    wad ≤ b.getStorVal sevm.currentTarget (mapSlot sevm.caller.toB256 balances) ∧
    ∃ mid core M' G', D = St core (Bytes.toB256 [0x01] :: S) M' G' ∧
      Stored sevm.currentTarget (mapSlot sevm.caller.toB256 balances)
        (b.getStorVal sevm.currentTarget (mapSlot sevm.caller.toB256 balances) - wad) b mid ∧
      Stored sevm.currentTarget (mapSlot dst.toAdr.toB256 balances)
        (mid.getStorVal sevm.currentTarget (mapSlot dst.toAdr.toB256 balances) + wad) mid core := by
  -- JUMPDEST, PUSH1 00, PUSH2 1e01, CALLER, DUP5, DUP5, PUSH2 0a25 and the call of entry 34
  winv 7 at run
  obtain ⟨_, ⟨D', callee, run⟩ | ⟨D', -, halted⟩⟩ :=
    ric_call (show cert.prog[34]? = some t_0a25_c34 from rfl) run
  swap
  · cases halted
  obtain ⟨covers, mid, core, M', G', rfl, debit, credit⟩ := entry34 shanghai callee.cut
  refine ⟨covers, mid, core, ?_⟩
  -- JUMPDEST, SWAP1, POP, SWAP3, SWAP2, POP, POP and the jump back
  winv 7 at run
  relist at run
  obtain ⟨_, returned⟩ := ric_ret run
  obtain rfl := Outcome.returned.inj (Seg.done.inj returned)
  exact ⟨_, _, rfl, debit, credit⟩

/-! ## The theorem -/

/-- **`transfer` of DAI moves the amount from the caller's word to the recipient's and leaves
everything else.** This is `Moves` for DAI with the mapping at slot 2. -/
theorem moves : ExactTransfer.Moves Dai.code balances := by
  intro msg post run image fork size selected
  have covered := covered_blanc fork
  have shanghai : ShanghaiOnwards (initSevm msg).benvStat.fork := covered.shanghaiOnwards
  obtain ⟨f, entry, h⟩ := Success.run_of_exec cert_fits image covered run
  obtain rfl : t_0000_c0 = f := Option.some.inj entry
  obtain ⟨-, _, h⟩ := dispatched size selected transfer_route
    (show cert.prog[38]? = some t_06b4_c38 from rfl) h
  generalize Mem.empty.write (Bytes.toB256 [0x40]).toNat free.toBytes = M0 at h
  -- entry 38: JUMPDEST, PUSH2 0700, PUSH1 04, DUP1, CALLDATASIZE, SUB, PUSH1 40, DUP2, LT,
  -- ISZERO, PUSH2 06ca, JUMPI: the arm that does not jump reverts
  winv 11 at h
  rcases ric_branch h with ⟨-, _, h⟩ | ⟨-, _, h⟩
  · exact (SFunc.RunCutP.false_of_noOk h (by decide)).elim
  -- JUMPDEST and 28 instructions that read the two arguments
  winv 29 at h
  relist at h
  rw [show Bytes.toB256 [0x20] + Bytes.toB256 [0x04] = Bytes.toB256 [0x24] from by decide,
    ff20_and_word, word4, word36] at h
  -- the call of entry 10
  obtain ⟨_, ⟨D, callee, h⟩ | ⟨D, callee, -⟩⟩ :=
    ric_call (show cert.prog[10]? = some t_1df4_c10 from rfl) h
  swap
  · exact (Success.no_success_entry transfer_halts (by decide)
      (show cert.prog[10]? = some t_1df4_c10 from rfl) callee.cut).elim
  obtain ⟨covers, mid, core, M', G', rfl, debit, credit⟩ := entry10 shanghai callee.cut
  rw [slot_sender] at covers debit
  rw [toAdr_toB256, slot_account] at credit
  -- JUMPDEST and 21 instructions that write `true` to memory, RETURN
  winv 22 at h
  relist at h
  obtain ⟨-, kept⟩ := halted_return h
  exact ExactTransfer.paid_of_stored covers debit (credit.after kept)

/-- **DAI satisfies exact-transfer.** -/
theorem exact_transfer : ExactTransfer Dai.code := ⟨balances, reads, moves⟩

#print axioms entry5
#print axioms moves
#print axioms exact_transfer

end Dai

-- The statement is the rule of `rules/ExactTransfer.lean` for the bytes of `dai/Code.lean`.
example : ExactTransfer Dai.code := Dai.exact_transfer

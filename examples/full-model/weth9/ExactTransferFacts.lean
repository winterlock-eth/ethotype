import weth9.QuietTransfer
import lib.CutRoute
import lib.Success
import lib.Paid
import rules.ExactTransferCandidates

/-!
# WETH9 and exact-transfer: what `balanceOf` answers, and the `require` of `transfer`

`Weth9.exact_transfer : ExactTransfer Weth9.code` is in `weth9/ExactTransfer.lean`. The rule
has two parts. This file holds the first, and a fact about the second that stands on its
own.

**`Reads`, proved: `Weth9.reads`.** `balanceOf` answers with the word of the holder in the
mapping at slot 3. The walk passes 110 instructions in three trees, 35 of them the
comparisons of the dispatcher:

    entry 0    the dispatcher: calldata size, selector, seven comparisons
    entry 28   `balanceOf`: rejects ether, reads the argument, calls entry 14,
               then writes the word at the free memory pointer and returns 32 bytes
    entry 14   the getter of the mapping: hashes the holder's key, loads its word

**`Moves` up to the `require`: `Weth9.transfer_requires`.** A successful `transfer`
carries no ether, and the caller's word in the mapping at slot 3 covers the amount. The walk
passes 127 instructions in four trees, 45 of them the comparisons of the dispatcher:

    entry 0    the dispatcher: calldata size, selector, nine comparisons
    entry 30   `transfer`: rejects ether, reads the two arguments, calls entry 17
    entry 17   pushes the caller as the source, calls entry 11
    entry 11   the body of `transferFrom`: hashes the source's key, loads its word,
               reverts if the word is below the amount

The first fact is the candidate `Unpaid` for WETH9. The second is the first half of `Paid`:
it is why the caller's word can be lowered by the amount as a number.

`Moves` itself is `Weth9.moves` in `weth9/ExactTransfer.lean`.
-/

open Jaune Blanc Blanc.Lift

namespace Weth9

open PccWeth9
open ExactTransfer (covered_blanc word4 word36 slot_sender slot_account)

/-- Put a stack back into the form of a list after SWAPs. -/
macro "restack" " at " h:ident : tactic =>
  `(tactic| simp only [List.set_cons_zero, List.set_cons_succ, Fin.isValue, Fin.coe_ofNat_eq_mod,
    Nat.reduceMod] at $h:ident)

/-- The slot of `balanceOf` in WETH9. -/
abbrev balances : B256 := Bytes.toB256 [0x03]

/-! ## What the kernel computes from the certificate -/

/-- Entries 17, 11, 4 and 5 hold no STOP, RETURN or SELFDESTRUCT and refer only to each other:
a run that enters them comes back or fails. -/
theorem transfer_halts : NoHaltSet cert.prog [17, 11, 4, 5] = true := by decide +kernel

/-- The comparisons of the dispatcher send `70a08231`, `balanceOf`, to entry 28. -/
theorem balanceOf_route :
    Selector.route (Bytes.toB256 [0x70, 0xa0, 0x82, 0x31]) (Selector.afterNexts 7 t_000d_c0) =
      some (Bytes.toB256 [0x70, 0xa0, 0x82, 0x31], 28) := by decide +kernel

/-- Entry 14, the getter of `balanceOf`, holds no STOP, RETURN or SELFDESTRUCT and refers to no
entry. -/
theorem getter_halts : NoHaltSet cert.prog [14] = true := by decide +kernel

/-! ## Word facts of the flags and of the scratch memory -/

/-- A mapping key from its scratch writes in the order of a getter: the slot at 0x20 first,
then the key at 0. -/
theorem keccak_scratch_slot_first (μ : Mem) (key base : B256) :
    (((μ.write (Bytes.toB256 [0x20]).toNat base.toBytes).write (Bytes.toB256 [0x00]).toNat
      key.toBytes).read (Bytes.toB256 [0x00]).toNat (Bytes.toB256 [0x40]).toNat).1.keccak =
      mapSlot key base :=
  congrArg Bytes.keccak (Mem.read_two_word_writes_at_raw_right_first μ 0 key base)

/-- `x == x` is one. -/
theorem eqCheck_self (x : B256) : B256.eqCheck x x = 1 := by
  simp only [B256.eqCheck, ↓reduceIte]

/-- ISZERO answered a word that is not zero: its operand was zero. -/
theorem zero_of_iszero {x : B256} (flag : B256.eqCheck x 0 ≠ 0) : x = 0 := by
  by_contra other
  simp only [B256.eqCheck, other, ↓reduceIte, ne_eq, not_true_eq_false] at flag

/-- Three ISZEROs after an LT that leave a word that is not zero: the LT answered zero. -/
theorem lt_zero_of_checks {x y : B256}
    (flag : B256.eqCheck (B256.eqCheck (B256.eqCheck (B256.ltCheck x y) 0) 0) 0 ≠ 0) :
    B256.ltCheck x y = 0 := by
  unfold B256.ltCheck at flag ⊢
  split
  · rename_i less
    simp only [less, ↓reduceIte] at flag
    exact absurd (by decide) flag
  · rfl

/-! ## The walk to the `require` -/

/-- **A successful `transfer` of WETH9 carries no ether, and the caller's balance covers the
amount.** -/
theorem transfer_requires {msg : Msg} {post : Devm}
    (run : Exec 0 (initSevm msg) (initDevm msg) (.ok post)) (image : msg.code = Weth9.code)
    (fork : ExactTransfer.Covered msg.benv.stat.fork) (size : msg.data.length < 2 ^ 256)
    (selected : msg.data.take 4 = ExactTransfer.transfer) :
    msg.value = 0 ∧
      ExactTransfer.amount msg.data ≤ ExactTransfer.before msg (ExactTransfer.sender balances msg) := by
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
  rcases ric_branch h with ⟨-, _, h⟩ | ⟨unpaid, _, h⟩
  · exact (SFunc.RunCutP.false_of_noOk h (by decide)).elim
  refine ⟨zero_of_iszero unpaid, ?_⟩
  -- JUMPDEST and 24 instructions that read the two arguments
  winv 25 at h
  restack at h
  rw [show Bytes.toB256 [0x20] + Bytes.toB256 [0x04] = Bytes.toB256 [0x24] from by decide,
    ff20_and_word, word4, word36] at h
  -- the call of entry 17
  obtain ⟨_, ⟨D, callee, -⟩ | ⟨D, callee, -⟩⟩ :=
    ric_call (show cert.prog[17]? = some t_0bce_c17 from rfl) h
  swap
  · exact (Success.no_success_entry transfer_halts (by decide)
      (show cert.prog[17]? = some t_0bce_c17 from rfl) callee.cut).elim
  have inner := callee.cut
  clear callee
  -- entry 17: JUMPDEST, PUSH1 00, PUSH2 0bdb, CALLER, DUP5, DUP5, PUSH2 068c
  winv 7 at inner
  -- the call of entry 11
  obtain ⟨_, ⟨D', callee, -⟩ | ⟨D', callee, -⟩⟩ :=
    ric_call (show cert.prog[11]? = some t_068c_c11 from rfl) inner
  swap
  · exact (Success.no_success_entry transfer_halts (by decide)
      (show cert.prog[11]? = some t_068c_c11 from rfl) callee.cut).elim
  have body := callee.cut
  clear callee
  -- entry 11: JUMPDEST and 19 instructions that write the caller and 3 to memory
  winv 20 at body
  rw [show Bytes.toB256 [0x20] + (Bytes.toB256 [0x20] + Bytes.toB256 [0x00]) = Bytes.toB256 [0x40]
      from by decide,
    show Bytes.toB256 [0x20] + Bytes.toB256 [0x00] = Bytes.toB256 [0x20] from by decide,
    ff20_and_word, ff20_and_word, toAdr_toB256, toAdr_toB256] at body
  -- KECCAK256: the key of the caller's balance
  winv 1 at body
  rw [keccak_scratch, slot_sender] at body
  -- SLOAD
  obtain ⟨d, step, body⟩ := ric_next body
  obtain ⟨_, rfl⟩ := ri_sload shanghai step
  clear step
  -- LT, ISZERO, ISZERO, ISZERO, PUSH2 06dc, JUMPI: the arm that does not jump reverts
  winv 5 at body
  rcases ric_branch body with ⟨-, _, body⟩ | ⟨enough, -⟩
  · exact (SFunc.RunCutP.false_of_noOk body (by decide)).elim
  exact B256.toNat_le_toNat (Storage.le_of_ltCheck_zero (lt_zero_of_checks enough))

/-- WETH9 satisfies the candidate `Unpaid`: its `transfer` rejects ether. -/
theorem unpaid : ExactTransfer.Unpaid Weth9.code :=
  fun _ _ sent => sent.run.elim fun run =>
    (transfer_requires run sent.image sent.fork sent.size sent.selected).1

/-! ## The walk of `balanceOf` -/

/-- **`balanceOf` of WETH9 answers with the word of the holder in the mapping at slot 3.**
This is `Reads` for WETH9, the companion fact of the rule. -/
theorem reads : ExactTransfer.Reads Weth9.code balances := by
  intro msg post run image fork size selected
  have covered := covered_blanc fork
  have shanghai : ShanghaiOnwards (initSevm msg).benvStat.fork := covered.shanghaiOnwards
  have four : 4 ≤ msg.data.length := by
    have length := congrArg List.length selected
    simp only [List.length_take, ExactTransfer.balanceOf, List.length_cons, List.length_nil]
      at length
    omega
  obtain ⟨f, entry, h⟩ := Success.run_of_exec cert_fits image covered run
  obtain rfl : t_0000_c0 = f := Option.some.inj entry
  -- PUSH1 60, PUSH1 40, MSTORE, PUSH1 04, CALLDATASIZE, LT, PUSH2 00af, JUMPI
  winv 7 at h
  rcases ric_branch h with ⟨-, _, h⟩ | ⟨short, -⟩
  swap
  · exact absurd (Success.size_not_lt size four) short
  have fp : FpMem 96 (Mem.empty.write (Bytes.toB256 [0x40]).toNat (Bytes.toB256 [0x60]).toBytes) :=
    FpMem.init
  generalize Mem.empty.write (Bytes.toB256 [0x40]).toNat (Bytes.toB256 [0x60]).toBytes = M0 at fp h
  -- PUSH1 00, CALLDATALOAD, PUSH29 0100…00, SWAP1, DIV, PUSH4 ffffffff, AND
  winv 7 at h
  rw [show Sevm.dataWord (initSevm msg) (Bytes.toB256 [0x00]) = Sevm.dataWord (initSevm msg) 0
      from rfl, Selector.word_div (s := initSevm msg) selected] at h
  obtain ⟨g, G', entry, h⟩ := Selector.run_of_route balanceOf_route h
  obtain rfl : t_0295_c28 = g := Option.some.inj entry
  -- entry 28: JUMPDEST, CALLVALUE, ISZERO, PUSH2 02a0, JUMPI
  winv 4 at h
  rcases ric_branch h with ⟨-, _, h⟩ | ⟨-, _, h⟩
  · exact (SFunc.RunCutP.false_of_noOk h (by decide)).elim
  -- JUMPDEST and 15 instructions that read the argument
  winv 17 at h
  restack at h
  rw [ff20_and_word, word4] at h
  -- the call of entry 14
  obtain ⟨_, ⟨D, callee, h⟩ | ⟨D, callee, -⟩⟩ :=
    ric_call (show cert.prog[14]? = some t_0b18_c14 from rfl) h
  swap
  · exact (Success.no_success_entry getter_halts (by decide)
      (show cert.prog[14]? = some t_0b18_c14 from rfl) callee.cut).elim
  have inner := callee.cut
  clear callee
  -- entry 14: JUMPDEST, PUSH1 03, PUSH1 20, MSTORE, DUP1, PUSH1 00, MSTORE, PUSH1 40, PUSH1 00, KECCAK256
  have fp1 : FpMem 96 ((M0.write (Bytes.toB256 [0x20]).toNat (Bytes.toB256 [0x03]).toBytes).write
      (Bytes.toB256 [0x00]).toNat (ExactTransfer.argument msg.data 4).toAdr.toB256.toBytes) :=
    (fp.write 32 _ (by decide) (by decide)).write 0 _ (by decide) (by decide)
  winv 10 at inner
  rw [keccak_scratch_slot_first, slot_account,
    show ((((M0.write (Bytes.toB256 [0x20]).toNat (Bytes.toB256 [0x03]).toBytes).write
      (Bytes.toB256 [0x00]).toNat (ExactTransfer.argument msg.data 4).toAdr.toB256.toBytes).read
      (Bytes.toB256 [0x00]).toNat (Bytes.toB256 [0x40]).toNat).2) = _
      from fp1.read_self (show 0 + 64 ≤ 96 by decide)] at inner
  generalize (M0.write (Bytes.toB256 [0x20]).toNat (Bytes.toB256 [0x03]).toBytes).write
      (Bytes.toB256 [0x00]).toNat (ExactTransfer.argument msg.data 4).toAdr.toB256.toBytes = M1
      at fp1 inner
  -- PUSH1 00, SWAP2, POP, SWAP1, POP, SLOAD
  winv 5 at inner
  restack at inner
  obtain ⟨d, step, inner⟩ := ric_next inner
  obtain ⟨_, rfl⟩ := ri_sload shanghai step
  clear step
  -- DUP2 and the jump back
  winv 1 at inner
  obtain ⟨_, returned⟩ := ric_ret inner
  obtain rfl := Outcome.returned.inj (Seg.done.inj returned)
  clear returned inner
  -- JUMPDEST, PUSH1 40, MLOAD: the free memory pointer is 0x60
  winv 3 at h
  rw [show (M1.read (Bytes.toB256 [0x40]).toNat 32).1 = _ from fp1.fp,
    show (M1.read (Bytes.toB256 [0x40]).toNat 32).2 = _ from fp1.read_self (show 64 + 32 ≤ 96 by decide),
    B256.toB256_toBytes] at h
  -- DUP1, DUP3, DUP2, MSTORE: the word goes to 0x60
  winv 4 at h
  show post.output = ((initDevm msg).getStorVal (initSevm msg).currentTarget
    (ExactTransfer.slot (Bytes.toB256 [0x03]) (ExactTransfer.account msg.data))).toBytes
  generalize (initDevm msg).getStorVal (initSevm msg).currentTarget
    (ExactTransfer.slot (Bytes.toB256 [0x03]) (ExactTransfer.account msg.data)) = v at h ⊢
  have fp2 := fp1.write_out v
  rw [show M1.write (B256.toNat 96) v.toBytes = M1.write 96 v.toBytes from rfl] at h
  -- PUSH1 20, ADD, SWAP2, POP, POP, PUSH1 40, MLOAD: the pointer again
  winv 7 at h
  restack at h
  rw [show ((M1.write 96 v.toBytes).read (Bytes.toB256 [0x40]).toNat 32).1 = _ from fp2.fp,
    show ((M1.write 96 v.toBytes).read (Bytes.toB256 [0x40]).toNat 32).2 = _
      from fp2.read_self (show 64 + 32 ≤ 128 by decide),
    B256.toB256_toBytes] at h
  -- DUP1, SWAP2, SUB, SWAP1, RETURN: 32 bytes from 0x60
  winv 4 at h
  restack at h
  obtain ⟨output, -⟩ := Storage.halted_return h
  rw [output]
  exact fp1.readback 96 v

#print axioms reads
#print axioms transfer_requires
#print axioms unpaid

end Weth9

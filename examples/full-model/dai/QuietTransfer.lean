import dai.Check
import lib.Certificate
import lib.Selector
import lib.Route

/-!
# DAI satisfies quiet-transfer

`Dai.quiet_transfer : QuietTransfer Dai.code`, for the 7,904 bytes in `dai/Code.lean`.

The certificate in `dai/Cert.lean` gives the bytes as 60 trees. Lean's kernel has checked it.
The proof walks the first tree, the dispatcher:

1. Eight instructions up to the branch on the ether of the message. DAI takes no ether: with
   a value that is not zero the dispatcher goes on in three instructions that end with REVERT.
   They hold no call instruction.
2. Seven instructions up to the branch on the calldata size. With fewer than four bytes the
   dispatcher goes on in four instructions that end with REVERT. DAI has no fallback.
3. Four instructions that compute the selector word. It is the first four calldata bytes.
4. The comparisons, a binary search. They send `a9059cbb` to entry 38 and `23b872dd` to
   entry 58.
5. From entry 38 the trees refer to entries 10, 34, 4, 5, 36 and 37. From entry 58 they refer
   to 34, 4, 5, 36 and 37. None of these holds a call instruction. The one call instruction
   of DAI, a STATICCALL of the precompiled contract for signatures, is in entry 18, the body of
   `permit`. Only entry 45, the wrapper of `permit`, refers to it.
-/

open Jaune Blanc Blanc.Lift

namespace Dai

open PccDai (cert t_0000_c0 t_000c_c0 t_0010_c0 t_001a_c0 t_0142_c0)

/-- The certificate fits the bytes. Lean's kernel decides this in `dai/Check.lean`. -/
theorem cert_fits : Cert.check Dai.code cert = true := PccDai.cert_check

/-! ## What the kernel computes from the certificate -/

/-- The arm for a message with ether, `PUSH1 00 DUP1 REVERT`, holds no call instruction and
refers to no entry. -/
theorem value_arm : t_000c_c0.execFreeIn [] = true := by decide +kernel

/-- The arm for calldata shorter than four bytes, `JUMPDEST PUSH1 00 DUP1 REVERT`, holds no
call instruction and refers to no entry. -/
theorem short_arm : t_0142_c0.execFreeIn [] = true := by decide +kernel

/-- `transfer`: entries 38, 10, 34, 4, 5, 36 and 37 hold no call instruction and refer only to
each other. -/
theorem transfer_closed : ExecFreeSet cert.prog [38, 10, 34, 4, 5, 36, 37] = true := by
  decide +kernel

/-- `transferFrom`: entries 58, 34, 4, 5, 36 and 37 hold no call instruction and refer only to
each other. -/
theorem transferFrom_closed : ExecFreeSet cert.prog [58, 34, 4, 5, 36, 37] = true := by
  decide +kernel

/-- The comparisons of the dispatcher send `a9059cbb` to entry 38. -/
theorem transfer_route :
    Selector.route (Bytes.toB256 [0xa9, 0x05, 0x9c, 0xbb]) (Selector.afterNexts 4 t_001a_c0) =
      some (Bytes.toB256 [0xa9, 0x05, 0x9c, 0xbb], 38) := by decide +kernel

/-- The comparisons of the dispatcher send `23b872dd` to entry 58. -/
theorem transferFrom_route :
    Selector.route (Bytes.toB256 [0x23, 0xb8, 0x72, 0xdd]) (Selector.afterNexts 4 t_001a_c0) =
      some (Bytes.toB256 [0x23, 0xb8, 0x72, 0xdd], 58) := by decide +kernel

/-! ## The walk through the dispatcher -/

variable {P : Sevm → Devm → Ninst → Devm → Prop} {s : Sevm} {b : Devm} {S : List B256}
  {M : Mem} {G : Nat} {T : Conf}

/-- From the first tree of DAI no call instruction is reached when the calldata selects
`transfer` or `transferFrom`. The stack and the memory at the start do not matter. -/
theorem no_call (hP : ∀ {s d n d'}, P s d n d' → Ninst.Run s d n d')
    (selected : QuietTransfer.Selected s.data)
    (run : Reach P cert.prog s ⟨St b S M G, t_0000_c0, []⟩ T) (target : AtExec T) : False := by
  have nothing : ∀ t ∈ ([] : List SFunc), t.execFreeIn [] = true := by
    simp only [List.not_mem_nil, false_imp_iff, implies_true]
  -- PUSH1 80, PUSH1 40, MSTORE, CALLVALUE, DUP1, ISZERO, PUSH2 0010, JUMPI
  obtain ⟨d, step, run⟩ := rr_next run target
  obtain ⟨_, rfl⟩ := ri_push (hP step)
  obtain ⟨d, step, run⟩ := rr_next run target
  obtain ⟨_, rfl⟩ := ri_push (hP step)
  obtain ⟨d, step, run⟩ := rr_next run target
  obtain ⟨_, rfl⟩ := ri_mstore (hP step)
  obtain ⟨d, step, run⟩ := rr_next run target
  obtain ⟨_, rfl⟩ := ri_callvalue (hP step)
  obtain ⟨d, step, run⟩ := rr_next run target
  obtain ⟨_, rfl⟩ := ri_dup rfl (hP step)
  obtain ⟨d, step, run⟩ := rr_next run target
  obtain ⟨_, rfl⟩ := ri_iszero (hP step)
  obtain ⟨d, step, run⟩ := rr_next run target
  obtain ⟨_, rfl⟩ := ri_push (hP step)
  rcases rr_branch run target with ⟨-, _, run⟩ | ⟨-, _, run⟩
  · -- a message with ether: PUSH1 00, DUP1, REVERT
    exact Reach.false_of_execFree (E := []) rfl run target value_arm nothing
  -- JUMPDEST, POP, PUSH1 04, CALLDATASIZE, LT, PUSH2 0142, JUMPI
  obtain ⟨_, run⟩ := rr_dest run target
  obtain ⟨d, step, run⟩ := rr_next run target
  obtain ⟨_, rfl⟩ := ri_pop (hP step)
  obtain ⟨d, step, run⟩ := rr_next run target
  obtain ⟨_, rfl⟩ := ri_push (hP step)
  obtain ⟨d, step, run⟩ := rr_next run target
  obtain ⟨_, rfl⟩ := ri_calldatasize (hP step)
  obtain ⟨d, step, run⟩ := rr_next run target
  obtain ⟨_, rfl⟩ := ri_lt (hP step)
  obtain ⟨d, step, run⟩ := rr_next run target
  obtain ⟨_, rfl⟩ := ri_push (hP step)
  rcases rr_branch run target with ⟨-, _, run⟩ | ⟨-, _, run⟩
  · -- PUSH1 00, CALLDATALOAD, PUSH1 e0, SHR
    obtain ⟨d, step, run⟩ := rr_next run target
    obtain ⟨_, rfl⟩ := ri_push (hP step)
    obtain ⟨d, step, run⟩ := rr_next run target
    obtain ⟨_, rfl⟩ := ri_calldataload (hP step)
    obtain ⟨d, step, run⟩ := rr_next run target
    obtain ⟨_, rfl⟩ := ri_push (hP step)
    obtain ⟨d, step, run⟩ := rr_next run target
    obtain ⟨_, rfl⟩ := ri_shr (hP step)
    rw [show (Bytes.toB256 [0xe0]).toNat = 224 from by decide,
      show Sevm.dataWord s (Bytes.toB256 [0x00]) = Sevm.dataWord s 0 from rfl] at run
    rcases selected with take | take
    · rw [Selector.word_shr (s := s) take] at run
      exact Selector.no_call_after_route hP transfer_route transfer_closed (by decide) run
        target (by simp only [List.not_mem_nil, false_imp_iff, implies_true])
    · rw [Selector.word_shr (s := s) take] at run
      exact Selector.no_call_after_route hP transferFrom_route transferFrom_closed (by decide)
        run target (by simp only [List.not_mem_nil, false_imp_iff, implies_true])
  · -- calldata shorter than four bytes: JUMPDEST, PUSH1 00, DUP1, REVERT
    exact Reach.false_of_execFree (E := []) rfl run target short_arm nothing

/-! ## The theorem -/

/-- **DAI satisfies quiet-transfer.** -/
theorem quiet_transfer : QuietTransfer Dai.code := by
  intro msg out run image fork _ selected
  refine QuietTransfer.quiet_of_no_reach cert_fits run image fork ?_
  intro T reach target
  exact no_call (b := initDevm msg) (S := []) (M := .empty) (G := msg.gas) StepIn.toRun
    selected reach target

#print axioms quiet_transfer

end Dai

-- The statement is the rule of `rules/QuietTransfer.lean` for the bytes of `dai/Code.lean`.
example : QuietTransfer Dai.code := Dai.quiet_transfer

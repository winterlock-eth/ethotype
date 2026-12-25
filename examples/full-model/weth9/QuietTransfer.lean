import weth9.Check
import lib.Certificate
import lib.Selector
import lib.Route

/-!
# WETH9 satisfies quiet-transfer

`Weth9.quiet_transfer : QuietTransfer Weth9.code`, for the 3,124 bytes in `weth9/Code.lean`.

The certificate in `weth9/Cert.lean` gives the bytes as 33 trees. Lean's kernel has checked
it. The proof walks the first tree, the dispatcher:

1. Eight instructions up to the branch on the calldata size. With fewer than four bytes the
   dispatcher calls entry 18, the fallback. Entry 18 holds no call instruction.
2. Seven instructions that compute the selector word. It is the first four calldata bytes.
3. The comparisons. They send `a9059cbb` to entry 30 and `23b872dd` to entry 25.
4. From entry 30 the trees refer to entries 17, 11, 4 and 5. From entry 25 they refer to
   11, 4 and 5. None of these holds a call instruction. The one call instruction of WETH9
   is in entry 12, the body of `withdraw`.
-/

open Jaune Blanc Blanc.Lift

namespace Weth9

open PccWeth9 (cert t_0000_c0 t_000d_c0 t_00af_c0)

/-- The certificate fits the bytes. Lean's kernel decides this in `weth9/Check.lean`. -/
theorem cert_fits : Cert.check Weth9.code cert = true := PccWeth9.cert_check

/-! ## What the kernel computes from the certificate -/

/-- The fallback: entry 18 holds no call instruction and refers to no entry. -/
theorem fallback_closed : ExecFreeSet cert.prog [18] = true := by decide +kernel

/-- The dispatcher's arm for short calldata holds no call instruction and refers to
entry 18 only. -/
theorem fallback_arm : t_00af_c0.execFreeIn [18] = true := by decide +kernel

/-- `transfer`: entries 30, 17, 11, 4 and 5 hold no call instruction and refer only to each
other. -/
theorem transfer_closed : ExecFreeSet cert.prog [30, 17, 11, 4, 5] = true := by decide +kernel

/-- `transferFrom`: entries 25, 11, 4 and 5 hold no call instruction and refer only to each
other. -/
theorem transferFrom_closed : ExecFreeSet cert.prog [25, 11, 4, 5] = true := by decide +kernel

/-- The comparisons of the dispatcher send `a9059cbb` to entry 30. -/
theorem transfer_route :
    Selector.route (Bytes.toB256 [0xa9, 0x05, 0x9c, 0xbb]) (Selector.afterNexts 7 t_000d_c0) =
      some (Bytes.toB256 [0xa9, 0x05, 0x9c, 0xbb], 30) := by decide +kernel

/-- The comparisons of the dispatcher send `23b872dd` to entry 25. -/
theorem transferFrom_route :
    Selector.route (Bytes.toB256 [0x23, 0xb8, 0x72, 0xdd]) (Selector.afterNexts 7 t_000d_c0) =
      some (Bytes.toB256 [0x23, 0xb8, 0x72, 0xdd], 25) := by decide +kernel

/-! ## The walk through the dispatcher -/

variable {P : Sevm → Devm → Ninst → Devm → Prop} {s : Sevm} {b : Devm} {S : List B256}
  {M : Mem} {G : Nat} {T : Conf}

/-- From the first tree of WETH9 no call instruction is reached when the calldata selects
`transfer` or `transferFrom`. The stack and the memory at the start do not matter. -/
theorem no_call (hP : ∀ {s d n d'}, P s d n d' → Ninst.Run s d n d')
    (selected : QuietTransfer.Selected s.data)
    (run : Reach P cert.prog s ⟨St b S M G, t_0000_c0, []⟩ T) (target : AtExec T) : False := by
  -- PUSH1 60, PUSH1 40, MSTORE, PUSH1 04, CALLDATASIZE, LT, PUSH2 00af, JUMPI
  obtain ⟨d, step, run⟩ := rr_next run target
  obtain ⟨_, rfl⟩ := ri_push (hP step)
  obtain ⟨d, step, run⟩ := rr_next run target
  obtain ⟨_, rfl⟩ := ri_push (hP step)
  obtain ⟨d, step, run⟩ := rr_next run target
  obtain ⟨_, rfl⟩ := ri_mstore (hP step)
  obtain ⟨d, step, run⟩ := rr_next run target
  obtain ⟨_, rfl⟩ := ri_push (hP step)
  obtain ⟨d, step, run⟩ := rr_next run target
  obtain ⟨_, rfl⟩ := ri_calldatasize (hP step)
  obtain ⟨d, step, run⟩ := rr_next run target
  obtain ⟨_, rfl⟩ := ri_lt (hP step)
  obtain ⟨d, step, run⟩ := rr_next run target
  obtain ⟨_, rfl⟩ := ri_push (hP step)
  rcases rr_branch run target with ⟨-, _, run⟩ | ⟨-, _, run⟩
  · -- PUSH1 00, CALLDATALOAD, PUSH29 0100…00, SWAP1, DIV, PUSH4 ffffffff, AND
    obtain ⟨d, step, run⟩ := rr_next run target
    obtain ⟨_, rfl⟩ := ri_push (hP step)
    obtain ⟨d, step, run⟩ := rr_next run target
    obtain ⟨_, rfl⟩ := ri_calldataload (hP step)
    obtain ⟨d, step, run⟩ := rr_next run target
    obtain ⟨_, rfl⟩ := ri_push (hP step)
    obtain ⟨d, step, run⟩ := rr_next run target
    obtain ⟨_, rfl⟩ := ri_swap rfl (hP step)
    obtain ⟨d, step, run⟩ := rr_next run target
    obtain ⟨_, rfl⟩ := ri_div (hP step)
    obtain ⟨d, step, run⟩ := rr_next run target
    obtain ⟨_, rfl⟩ := ri_push (hP step)
    obtain ⟨d, step, run⟩ := rr_next run target
    obtain ⟨_, rfl⟩ := ri_and (hP step)
    rcases selected with take | take
    · have word := Selector.word_div (s := s) take
      rw [show Sevm.dataWord s (Bytes.toB256 [0x00]) = Sevm.dataWord s 0 from rfl, word] at run
      exact Selector.no_call_after_route hP transfer_route transfer_closed (by decide) run
        target (by simp only [List.not_mem_nil, false_imp_iff, implies_true])
    · have word := Selector.word_div (s := s) take
      rw [show Sevm.dataWord s (Bytes.toB256 [0x00]) = Sevm.dataWord s 0 from rfl, word] at run
      exact Selector.no_call_after_route hP transferFrom_route transferFrom_closed (by decide)
        run target (by simp only [List.not_mem_nil, false_imp_iff, implies_true])
  · -- calldata shorter than four bytes: the fallback
    exact Reach.false_of_execFree fallback_closed run target fallback_arm
      (by simp only [List.not_mem_nil, false_imp_iff, implies_true])

/-! ## The theorem -/

/-- **WETH9 satisfies quiet-transfer.** -/
theorem quiet_transfer : QuietTransfer Weth9.code := by
  intro msg out run image fork _ selected
  refine QuietTransfer.quiet_of_no_reach cert_fits run image fork ?_
  intro T reach target
  exact no_call (b := initDevm msg) (S := []) (M := .empty) (G := msg.gas) StepIn.toRun
    selected reach target

#print axioms quiet_transfer

end Weth9

-- The statement is the rule of `rules/QuietTransfer.lean` for the bytes of `weth9/Code.lean`.
example : QuietTransfer Weth9.code := Weth9.quiet_transfer

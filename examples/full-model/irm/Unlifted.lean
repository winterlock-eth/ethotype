import Blanc.Lift.Check

/-!
# AdaptiveCurveIrm has no lifting certificate

`irm/irm.hex` holds the runtime code of Morpho's AdaptiveCurveIrm at
`0x870aC11D48B15DB9a138Cf899d20F13F79Ba00BC` on Ethereum mainnet: 2,717 bytes with SHA-256
`bf55155ac66f5485cbebe3a3739b3928aef70955256a22fed95802541e72d7ea`.

Blanc at the revision in use cannot lift these bytes. The instruction at `0x0636` is SAR,
`0x1d`. It is the last shift of `wExp`, on the path for a negative argument, and both
`borrowRate` and `borrowRateView` reach it. Blanc's lifter stops with

    Unsupported opcodes: no lifted Lean transfer (Blanc/Lift/Transfer.lean)
      - SAR (0x1d): pops 2, pushes 1 [occurrences: 1 at 0x0636]

and the reason is in the checker, not in the lifter: `ninstTransfer` has no case for SAR, so
`Cert.check` accepts no tree that holds it. The two theorems below say that. A certificate
for these bytes needs a Blanc whose `liftRegularTransfer` has the case. Jaune, the model of
the EVM, has SAR.

Nothing else here is about the contract. The bytes are kept for the day they can be lifted.
-/

open Jaune Blanc.Lift

namespace Irm

/-- Blanc's checker has no stack transfer for SAR, whatever the stack. -/
theorem sar_without_transfer (words : Blanc.AbstractStackSafety.Pattern) :
    ninstTransfer (.reg .sar) words = none := rfl

/-- So the checker accepts no tree whose next instruction is SAR, for any bytes, at any
program counter and with any frame. -/
theorem sar_rejected (code : ByteArray) (entries : List Entry) (rets pc : Nat)
    (frame : List AVal) (rest : SFunc) :
    checkNode code entries rets pc frame (.next (.reg .sar) rest) = false := by
  have none : absNinst (.reg .sar) frame = none := by
    unfold absNinst
    by_cases room : frame.length ≤ 1024
    · simp only [room, guard_true]
      rfl
    · simp only [room, guard_false]
      rfl
  simp only [checkNode, none, Bool.and_false]

#print axioms sar_without_transfer
#print axioms sar_rejected

end Irm

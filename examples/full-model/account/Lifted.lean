import account.Check
import Blanc.Lift.WalkKitSupport

/-!
The account is the single-signer account of `examples/recovery/account.py`, where its bytes
are `SOLE_CODE` and each instruction has its comment. `account/account.hex` holds them: 117
bytes with the SHA-256
`21f1259e0255fe972db477894d213bb7ef2ad4912c0c971f5a9b95893746c9bc`. The code is written by
hand, not compiled.

Lean's kernel accepted the certificate in `Blanc.Lift.PccAccount.cert_check`. Blanc's
soundness theorems turn that into facts about every execution of the 117 bytes
`Account.code`. The certificate is untrusted data: nothing below holds unless
`Cert.check Account.code cert = true`.
-/

open Jaune Blanc Blanc.Lift

namespace Account

/-- The lifted program: one entry of 108 nodes, as the lifter wrote it. -/
abbrev cert : Cert := PccAccount.cert

/-- The kernel's verdict on the certificate, stated for the bytes of `account/Code.lean`. -/
theorem cert_check : Cert.check code cert = true := PccAccount.cert_check

/-- Every execution from pc 0 that ends without an error is a run of the lifted program. -/
theorem lifted {s : Sevm} {pre post : Devm} (image : s.code = code)
    (fork : CoveredFork s.benvStat.fork) (run : Exec 0 s pre (.ok post)) :
    SProg.Run cert.prog s pre post :=
  lift_sound cert_check image fork run

/-- The form for an execution with any outcome, a revert or an exceptional halt included.
Every node on the frame's own chain is reached from entry 0 of the lifted program by its
steps, in the frame's own state, and sits at a cursor that the checker accepted. -/
theorem lifted_prefix {root node : Exec.Deriv} (start : root.pc = 0)
    (image : root.sevm.code = code) (fork : CoveredFork root.sevm.benvStat.fork)
    (chain : Exec.Deriv.ParentPrefix root node) :
    ∃ κ, Reach (StepIn root) cert.prog root.sevm ((Cursor.start cert).conf root.devm)
        (κ.conf node.devm) ∧ CursorOK code cert node κ :=
  reach_of_parentPrefix_noStateGas cert_check start image fork.rules_stateGas_none chain

#print axioms cert_check
#print axioms lifted
#print axioms lifted_prefix

end Account

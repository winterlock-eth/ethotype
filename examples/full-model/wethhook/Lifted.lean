import wethhook.Check
import Blanc.Lift.WalkKitSupport

/-!
Lean's kernel accepted the certificate in `Blanc.Lift.PccWethhook.cert_check`. Blanc's
soundness theorems turn that into facts about every execution of the 6,257 bytes
`Wethhook.code`. The certificate is untrusted data: nothing below holds unless
`Cert.check Wethhook.code cert = true`.
-/

open Jaune Blanc Blanc.Lift

namespace Wethhook

/-- The lifted program: 54 entries, as the lifter wrote them. -/
abbrev cert : Cert := PccWethhook.cert

/-- The kernel's verdict on the certificate, stated for the bytes of `wethhook/Code.lean`. -/
theorem cert_check : Cert.check code cert = true := PccWethhook.cert_check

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

end Wethhook

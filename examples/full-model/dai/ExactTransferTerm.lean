import rules.ExactTransferTerm
import dai.ExactTransfer

/-!
DAI satisfies exact-transfer in the form that is published: the rule as one term, see
`rules/ExactTransferTerm.lean`. Nothing is proved again here. The theorem is
`Dai.exact_transfer` carried over the equivalence of the two forms.
-/

namespace Dai

/-- **DAI satisfies exact-transfer**, stated with the term. -/
theorem exact_transfer_term : ExactTransferTerm Dai.code :=
  (exactTransferTerm_iff Dai.code).mpr Dai.exact_transfer

#print axioms exact_transfer_term

end Dai

example : ExactTransferTerm Dai.code := Dai.exact_transfer_term

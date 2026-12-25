import rules.ExactTransferTerm
import weth9.ExactTransfer

/-!
WETH9 satisfies exact-transfer in the form that is published: the rule as one term, see
`rules/ExactTransferTerm.lean`. Nothing is proved again here. The theorem is
`Weth9.exact_transfer` carried over the equivalence of the two forms.
-/

namespace Weth9

/-- **WETH9 satisfies exact-transfer**, stated with the term. -/
theorem exact_transfer_term : ExactTransferTerm Weth9.code :=
  (exactTransferTerm_iff Weth9.code).mpr exact_transfer

#print axioms exact_transfer_term

end Weth9

example : ExactTransferTerm Weth9.code := Weth9.exact_transfer_term

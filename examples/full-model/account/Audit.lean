import lib.Audit
import account.Lifted
import account.SignerOnlyPayment
import rules.SignerOnlyPaymentSanity

/-!
What the theorems about the account rest on. See `lib/Audit.lean` for what the walk reports and
when it fails.
-/

-- The certificate and what Blanc's soundness theorems give for it.
-- `lift_sound` names `lift_sound_noStateGas` only inside its proof.
#audit Account.cert_check Account.lifted Account.lifted_prefix
  through Blanc.Lift.lift_sound_noStateGas

-- The wallet theorem for its first statement. `Payment.payment` names `Account.lifted`, and
-- the walk reaches `lift_sound_noStateGas` through it.
#audit Payment.certificate through Blanc.Lift.lift_sound_noStateGas

-- The statement of the rule alone.
#audit SignerOnlyPayment

-- The theorem for the rule, and how the two statements relate.
#audit Account.signer_only_payment Account.property_iff Account.bare
  SignerOnlyPayment.frame_iff_property SignerOnlyPayment.rule_of_property
  through Blanc.Lift.lift_sound_noStateGas

-- The checks of the statement.
#audit SignerOnlyPayment.named_iff SignerOnlyPayment.rejects_of_rule
  SignerOnlyPayment.rule_of_tied SignerOnlyPayment.rule_of_large SignerOnlyPayment.entry_exists
  SignerOnlyPayment.rule_child SignerOnlyPayment.open_not_rule SignerOnlyPayment.shut_iff

#imports account.SignerOnlyPayment

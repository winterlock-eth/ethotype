import lib.Signed
import account.Certificate

/-!
# The account satisfies signer-only-payment

Nothing about the account is proved here. The wallet theorem was proved for the statement
`Payment.property` of `account/Authorization.lean`, which speaks about any frame with an empty
stack and no memory and uses Blanc's names. The rule `SignerOnlyPayment` speaks about the
frames that the machine starts for a message and uses the model's names only.

* `frame_iff_property`: `Payment.property` is the candidate `FromFrame`, for any code. The two
  differ in the names for the forks, the calldata words and the answer of ECRECOVER, and in
  the order of the hypotheses.
* `rule_of_property`: so the rule follows from `Payment.property`, for any code.
* `Account.signer_only_payment`: the theorem in the form the checker takes, carried over
  from `Payment.certificate`.
* `Account.property_iff`: for the account's bytes the two statements hold for the same inputs.
* `Account.bare`: the candidate without inputs, from `Payment.payment`.
-/

open Jaune Blanc Blanc.Lift

namespace SignerOnlyPayment

/-- What the candidate says of a frame with calldata is what the first statement says. -/
theorem authorized_iff (s : Sevm) (b post : Devm) :
    Frame.Authorized s b post ↔ Payment.Authorized s b post := by
  unfold Frame.Authorized Payment.Authorized
  rw [recovered_eq]
  exact Iff.rfl

/-- The same for both kinds of calldata. -/
theorem outcome_iff (s : Sevm) (b post : Devm) :
    (if s.data.length = 0 then post.state = b.state else Frame.Authorized s b post) ↔
      Payment.Outcome s b post := by
  unfold Payment.Outcome
  by_cases empty : s.data.length = 0
  · rw [ite_eq_left empty, ite_eq_left empty]
  · rw [ite_eq_right empty, ite_eq_right empty]
    exact authorized_iff s b post

/-- **The first statement of the wallet theorem is the candidate about any frame.** For any
code and any inputs. -/
theorem frame_iff_property (code : ByteArray) (primary expected : Nat) :
    FromFrame code primary expected ↔ Payment.property code primary expected := by
  constructor
  · rintro ⟨positive, same, all⟩
    exact ⟨positive, same, fun s b post image slot fresh fork size direct run =>
      (outcome_iff s b post).mp
        (all s b post run image ((covered_iff _).mpr fork) fresh.1 fresh.2 size slot direct)⟩
  · rintro ⟨positive, same, all⟩
    exact ⟨positive, same, fun s b post run image fork stack memory size slot direct =>
      (outcome_iff s b post).mpr
        (all s b post image slot ⟨stack, memory⟩ ((covered_iff _).mp fork) size direct run)⟩

/-- **The rule follows from the first statement of the wallet theorem.** For any code and any
inputs. The converse is not claimed: the first statement speaks about more frames. -/
theorem rule_of_property {code : ByteArray} {primary expected : Nat}
    (first : Payment.property code primary expected) :
    SignerOnlyPayment code primary expected :=
  rule_of_frame ((frame_iff_property code primary expected).mpr first)

#print axioms frame_iff_property
#print axioms rule_of_property

end SignerOnlyPayment

namespace Account

/-- **The account satisfies signer-only-payment** for exactly the inputs that the evaluator of
`lib/Signed.lean` accepts: the word in storage slot 0 and the wallet's signer, when they are
one number that is not zero. -/
theorem signer_only_payment (primary expected : Nat) :
    SignerOnlyPayment Account.code primary expected ↔
      SignerOnlyPayment.evaluate primary expected = true :=
  ⟨fun rule => decide_eq_true ⟨rule.1, rule.2.1⟩,
    fun accepted =>
      SignerOnlyPayment.rule_of_property ((Payment.certificate primary expected).mpr accepted)⟩

/-- For the account's bytes the first statement and the rule hold for the same inputs. -/
theorem property_iff (primary expected : Nat) :
    Payment.property Account.code primary expected ↔
      SignerOnlyPayment Account.code primary expected :=
  (Payment.certificate primary expected).trans (signer_only_payment primary expected).symm

/-- The account satisfies the candidate without inputs: whatever word slot 0 holds, a
successful call with calldata carries a signature that ECRECOVER resolves to that word. When
slot 0 holds zero, no call with calldata succeeds. -/
theorem bare : SignerOnlyPayment.Bare Account.code :=
  fun _ msg post run image fork size _ direct =>
    (SignerOnlyPayment.outcome_iff (initSevm msg) (initDevm msg) post).mpr
      (Payment.payment image ⟨rfl, rfl⟩ ((SignerOnlyPayment.covered_iff _).mp fork) size direct
        run)

#print axioms signer_only_payment
#print axioms property_iff
#print axioms bare

end Account

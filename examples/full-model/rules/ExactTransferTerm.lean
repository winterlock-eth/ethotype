import rules.ExactTransfer

/-!
# exact-transfer as one term

A published rule is one Lean term over the model. It can use the definitions of the model and
of Lean, and its own definitions are written out in it. It cannot declare a type.
`rules/ExactTransfer.lean` names its two groups of conditions with the structures `Paid` and
`Untouched`, and a structure is a type.

`ExactTransferTerm` is the same rule with the conditions joined by `∧`, in the same order.
`exactTransferTerm_iff` proves that the two say the same of every code. The term is what gets
published. The statement to read is the one in `rules/ExactTransfer.lean`.
-/

open Jaune ExactTransfer

/-- **exact-transfer**, with the fields of `Paid` and `Untouched` written out. -/
def ExactTransferTerm (code : ByteArray) : Prop :=
  ∃ base : B256, Reads code base ∧
    ∀ (msg : Msg) (post : Devm) (_ : Exec 0 (initSevm msg) (initDevm msg) (.ok post)),
      msg.code = code → Covered msg.benv.stat.fork →
      msg.data.length < 2 ^ 256 → msg.data.take 4 = transfer →
      -- Paid: apart, same
      ((sender base msg ≠ receiver base msg →
          after msg post (sender base msg) + amount msg.data = before msg (sender base msg) ∧
          (before msg (receiver base msg) + amount msg.data < 2 ^ 256 →
            after msg post (receiver base msg) =
              before msg (receiver base msg) + amount msg.data)) ∧
        (sender base msg = receiver base msg →
          amount msg.data ≤ before msg (sender base msg) ∧
          after msg post (sender base msg) = before msg (sender base msg))) ∧
      -- Untouched: rest, foreign, accounts, transient, deletions
      ((∀ key, key ≠ sender base msg → key ≠ receiver base msg →
          post.getStorVal msg.currentTarget key =
            (initDevm msg).getStorVal msg.currentTarget key) ∧
        (∀ owner key, owner ≠ msg.currentTarget →
          post.getStorVal owner key = (initDevm msg).getStorVal owner key) ∧
        (∀ a, (post.getAcct a).nonce = ((initDevm msg).getAcct a).nonce ∧
          (post.getAcct a).bal = ((initDevm msg).getAcct a).bal ∧
          (post.getAcct a).code = ((initDevm msg).getAcct a).code) ∧
        post.world.transientStorage = (initDevm msg).world.transientStorage ∧
        post.accountsToDelete = (initDevm msg).accountsToDelete)

/-- The term and the rule say the same of every code. -/
theorem exactTransferTerm_iff (code : ByteArray) : ExactTransferTerm code ↔ ExactTransfer code := by
  constructor
  · rintro ⟨base, reads, moves⟩
    refine ⟨base, reads, fun msg post run code fork size selected => ?_⟩
    obtain ⟨⟨apart, same⟩, rest, foreign, accounts, transient, deletions⟩ :=
      moves msg post run code fork size selected
    exact ⟨⟨apart, same⟩, ⟨rest, foreign, accounts, transient, deletions⟩⟩
  · rintro ⟨base, reads, moves⟩
    refine ⟨base, reads, fun msg post run code fork size selected => ?_⟩
    obtain ⟨paid, untouched⟩ := moves msg post run code fork size selected
    exact ⟨⟨paid.apart, paid.same⟩, untouched.rest, untouched.foreign, untouched.accounts,
      untouched.transient, untouched.deletions⟩

#print axioms exactTransferTerm_iff

import rules.ExactTransfer

/-!
# exact-transfer: the statements that were weighed

The rule in `rules/ExactTransfer.lean` is one of several statements that can stand for the
sentence "the sender's balance is lower and the receiver's higher by exactly the amount, and
nothing else changed". This file states the others and proves how each relates to the rule.
Like the rule, it uses the definitions of the model and nothing else.

| Statement | Relation to the rule | Difference |
|-----------|----------------------|------------|
| `Words` | follows from it | Without `Reads`: nothing ties the words to what `balanceOf` answers. |
| `Keyed` | follows from it | Any map from addresses to storage keys, where the rule has Solidity's. |
| `Strict` | implies it | The recipient's balance is exact as a number, always: no frame succeeds without room. |
| `Wrapping` | between `Strict` and the rule | Without room the recipient's word is the sum modulo 2^256. |
| `Lenient` | follows from it | Paying oneself more than one has is allowed. |
| `WhenAccepted` | follows from it | Speaks only about frames that do not answer `false`. |
| `Sketch` | follows from `Strict` if Keccak-256 never maps two addresses to one key | The first sketch: it tells cases apart by addresses, not by keys. |
| `Unpaid` | independent | A successful `transfer` carries no ether. |
| `At` | the rule is "`At` for some slot" | The slot is an input of the rule. |

`seen_sender` and `seen_receiver` say what the rule means for somebody who calls `balanceOf`
before and after.
-/

open Jaune

namespace ExactTransfer

/-- The frames `Moves` speaks about: a successful execution of the frame that the machine
starts for a call of `transfer` on `code`. -/
structure Sent (code : ByteArray) (msg : Msg) (post : Devm) : Prop where
  run : Nonempty (Exec 0 (initSevm msg) (initDevm msg) (.ok post))
  image : msg.code = code
  fork : Covered msg.benv.stat.fork
  size : msg.data.length < 2 ^ 256
  selected : msg.data.take 4 = transfer

/-- `Moves` in terms of `Sent`. -/
theorem moves_iff {code : ByteArray} {base : B256} :
    Moves code base ↔
      ∀ msg post, Sent code msg post → Paid base msg post ∧ Untouched base msg post :=
  ⟨fun moves _ _ sent =>
    sent.run.elim fun run => moves _ _ run sent.image sent.fork sent.size sent.selected,
   fun all _ _ run image fork size selected => all _ _ ⟨⟨run⟩, image, fork, size, selected⟩⟩

/-! ## 1. Storage words only -/

/-- **Words.** The rule without what `balanceOf` answers. It speaks about two words of the
storage and does not say that anybody reads them as balances. A contract that keeps the
balances that `balanceOf` reports in one mapping and moves numbers in another satisfies it. -/
def Words (code : ByteArray) : Prop := ∃ base : B256, Moves code base

theorem words_of_rule {code : ByteArray} (rule : ExactTransfer code) : Words code :=
  let ⟨base, _, moves⟩ := rule
  ⟨base, moves⟩

/-! ## 2. Any place for a balance -/

/-- **Keyed.** The rule with any map from addresses to storage keys where the rule has
Solidity's. It covers other layouts: Vyper hashes the slot before the address, some libraries
hash fewer bytes. But it admits a contract that keeps one word for all holders: with a
constant map every transfer is a transfer between one word and itself, and the statement
then only asks that the word stays. With Solidity's map two addresses share a word only if
Keccak-256 maps their 64 bytes to one value. -/
def Keyed (code : ByteArray) : Prop :=
  ∃ key : Adr → B256,
    (∀ (msg : Msg) (post : Devm) (_ : Exec 0 (initSevm msg) (initDevm msg) (.ok post)),
      msg.code = code → Covered msg.benv.stat.fork →
      msg.data.length < 2 ^ 256 → msg.data.take 4 = balanceOf →
      post.output =
        ((initDevm msg).getStorVal msg.currentTarget (key (account msg.data))).toBytes) ∧
    ∀ msg post, Sent code msg post →
      (key msg.caller ≠ key (account msg.data) →
        after msg post (key msg.caller) + amount msg.data = before msg (key msg.caller) ∧
        (before msg (key (account msg.data)) + amount msg.data < 2 ^ 256 →
          after msg post (key (account msg.data)) =
            before msg (key (account msg.data)) + amount msg.data)) ∧
      (key msg.caller = key (account msg.data) →
        amount msg.data ≤ before msg (key msg.caller) ∧
        after msg post (key msg.caller) = before msg (key msg.caller)) ∧
      (∀ other, other ≠ key msg.caller → other ≠ key (account msg.data) →
        post.getStorVal msg.currentTarget other =
          (initDevm msg).getStorVal msg.currentTarget other) ∧
      (∀ owner other, owner ≠ msg.currentTarget →
        post.getStorVal owner other = (initDevm msg).getStorVal owner other) ∧
      (∀ a, (post.getAcct a).nonce = ((initDevm msg).getAcct a).nonce ∧
        (post.getAcct a).bal = ((initDevm msg).getAcct a).bal ∧
        (post.getAcct a).code = ((initDevm msg).getAcct a).code) ∧
      post.world.transientStorage = (initDevm msg).world.transientStorage ∧
      post.accountsToDelete = (initDevm msg).accountsToDelete

theorem keyed_of_rule {code : ByteArray} (rule : ExactTransfer code) : Keyed code := by
  obtain ⟨base, reads, moves⟩ := rule
  refine ⟨slot base, reads, fun msg post sent => ?_⟩
  obtain ⟨paid, rest⟩ := moves_iff.mp moves msg post sent
  exact ⟨paid.apart, paid.same, rest.rest, rest.foreign, rest.accounts, rest.transient,
    rest.deletions⟩

/-! ## 3. No room needed, and modular arithmetic -/

/-- In every successful `transfer` between two words the recipient's word has room for the
amount. A token that adds with a check has this: the frame fails without room. -/
def Roomy (code : ByteArray) (base : B256) : Prop :=
  ∀ msg post, Sent code msg post → sender base msg ≠ receiver base msg →
    before msg (receiver base msg) + amount msg.data < 2 ^ 256

/-- `Moves` without the condition on room: the recipient's balance is higher by exactly the
amount, as a number, in every successful frame. -/
def MovesStrictly (code : ByteArray) (base : B256) : Prop :=
  ∀ msg post, Sent code msg post →
    Paid base msg post ∧ Untouched base msg post ∧
    (sender base msg ≠ receiver base msg →
      after msg post (receiver base msg) = before msg (receiver base msg) + amount msg.data)

/-- `Moves` with the sum modulo 2^256 where the rule is silent. -/
def MovesWrapping (code : ByteArray) (base : B256) : Prop :=
  ∀ msg post, Sent code msg post →
    Paid base msg post ∧ Untouched base msg post ∧
    (sender base msg ≠ receiver base msg →
      after msg post (receiver base msg) =
        (before msg (receiver base msg) + amount msg.data) % 2 ^ 256)

/-- **Strict.** The sentence of the lending market read literally: "should … increase … by
exactly the given amount", whatever the state. A token that adds without a check does not
satisfy it: from a state where the recipient's word is 2^256 − 1, a transfer of 1 succeeds
and leaves the recipient with 0. -/
def Strict (code : ByteArray) : Prop := ∃ base : B256, Reads code base ∧ MovesStrictly code base

/-- **Wrapping.** What a token that adds without a check does, said in full. -/
def Wrapping (code : ByteArray) : Prop := ∃ base : B256, Reads code base ∧ MovesWrapping code base

/-- Strict is the rule plus "no frame succeeds without room". -/
theorem strictly_iff {code : ByteArray} {base : B256} :
    MovesStrictly code base ↔ Moves code base ∧ Roomy code base := by
  constructor
  · intro strict
    refine ⟨moves_iff.mpr fun msg post sent => ⟨(strict msg post sent).1, (strict msg post sent).2.1⟩,
      fun msg post sent apart => ?_⟩
    have exact := (strict msg post sent).2.2 apart
    have bound : after msg post (receiver base msg) < 2 ^ 256 := B256.toNat_lt _
    omega
  · intro ⟨moves, roomy⟩ msg post sent
    obtain ⟨paid, rest⟩ := moves_iff.mp moves msg post sent
    exact ⟨paid, rest, fun apart => (paid.apart apart).2 (roomy msg post sent apart)⟩

theorem wrapping_of_strictly {code : ByteArray} {base : B256} (strict : MovesStrictly code base) :
    MovesWrapping code base := by
  intro msg post sent
  obtain ⟨paid, rest, exact⟩ := strict msg post sent
  refine ⟨paid, rest, fun apart => ?_⟩
  have bound : after msg post (receiver base msg) < 2 ^ 256 := B256.toNat_lt _
  rw [← exact apart]
  exact (Nat.mod_eq_of_lt bound).symm

theorem moves_of_wrapping {code : ByteArray} {base : B256} (wrapping : MovesWrapping code base) :
    Moves code base :=
  moves_iff.mpr fun msg post sent => ⟨(wrapping msg post sent).1, (wrapping msg post sent).2.1⟩

theorem wrapping_of_strict {code : ByteArray} (strict : Strict code) : Wrapping code :=
  let ⟨base, reads, moves⟩ := strict
  ⟨base, reads, wrapping_of_strictly moves⟩

theorem rule_of_wrapping {code : ByteArray} (wrapping : Wrapping code) : ExactTransfer code :=
  let ⟨base, reads, moves⟩ := wrapping
  ⟨base, reads, moves_of_wrapping moves⟩

theorem rule_of_strict {code : ByteArray} (strict : Strict code) : ExactTransfer code :=
  rule_of_wrapping (wrapping_of_strict strict)

/-! ## 4. Paying oneself -/

/-- **Lenient.** The rule, but when the two balances are one word it only asks that the word
stays. A token that lets a holder "send" itself more than it has satisfies this and not the
rule. -/
def Lenient (code : ByteArray) : Prop :=
  ∃ base : B256, Reads code base ∧ ∀ msg post, Sent code msg post →
    (sender base msg ≠ receiver base msg →
      after msg post (sender base msg) + amount msg.data = before msg (sender base msg) ∧
      (before msg (receiver base msg) + amount msg.data < 2 ^ 256 →
        after msg post (receiver base msg) = before msg (receiver base msg) + amount msg.data)) ∧
    (sender base msg = receiver base msg →
      after msg post (sender base msg) = before msg (sender base msg)) ∧
    Untouched base msg post

theorem lenient_of_rule {code : ByteArray} (rule : ExactTransfer code) : Lenient code := by
  obtain ⟨base, reads, moves⟩ := rule
  refine ⟨base, reads, fun msg post sent => ?_⟩
  obtain ⟨paid, rest⟩ := moves_iff.mp moves msg post sent
  exact ⟨paid.apart, fun same => (paid.same same).2, rest⟩

/-! ## 5. Tokens that answer `false` -/

/-- **WhenAccepted.** The rule for the frames that do not return the 32 bytes of `false`.
Some tokens end a refused transfer without an error and answer `false`. They do not satisfy
the rule, and they satisfy this. A caller that treats `false` as a failure can use it. -/
def WhenAccepted (code : ByteArray) : Prop :=
  ∃ base : B256, Reads code base ∧ ∀ msg post, Sent code msg post →
    post.output ≠ (0 : B256).toBytes → Paid base msg post ∧ Untouched base msg post

theorem whenAccepted_of_rule {code : ByteArray} (rule : ExactTransfer code) : WhenAccepted code :=
  let ⟨base, reads, moves⟩ := rule
  ⟨base, reads, fun msg post sent _ => moves_iff.mp moves msg post sent⟩

/-! ## 6. The first sketch -/

/-- **Sketch.** The statement as it was first sketched: the cases are told apart by
addresses. For two addresses with one key it asks what no token with a mapping does, so it
cannot be proved for such a token without a fact about Keccak-256 that nobody has. It says
nothing about a transfer to oneself, about other storage, or about ether. -/
def Sketch (code : ByteArray) : Prop :=
  ∃ base : B256, ∀ msg post, Sent code msg post → msg.caller ≠ account msg.data →
    after msg post (sender base msg) + amount msg.data = before msg (sender base msg) ∧
    after msg post (receiver base msg) = before msg (receiver base msg) + amount msg.data ∧
    ∀ other : Adr, other ≠ msg.caller → other ≠ account msg.data →
      after msg post (slot base other) = before msg (slot base other)

/-- The sketch follows from `Strict` if no two addresses have one key. The hypothesis is about
Keccak-256 on 2^160 inputs. By the count of pairs it is more likely false than true, and no
pair is known. -/
theorem sketch_of_strictly {code : ByteArray} {base : B256} (strict : MovesStrictly code base)
    (distinct : ∀ a b : Adr, slot base a = slot base b → a = b) : Sketch code := by
  refine ⟨base, fun msg post sent other => ?_⟩
  obtain ⟨paid, rest, exact⟩ := strict msg post sent
  have apart : sender base msg ≠ receiver base msg := fun same => other (distinct _ _ same)
  refine ⟨(paid.apart apart).1, exact apart, fun third notCaller notRecipient => ?_⟩
  show (post.getStorVal msg.currentTarget (slot base third)).toNat = _
  rw [rest.rest _ (fun same => notCaller (distinct _ _ same))
    (fun same => notRecipient (distinct _ _ same))]
  rfl

/-! ## 7. Ether sent along -/

/-- **Unpaid.** A successful `transfer` carries no ether. The rule does not say this: it says
that the frame moves no ether, and the ether of the message has moved before the frame
starts. Neither statement follows from the other. -/
def Unpaid (code : ByteArray) : Prop :=
  ∀ msg post, Sent code msg post → msg.value = 0

/-! ## 8. The slot as an input -/

/-- **At.** The rule with the slot as an input, a number. A proof for a token shows `At` for
its slot, and that is more than the rule: it names the mapping. But a checker cannot be given
`At` as "holds exactly for this slot". For another slot `At` is false only if Keccak-256
gives some address two different keys under the two slots, and for a slot that is not known
that is a fact about Keccak-256 that has no proof. So the rule keeps the slot inside. -/
def At (code : ByteArray) (base : Nat) : Prop := Reads code base.toB256 ∧ Moves code base.toB256

theorem rule_iff_at {code : ByteArray} : ExactTransfer code ↔ ∃ base : Nat, At code base := by
  constructor
  · intro ⟨base, reads, moves⟩
    refine ⟨base.toNat, ?_⟩
    unfold At
    rw [toB256_toNat]
    exact ⟨reads, moves⟩
  · intro ⟨base, reads, moves⟩
    exact ⟨base.toB256, reads, moves⟩

/-! ## What a reader of `balanceOf` sees -/

/-- A call of `balanceOf` on the same code that succeeds. -/
structure Asked (code : ByteArray) (ask : Msg) (answer : Devm) : Prop where
  run : Nonempty (Exec 0 (initSevm ask) (initDevm ask) (.ok answer))
  image : ask.code = code
  fork : Covered ask.benv.stat.fork
  size : ask.data.length < 2 ^ 256
  selected : ask.data.take 4 = balanceOf

/-- The answer of `balanceOf` as a number. -/
theorem answer_eq {code : ByteArray} {base : B256} (reads : Reads code base) {ask : Msg}
    {answer : Devm} (asked : Asked code ask answer) :
    (Bytes.toB256 answer.output).toNat = before ask (slot base (account ask.data)) := by
  obtain ⟨run⟩ := asked.run
  rw [reads ask answer run asked.image asked.fork asked.size asked.selected,
    B256.toB256_toBytes]
  rfl

/-- **What the sender's balance reads after a transfer.** Ask `balanceOf` for the caller in
the state that the transfer left: for the same account, with the caller's word as the
transfer left it. The answer plus the amount is the word before the transfer, which is what
`balanceOf` answers in the state before. -/
theorem seen_sender {code : ByteArray} (base : B256) (reads : Reads code base)
    (moves : Moves code base) {msg : Msg} {post : Devm} (sent : Sent code msg post)
    (apart : sender base msg ≠ receiver base msg)
    {ask : Msg} {answer : Devm} (asked : Asked code ask answer)
    (who : account ask.data = msg.caller)
    (state : before ask (sender base msg) = after msg post (sender base msg)) :
    (Bytes.toB256 answer.output).toNat + amount msg.data = before msg (sender base msg) := by
  rw [answer_eq reads asked, who]
  show before ask (sender base msg) + _ = _
  rw [state]
  exact (((moves_iff.mp moves msg post sent).1).apart apart).1

/-- **What the recipient's balance reads after a transfer**, when it had room. -/
theorem seen_receiver {code : ByteArray} (base : B256) (reads : Reads code base)
    (moves : Moves code base) {msg : Msg} {post : Devm} (sent : Sent code msg post)
    (apart : sender base msg ≠ receiver base msg)
    (room : before msg (receiver base msg) + amount msg.data < 2 ^ 256)
    {ask : Msg} {answer : Devm} (asked : Asked code ask answer)
    (who : account ask.data = account msg.data)
    (state : before ask (receiver base msg) = after msg post (receiver base msg)) :
    (Bytes.toB256 answer.output).toNat = before msg (receiver base msg) + amount msg.data := by
  rw [answer_eq reads asked, who]
  show before ask (receiver base msg) = _
  rw [state]
  exact (((moves_iff.mp moves msg post sent).1).apart apart).2 room

end ExactTransfer

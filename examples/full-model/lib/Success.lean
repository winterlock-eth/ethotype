import Blanc.Lift.WalkKitSupport
import Blanc.Lift.InvWalkWorld
import Blanc.Lift.WalkInvKit

/-!
# Reading a successful execution off the lifted program

A rule about every successful execution of some bytes is proved on the lifted program: with
a checked certificate, the execution is a run of the first tree that ends the frame with
success (`run_of_exec`). The lemmas here take such a run apart.

* Steps that keep nothing about the machine state: `next_any`, `dest_any`, `branch_any`,
  `branchTo_any`, and `branch_rejects`, `branchTo_rejects` for a JUMPI whose target only
  reverts. They serve where a proof only needs to know which tree the run goes on in.
* `call_returns`: a call of an entry that cannot end the frame returns, and the run goes on
  after the call, from a state about which nothing is known.
* `pop_any`, `swap_any`: POP and SWAP on a stack about which nothing is known. That the
  instruction ran says what the stack held.
* `no_success`, `no_success_entry`: a tree in a set of entries without STOP, RETURN or
  SELFDESTRUCT that refers only to itself has no run that ends the frame with success.
* `size_not_short`: the test `CALLDATASIZE < 4` of a dispatcher, for calldata of four bytes or
  more that is shorter than 2^256 bytes.
* `caller_of_sub_branch`, `caller_of_sub_branchTo`: the comparison of the caller with a
  constant that solc writes for `msg.sender != address(constant)`.

For any code and any certificate.
-/

open Jaune Blanc Blanc.Lift

namespace Success

/-- With a checked certificate, an execution of a message's frame that ends without an error
is a run of the first tree of the lifted program, from the state the message gives, that ends
the frame with success. -/
theorem run_of_exec {code : ByteArray} {c : Cert} (fits : Cert.check code c = true) {msg : Msg}
    {post : Devm} (image : msg.code = code) (fork : CoveredFork msg.benv.stat.fork)
    (run : Exec 0 (initSevm msg) (initDevm msg) (.ok post)) :
    ∃ f, c.prog[0]? = some f ∧
      SFunc.RunCut c.prog (initSevm msg) [] (St (initDevm msg) [] .empty msg.gas) f
        (.done (.halted post)) := by
  obtain ⟨f, entry, big⟩ := lift_sound fits image fork run
  exact ⟨f, entry, SFunc.Run.cut big⟩

variable {fs : List SFunc} {sevm : Sevm} {C : List Nat} {D : Devm} {f g : SFunc} {r : Seg}

/-! ## Steps that keep nothing about the state -/

theorem next_any {n : Ninst} (run : SFunc.RunCut fs sevm C D (.next n f) r) :
    ∃ D', SFunc.RunCut fs sevm C D' f r := by
  cases run with
  | next _ rest => exact ⟨_, rest⟩

theorem dest_any (run : SFunc.RunCut fs sevm C D (.dest f) r) :
    ∃ D', SFunc.RunCut fs sevm C D' f r := by
  cases run with
  | dest _ rest => exact ⟨_, rest⟩

/-- A JUMPI inside one tree: the run goes on in one of the two arms. -/
theorem branch_any (run : SFunc.RunCut fs sevm C D (.branch f g) r) :
    (∃ D', SFunc.RunCut fs sevm C D' f r) ∨ (∃ D', SFunc.RunCut fs sevm C D' g r) := by
  cases run with
  | zero _ _ rest => exact .inl ⟨_, rest⟩
  | succ _ _ _ _ rest => exact .inr ⟨_, rest⟩

/-- A JUMPI to another entry, in a run that ends: the run goes on after it, or in the tree of
that entry. -/
theorem branchTo_any {k : Nat} {o : Outcome}
    (run : SFunc.RunCut fs sevm C D (.branchTo f k) (.done o)) :
    (∃ D', SFunc.RunCut fs sevm C D' f (.done o)) ∨
      (∃ g D', fs[k]? = some g ∧ SFunc.RunCut fs sevm C D' g (.done o)) := by
  cases run with
  | toZero _ _ rest => exact .inl ⟨_, rest⟩
  | toSucc _ _ _ _ entry _ rest => exact .inr ⟨_, _, entry, rest⟩

/-- A JUMPI to a tree of the same entry that only reverts: the run goes on after it. -/
theorem branch_rejects (rejects : g.noOk = true)
    (run : SFunc.RunCut fs sevm C D (.branch f g) r) : ∃ D', SFunc.RunCut fs sevm C D' f r := by
  rcases branch_any run with rest | ⟨_, rest⟩
  · exact rest
  · exact (SFunc.RunCutP.false_of_noOk rest rejects).elim

/-- A JUMPI to another entry whose tree only reverts: a run that ends goes on after it. -/
theorem branchTo_rejects {k : Nat} {o : Outcome} (entry : fs[k]? = some g)
    (rejects : g.noOk = true) (run : SFunc.RunCut fs sevm C D (.branchTo f k) (.done o)) :
    ∃ D', SFunc.RunCut fs sevm C D' f (.done o) := by
  rcases branchTo_any run with rest | ⟨target, _, entry', rest⟩
  · exact rest
  · rw [entry] at entry'
    cases entry'
    exact (SFunc.RunCutP.false_of_noOk rest rejects).elim

/-! ## Trees that cannot end the frame with success -/

/-- A tree without STOP, RETURN or SELFDESTRUCT that refers only to entries of a set of such
trees has no run that ends the frame with success. -/
theorem no_success {dead : List Nat} (closed : NoHaltSet fs dead = true)
    (quiet : f.noHalt = true) (inside : f.refs.all (· ∈ dead) = true) {post : Devm}
    (run : SFunc.RunCut fs sevm [] D f (.done (.halted post))) : False :=
  SFunc.RunP.not_halted closed quiet inside run.uncut rfl

/-- The same for the tree of an entry in the set. -/
theorem no_success_entry {dead : List Nat} (closed : NoHaltSet fs dead = true) {k : Nat}
    (member : k ∈ dead) (entry : fs[k]? = some g) {post : Devm}
    (run : SFunc.RunCut fs sevm [] D g (.done (.halted post))) : False := by
  have facts := (List.all_eq_true.mp closed) k member
  rw [entry] at facts
  simp only [Bool.and_eq_true] at facts
  exact no_success closed facts.1 facts.2 run

/-- A call of an entry that cannot end the frame returns: a run that ends the frame with
success goes on after the call. Nothing is known about the state it goes on from. -/
theorem call_returns {dead : List Nat} (closed : NoHaltSet fs dead = true) {k : Nat}
    (member : k ∈ dead) {post : Devm}
    (run : SFunc.RunCut fs sevm C D (.callNext k f) (.done (.halted post))) :
    ∃ D', SFunc.RunCut fs sevm C D' f (.done (.halted post)) := by
  cases run with
  | callHalt _ entry _ callee =>
      have facts := (List.all_eq_true.mp closed) k member
      rw [entry] at facts
      simp only [Bool.and_eq_true] at facts
      exact (SFunc.RunP.not_halted closed facts.1 facts.2 callee rfl).elim
  | callRet _ _ _ _ rest => exact ⟨_, rest⟩

/-! ## POP and SWAP on an unknown stack -/

/-- POP from any state. The state after it is the state before it with some stack and some
gas. -/
theorem pop_any (run : SFunc.RunCut fs sevm C D (.next (.reg .pop) f) r) :
    ∃ S G, SFunc.RunCut fs sevm C (St D S D.memory G) f r := by
  rw [St.self' D] at run
  obtain ⟨d, step, rest⟩ := ric_next run
  obtain ⟨x, popped⟩ := of_run_pop step
  have shape := St.of_stackRel popped
  generalize d.stack = S, d.gasLeft = G at shape
  subst shape
  exact ⟨S, G, rest⟩

/-- SWAP on a stack whose depth is not known: that it ran says the stack was deep enough. -/
theorem swap_any {b : Devm} {S : List B256} {M : Mem} {G : Nat} {n : Fin 16}
    (run : SFunc.RunCut fs sevm C (St b S M G) (.next (.reg (.swap n)) f) r) :
    ∃ S' G', Jaune.List.swap S n.val = some S' ∧ SFunc.RunCut fs sevm C (St b S' M G') f r := by
  obtain ⟨d, step, rest⟩ := ric_next run
  have swapped := of_run_swap step
  simp only [St.stack] at swapped
  generalize d.stack = S' at swapped
  obtain ⟨G', rfl⟩ := ri_swap swapped step
  exact ⟨_, _, swapped, rest⟩

/-! ## The size test of a dispatcher -/

/-- `CALLDATASIZE < 4` is false for calldata of four bytes or more. The bound is needed: the
model's CALLDATASIZE wraps at 2^256. -/
theorem size_not_lt {n : Nat} (bound : n < 2 ^ 256) (four : 4 ≤ n) :
    B256.ltCheck n.toB256 (Bytes.toB256 [0x04]) = 0 := by
  have notLess : ¬ n.toB256 < Bytes.toB256 [0x04] := by
    rw [B256.lt_iff_toNat_lt_toNat, B256.toNat_toB256_of_lt bound,
      show (Bytes.toB256 [0x04]).toNat = 4 from by decide]
    omega
  simp only [B256.ltCheck, notLess, ↓reduceIte]

/-- The same after ISZERO, as solc writes the test when it compiles through Yul: the word that
the JUMPI reads is not zero, so the run goes to the comparisons. -/
theorem size_not_short {n : Nat} (bound : n < 2 ^ 256) (four : 4 ≤ n) :
    B256.eqCheck (B256.ltCheck n.toB256 (Bytes.toB256 [0x04])) 0 ≠ 0 := by
  rw [size_not_lt bound four]
  decide

/-! ## The comparison of the caller -/

/-- A word that leaves zero when another is subtracted from it is that other word. -/
theorem eq_of_sub_eq_zero {x y : B256} (zero : x - y = 0) : x = y := by
  have cancel := B256.sub_add_cancel (x := x) (y := y)
  rw [zero, B256.add_comm, B256.add_zero] at cancel
  exact cancel.symm

/-- An address whose word is `word` is the address of that word. -/
theorem adr_of_word {caller : Adr} {word : B256} (same : caller.toB256 = word) :
    caller = word.toAdr := by
  rw [← toAdr_toB256 caller, same]

variable {post : Devm}

/-- `PUSH mask, PUSH c, AND, CALLER, SUB, PUSH d, JUMPI`, where the JUMPI goes to a tree of the
same entry that only reverts. A run that ends the frame with success did not jump, so the
caller's word is `c AND mask`. From any state. -/
theorem caller_of_sub_branch {mask c d : Bytes} {lm lc ld} (rejects : g.noOk = true)
    (run : SFunc.RunCut fs sevm C D
      (.next (.push mask lm) (.next (.push c lc) (.next (.reg .and) (.next (.reg .caller)
        (.next (.reg .sub) (.next (.push d ld) (.branch f g)))))))
      (.done (.halted post))) :
    sevm.caller.toB256 = c.toB256 &&& mask.toB256 := by
  rw [St.self' D] at run
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_push step
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_push step
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_and step
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_caller step
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_sub step
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_push step
  rcases ric_branch run with ⟨zero, -⟩ | ⟨-, _, run⟩
  · exact eq_of_sub_eq_zero zero
  · exact (SFunc.RunCutP.false_of_noOk run rejects).elim

/-- `PUSH mask, PUSH c, AND, SWAP1, DUP2, CALLER, SUB, PUSH d, JUMPI`, where the JUMPI goes to
another entry whose tree only reverts. The same conclusion, from any state. -/
theorem caller_of_sub_branchTo {mask c d : Bytes} {lm lc ld} {k : Nat} (entry : fs[k]? = some g)
    (rejects : g.noOk = true)
    (run : SFunc.RunCut fs sevm C D
      (.next (.push mask lm) (.next (.push c lc) (.next (.reg .and) (.next (.reg (.swap 0))
        (.next (.reg (.dup 1)) (.next (.reg .caller) (.next (.reg .sub) (.next (.push d ld)
          (.branchTo f k)))))))))
      (.done (.halted post))) :
    sevm.caller.toB256 = c.toB256 &&& mask.toB256 := by
  rw [St.self' D] at run
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_push step
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_push step
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_and step
  obtain ⟨S', G', swapped, run⟩ := swap_any run
  rcases hS : D.stack with _ | ⟨a, S⟩
  · rw [hS] at swapped
    simp [Jaune.List.swap] at swapped
  rw [hS] at swapped
  obtain rfl : a :: (c.toB256 &&& mask.toB256) :: S = S' := by
    simpa [Jaune.List.swap] using swapped
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_dup (w := c.toB256 &&& mask.toB256) rfl step
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_caller step
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_sub step
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_push step
  cases run with
  | toZero _ pop _ => exact eq_of_sub_eq_zero (St.of_pop2 pop).2.1
  | toSucc _ _ _ _ entry' _ rest =>
      rw [entry] at entry'
      cases entry'
      exact (SFunc.RunCutP.false_of_noOk rest rejects).elim

#print axioms run_of_exec
#print axioms branchTo_any
#print axioms branchTo_rejects
#print axioms no_success_entry
#print axioms call_returns
#print axioms pop_any
#print axioms swap_any
#print axioms size_not_short
#print axioms caller_of_sub_branch
#print axioms caller_of_sub_branchTo

end Success

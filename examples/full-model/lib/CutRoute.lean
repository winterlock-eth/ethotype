import lib.Route
import Blanc.Lift.InvWalkDispatch
import Blanc.Lift.InvWalkWorld

/-!
# The route of a selector through a run that succeeds

`lib/Route.lean` follows a selector through the comparisons of a dispatcher for a walk that
reaches a call instruction. This module does the same for a run of the lifted program that
ends: `SFunc.RunCut … (.done o)`. A successful execution of the bytes gives such a run.

For any code and any certificate. Blanc at the revision in use has the comparison walk for
`Reach` only.
-/

open Jaune Blanc Blanc.Lift

namespace Selector

variable {fs : List SFunc} {sevm : Sevm} {C : List Nat} {b : Devm} {S : List B256} {M : Mem}
  {G : Nat} {o : Outcome}

/-- One comparison `DUP1 PUSH4 c EQ PUSH2 d JUMPI` of a run that ends, either way: the run
goes on in the tree after it, or the selector word is `c` and the run goes on at the entry
the comparison names. The selector word stays on top of the stack. -/
theorem run_cmp_eq {σ : B256} {c0 c1 c2 c3 d0 d1 : UInt8} {l1 l2} {f : SFunc} {j : Nat}
    (run : SFunc.RunCut fs sevm C (St b (σ :: S) M G)
      (.next (.reg (.dup 0)) (.next (.push [c0, c1, c2, c3] l1)
      (.next (.reg .eq) (.next (.push [d0, d1] l2) (.branchTo f j))))) (.done o)) :
    (B256.eqCheck (Bytes.toB256 [c0, c1, c2, c3]) σ = 0 ∧
        ∃ G', SFunc.RunCut fs sevm C (St b (σ :: S) M G') f (.done o)) ∨
      (B256.eqCheck (Bytes.toB256 [c0, c1, c2, c3]) σ ≠ 0 ∧
        ∃ g G', fs[j]? = some g ∧ SFunc.RunCut fs sevm C (St b (σ :: S) M G') g (.done o)) := by
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_dup rfl step
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_push step
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_eq step
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_push step
  cases run with
  | toZero _ pop rest =>
      obtain ⟨-, zero, same⟩ := St.of_pop2 pop
      exact .inl ⟨zero, _, same ▸ rest⟩
  | toSucc _ w nonzero _ entry pop rest =>
      obtain ⟨-, word, same⟩ := St.of_pop2 pop
      exact .inr ⟨word ▸ nonzero, _, _, entry, same ▸ rest⟩

/-- A run that ends, started at the comparisons with the selector word on top of the stack,
goes on at the first tree that is no comparison, when no constant equals the word. -/
theorem run_selWalk_inr {σ : B256} {f t : SFunc} (walk : f.selWalk σ = .inr t)
    (run : SFunc.RunCut fs sevm C (St b (σ :: S) M G) f (.done o)) :
    ∃ G', SFunc.RunCut fs sevm C (St b (σ :: S) M G') t (.done o) := by
  fun_induction SFunc.selWalk σ f generalizing G with
  | case1 f ih =>
      obtain ⟨G', rest⟩ := ric_dest run
      exact ih walk rest
  | case2 c0 c1 c2 c3 _ _ _ _ f g below ih =>
      obtain ⟨G', rest⟩ := ric_cmp_gt run
      rw [ite_eq_left below] at rest
      exact ih walk rest
  | case3 c0 c1 c2 c3 _ _ _ _ f g above ih =>
      obtain ⟨G', rest⟩ := ric_cmp_gt run
      rw [ite_eq_right above] at rest
      exact ih walk rest
  | case4 c0 c1 c2 c3 _ _ _ _ f j differs ih =>
      rcases run_cmp_eq run with ⟨-, G', rest⟩ | ⟨equal, -⟩
      · exact ih walk rest
      · exact absurd differs equal
  | case5 => cases walk
  | case6 => cases walk; exact ⟨_, run⟩

/-- A run that ends, started at the comparisons with the selector word on top of the stack,
goes on at the entry of the constant that equals the word. -/
theorem run_selWalk_inl {σ c : B256} {f : SFunc} {j : Nat} (walk : f.selWalk σ = .inl (c, j))
    (run : SFunc.RunCut fs sevm C (St b (σ :: S) M G) f (.done o)) :
    σ = c ∧ ∃ g G', fs[j]? = some g ∧
      SFunc.RunCut fs sevm C (St b (σ :: S) M G') g (.done o) := by
  fun_induction SFunc.selWalk σ f generalizing G with
  | case1 f ih =>
      obtain ⟨G', rest⟩ := ric_dest run
      exact ih walk rest
  | case2 c0 c1 c2 c3 _ _ _ _ f g below ih =>
      obtain ⟨G', rest⟩ := ric_cmp_gt run
      rw [ite_eq_left below] at rest
      exact ih walk rest
  | case3 c0 c1 c2 c3 _ _ _ _ f g above ih =>
      obtain ⟨G', rest⟩ := ric_cmp_gt run
      rw [ite_eq_right above] at rest
      exact ih walk rest
  | case4 c0 c1 c2 c3 _ _ _ _ f j differs ih =>
      rcases run_cmp_eq run with ⟨-, G', rest⟩ | ⟨equal, -⟩
      · exact ih walk rest
      · exact absurd differs equal
  | case5 c0 c1 c2 c3 _ _ _ _ f j equal =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inl.inj walk)
      rcases run_cmp_eq run with ⟨differs, -⟩ | ⟨nonzero, rest⟩
      · exact absurd differs equal
      · exact ⟨(B256.eq_of_eqCheck_ne_zero nonzero).symm, rest⟩
  | case6 => cases walk

/-- A run that ends, started at the comparisons with the selector word on top of the stack,
goes on at the entry that the comparisons send the word to. -/
theorem run_of_route {σ : B256} {f : SFunc} {goto : B256 × Nat} (sent : route σ f = some goto)
    (run : SFunc.RunCut fs sevm C (St b (σ :: S) M G) f (.done o)) :
    ∃ g G', fs[goto.2]? = some g ∧ SFunc.RunCut fs sevm C (St b (σ :: S) M G') g (.done o) :=
  (run_selWalk_inl (c := goto.1) (j := goto.2) (selWalk_of_route sent) run).2

/-- When the comparisons send the selector word to an entry of a set of entries that hold no
STOP, RETURN or SELFDESTRUCT and refer only to each other, no run from the comparisons ends
the frame with success. -/
theorem no_success_after_route {σ : B256} {f : SFunc} {goto : B256 × Nat}
    (sent : route σ f = some goto) {dead : List Nat} (closed : NoHaltSet fs dead = true)
    (member : goto.2 ∈ dead) {post : Devm}
    (run : SFunc.RunCut fs sevm [] (St b (σ :: S) M G) f (.done (.halted post))) : False := by
  obtain ⟨g, G', entry, rest⟩ := run_of_route sent run
  have facts := (List.all_eq_true.mp closed) goto.2 member
  rw [entry] at facts
  simp only [Bool.and_eq_true] at facts
  exact SFunc.RunP.not_halted closed facts.1 facts.2 rest.uncut rfl

#print axioms run_of_route
#print axioms run_selWalk_inr
#print axioms no_success_after_route

end Selector

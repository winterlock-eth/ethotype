import Blanc.Lift.SelectorRoute

/-!
# Where a dispatcher sends a selector

Blanc's `SFunc.selWalk σ f` follows the comparisons of a solc dispatcher `f` for the selector
word `σ`: `DUP1 PUSH4 c EQ PUSH2 d JUMPI` and, in a binary search, `DUP1 PUSH4 c GT PUSH2 d
JUMPI`. For a given `σ` Lean's kernel computes where the walk ends.

This file adds what a proof about one selector needs: a form of the walk that `decide` can
check, and the conclusion that no call instruction is reached when the walk ends at a
wrapper from which no call instruction can be reached.

Nothing here mentions a contract.
-/

open Jaune Blanc Blanc.Lift

namespace Selector

/-- A tree after its first `k` plain instructions. A dispatcher's comparisons start after
the instructions that compute the selector word. -/
def afterNexts : Nat → SFunc → SFunc
  | k + 1, .next _ f => afterNexts k f
  | _, f => f

/-- Where the comparisons of `f` send the selector word `σ`: the constant that equals it and
the entry of its wrapper. `none` when no constant equals it. -/
def route (σ : B256) (f : SFunc) : Option (B256 × Nat) :=
  match f.selWalk σ with
  | .inl goto => some goto
  | .inr _ => none

theorem selWalk_of_route {σ : B256} {f : SFunc} {goto : B256 × Nat}
    (h : route σ f = some goto) : f.selWalk σ = .inl goto := by
  unfold route at h
  split at h
  · rename_i found walk
    rw [walk, Option.some.inj h]
  · cases h

variable {P : Sevm → Devm → Ninst → Devm → Prop} {fs : List SFunc} {sevm : Sevm}

/-- A walk of the lifted program that starts at the comparisons with `σ` on top of the stack
reaches no call instruction, when the comparisons send `σ` to an entry of a set of entries
that holds no call instruction and refers only to itself, and the pending continuations
stay within that set. -/
theorem no_call_after_route (hP : ∀ {s d n d'}, P s d n d' → Ninst.Run s d n d')
    {σ c : B256} {f : SFunc} {j : Nat} {E : List Nat} (sent : route σ f = some (c, j))
    (closed : ExecFreeSet fs E = true) (member : j ∈ E) {b : Devm} {S : List B256} {M : Mem}
    {G : Nat} {K : List SFunc} {T : Conf}
    (run : Reach P fs sevm ⟨St b (σ :: S) M G, f, K⟩ T) (target : AtExec T)
    (pending : ∀ s ∈ K, s.execFreeIn E = true) : False := by
  obtain ⟨-, g, G', entry, rest⟩ := Reach.selWalk_inl hP (selWalk_of_route sent) run target
  exact Reach.false_of_execFree closed rest target (ExecFreeSet.lookup closed member entry)
    pending

#print axioms no_call_after_route

end Selector

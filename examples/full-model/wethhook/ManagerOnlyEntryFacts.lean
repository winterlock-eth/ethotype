import wethhook.Lifted
import lib.Route
import rules.ManagerOnlyEntry
import Blanc.Lift.InvWalkWorld
import Blanc.Lift.WalkInvKit

/-!
# What is checked of the plan for manager-only-entry on WETHHook

`ManagerOnlyEntryMainnet Wethhook.code` is not proved. This module holds the facts that the
plan in the README rests on, each decided or proved through Lean's kernel:

* where the dispatcher's comparisons send the ten selectors;
* that eight of the ten callbacks cannot end without an error, for any caller;
* that the trees a wrong caller is sent to cannot end without an error;
* that for `beforeInitialize` and `beforeSwap`, the two callbacks that can succeed, every
  successful run from the place where the arguments are decoded has the pool manager of
  Ethereum mainnet as caller.

What is missing for the theorem is the walk from the first instruction to those places.
-/

open Jaune Blanc Blanc.Lift

namespace Wethhook

open PccWethhook

/-! ## Where the comparisons send the selectors

The dispatcher first compares the selector with `0bc6bffc`, with a DUP2 that the comparisons
after it do not have. Then come fourteen comparisons of the form `DUP1 PUSH4 c EQ PUSH2 d
JUMPI` and a last one with `PUSH4 e1b4af69 SUB`. -/

/-- The dispatcher after its first comparison and the POP that follows it. -/
abbrev comparisons : SFunc := Selector.afterNexts 1 t_0030_c0

/-- The first comparison matches none of the ten callbacks. -/
theorem first_comparison : ∀ selector ∈ ManagerOnlyEntry.callbacks,
    B256.eqCheck (Bytes.toB256 [0x0b, 0xc6, 0xbf, 0xfc]) (Bytes.toB256 selector) = 0 := by
  decide +kernel

theorem route_beforeInitialize :
    Selector.route (Bytes.toB256 ManagerOnlyEntry.beforeInitialize) comparisons =
      some (Bytes.toB256 ManagerOnlyEntry.beforeInitialize, 53) := by decide +kernel

theorem route_afterInitialize :
    Selector.route (Bytes.toB256 ManagerOnlyEntry.afterInitialize) comparisons =
      some (Bytes.toB256 ManagerOnlyEntry.afterInitialize, 47) := by decide +kernel

theorem route_beforeAddLiquidity :
    Selector.route (Bytes.toB256 ManagerOnlyEntry.beforeAddLiquidity) comparisons =
      some (Bytes.toB256 ManagerOnlyEntry.beforeAddLiquidity, 43) := by decide +kernel

theorem route_afterAddLiquidity :
    Selector.route (Bytes.toB256 ManagerOnlyEntry.afterAddLiquidity) comparisons =
      some (Bytes.toB256 ManagerOnlyEntry.afterAddLiquidity, 6) := by decide +kernel

theorem route_beforeRemoveLiquidity :
    Selector.route (Bytes.toB256 ManagerOnlyEntry.beforeRemoveLiquidity) comparisons =
      some (Bytes.toB256 ManagerOnlyEntry.beforeRemoveLiquidity, 42) := by decide +kernel

theorem route_afterRemoveLiquidity :
    Selector.route (Bytes.toB256 ManagerOnlyEntry.afterRemoveLiquidity) comparisons =
      some (Bytes.toB256 ManagerOnlyEntry.afterRemoveLiquidity, 6) := by decide +kernel

theorem route_beforeSwap :
    Selector.route (Bytes.toB256 ManagerOnlyEntry.beforeSwap) comparisons =
      some (Bytes.toB256 ManagerOnlyEntry.beforeSwap, 45) := by decide +kernel

theorem route_afterSwap :
    Selector.route (Bytes.toB256 ManagerOnlyEntry.afterSwap) comparisons =
      some (Bytes.toB256 ManagerOnlyEntry.afterSwap, 48) := by decide +kernel

theorem route_beforeDonate :
    Selector.route (Bytes.toB256 ManagerOnlyEntry.beforeDonate) comparisons =
      some (Bytes.toB256 ManagerOnlyEntry.beforeDonate, 49) := by decide +kernel

/-- `afterDonate` matches no comparison with EQ. Its walk ends at the tree that subtracts
`e1b4af69`, and the difference is zero, so the run falls through into the body. -/
theorem route_afterDonate :
    comparisons.selWalk (Bytes.toB256 ManagerOnlyEntry.afterDonate) = .inr t_00cb_c0 ∧
      Bytes.toB256 ManagerOnlyEntry.afterDonate - Bytes.toB256 [0xe1, 0xb4, 0xaf, 0x69] = 0 :=
  ⟨rfl, by decide +kernel⟩

/-! ## Eight callbacks cannot end without an error

Each set holds the entry of a wrapper and every entry it refers to. No tree in it ends with
STOP, RETURN or SELFDESTRUCT. Blanc's `SFunc.RunP.not_halted` turns such a fact into: no run
from the entry halts. -/

/-- `afterAddLiquidity` and `afterRemoveLiquidity`, entry 6. -/
theorem afterLiquidity_dead : NoHaltSet cert.prog [6, 3, 33, 2, 27] = true := by decide +kernel

/-- `beforeRemoveLiquidity`, entry 42. -/
theorem beforeRemoveLiquidity_dead : NoHaltSet cert.prog [42, 25, 18, 27] = true := by
  decide +kernel

/-- `beforeAddLiquidity`, entry 43. -/
theorem beforeAddLiquidity_dead : NoHaltSet cert.prog [43, 25, 18, 27] = true := by
  decide +kernel

/-- `afterInitialize`, entry 47. -/
theorem afterInitialize_dead : NoHaltSet cert.prog [47, 3, 26, 28, 2] = true := by decide +kernel

/-- `afterSwap`, entry 48. -/
theorem afterSwap_dead : NoHaltSet cert.prog [48, 3, 26, 5, 27, 2] = true := by decide +kernel

/-- `beforeDonate`, entry 49. -/
theorem beforeDonate_dead : NoHaltSet cert.prog [49, 3, 29, 2, 27] = true := by decide +kernel

/-- `afterDonate`, whose body is a tree of the dispatcher itself. -/
theorem afterDonate_dead : t_00d5_c0.noHalt = true ∧
    t_00d5_c0.refs.all (· ∈ [3, 29, 2, 27]) = true ∧ NoHaltSet cert.prog [3, 29, 2, 27] = true := by
  decide +kernel

/-- The decoders that `beforeInitialize` and `beforeSwap` call before they compare the caller
return or revert. They do not end the frame with success. -/
theorem decoders_dead : NoHaltSet cert.prog [26, 27, 28] = true := by decide +kernel

/-! ## Where a wrong caller is sent -/

/-- The three trees that answer `NotPoolManager()` and the two that answer malformed
calldata end with REVERT on every path. -/
theorem rejections : t_03ff_c53.noOk = true ∧ t_014d_c2.noOk = true ∧ t_0ec0_c18.noOk = true ∧
    t_0172_c3.noOk = true ∧ t_0cb9_c45.noOk = true := by decide +kernel

/-! ## The comparison of the caller -/

/-- A word that leaves zero when another is subtracted from it is that other word. -/
theorem eq_of_sub_eq_zero {x y : B256} (zero : x - y = 0) : x = y := by
  have cancel := B256.sub_add_cancel (x := x) (y := y)
  rw [zero, B256.add_comm, B256.add_zero] at cancel
  exact cancel.symm

/-- The constant that the code compares with the caller. -/
abbrev managerWord : B256 :=
  Bytes.toB256 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 68, 76, 93, 199, 92, 179, 88,
      56, 13, 46, 61, 224, 138, 144] &&&
    Bytes.toB256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255]

/-- A caller whose word is that constant is the pool manager of Ethereum mainnet. -/
theorem manager_of_word {caller : Adr} (same : caller.toB256 - managerWord = 0) :
    caller.toNat = ManagerOnlyEntry.mainnetManager := by
  have word : caller = managerWord.toAdr := by
    rw [← toAdr_toB256 caller]
    exact congrArg B256.toAdr (eq_of_sub_eq_zero same)
  rw [word]
  decide +kernel

variable {sevm : Sevm} {post : Devm}

/-- `beforeInitialize`: a run of the lifted program from the place where its decoders have
returned, from any machine state, that ends the frame with success has the manager as
caller. The tree is `JUMPDEST POP PUSH20 ff…ff PUSH32 manager AND CALLER SUB PUSH2 03ff
JUMPI`. -/
theorem check_beforeInitialize {C : List Nat} {D : Devm}
    (run : SFunc.RunCut cert.prog sevm C D t_01e0_c53 (.done (.halted post))) :
    sevm.caller.toNat = ManagerOnlyEntry.mainnetManager := by
  rw [St.self' D] at run
  obtain ⟨G, run⟩ := ric_dest run
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨x, popped⟩ := of_run_pop step
  have shape := St.of_stackRel popped
  generalize d.stack = S, d.gasLeft = G1 at shape
  subst shape
  clear step popped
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
  · exact manager_of_word zero
  · exact (SFunc.RunCutP.false_of_noOk run rejections.1).elim

/-- `beforeSwap`, the one callback that does work: the same from the place where its decoders
have returned. The tree is `JUMPDEST POP POP PUSH20 ff…ff PUSH32 manager AND SWAP1 DUP2 CALLER
SUB PUSH2 0ec0 JUMPI`. -/
theorem check_beforeSwap {D : Devm}
    (run : SFunc.RunCut cert.prog sevm [] D t_0a16_c45 (.done (.halted post))) :
    sevm.caller.toNat = ManagerOnlyEntry.mainnetManager := by
  rw [St.self' D] at run
  obtain ⟨G, run⟩ := ric_dest run
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨x, popped⟩ := of_run_pop step
  have shape := St.of_stackRel popped
  generalize d.stack = S, d.gasLeft = G1 at shape
  subst shape
  clear step popped
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨x, popped⟩ := of_run_pop step
  have shape := St.of_stackRel popped
  generalize d.stack = S, d.gasLeft = G1 at shape
  subst shape
  clear step popped
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_push step
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_push step
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_and step
  obtain ⟨d, step, run⟩ := ric_next run
  rcases S with _ | ⟨a, S⟩
  · have none := of_run_swap step
    simp [St.stack, Jaune.List.swap] at none
  obtain ⟨_, rfl⟩ := ri_swap (S' := a :: _ :: S) rfl step
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_dup (w := _) rfl step
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_caller step
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_sub step
  obtain ⟨d, step, run⟩ := ric_next run
  obtain ⟨_, rfl⟩ := ri_push step
  rcases ric_branchTo (g := t_0ec0_c18) (by simp) rfl run with ⟨zero, -⟩ | ⟨-, _, run⟩
  · exact manager_of_word zero
  · exact (SFunc.RunCutP.false_of_noOk run rejections.2.2.1).elim

#print axioms first_comparison
#print axioms route_beforeSwap
#print axioms route_afterDonate
#print axioms afterSwap_dead
#print axioms afterDonate_dead
#print axioms decoders_dead
#print axioms rejections
#print axioms check_beforeInitialize
#print axioms check_beforeSwap

end Wethhook

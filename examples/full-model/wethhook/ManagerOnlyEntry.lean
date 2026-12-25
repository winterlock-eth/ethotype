import wethhook.ManagerOnlyEntryFacts
import lib.Selector
import lib.CutRoute
import lib.Success

/-!
# WETHHook satisfies manager-only-entry

`Wethhook.manager_only_entry : ManagerOnlyEntryMainnet Wethhook.code`, for the 6,257 bytes in
`wethhook/Code.lean`: every successful call of one of the ten callbacks of `IHooks` has
`0x000000000004444c5dc75cB358380D2e3dE08A90` as caller.

The certificate in `wethhook/Cert.lean` gives the bytes as 54 trees. Lean's kernel has checked
it. A successful execution is a run of the first tree, the dispatcher, that ends the frame
with success (`Success.run_of_exec`). The proof takes that run apart:

1. Ten instructions up to the branch on the calldata size. Selected calldata has four bytes
   or more and, by the bound of the rule, fewer than 2^256, so the run goes to the selector.
2. Thirteen instructions that compute the selector word and compare it with `0bc6bffc`,
   which is none of the ten selectors, and a POP.
3. The comparisons. They send nine of the ten selectors to the entry of a wrapper, and
   `afterDonate` to a tree of the dispatcher itself.
4. Eight callbacks end there: the trees they are sent to hold no STOP, RETURN or
   SELFDESTRUCT and refer only to trees that hold none. No run from them ends the frame with
   success, so the rule asks nothing of their caller.
5. `beforeInitialize` and `beforeSwap` can succeed. Their wrappers check the value and the
   size of the calldata and call decoders. Every side branch reverts and every decoder
   returns or reverts, so the run reaches the comparison of the caller, and there
   `check_beforeInitialize` and `check_beforeSwap` of `wethhook/ManagerOnlyEntryFacts.lean`
   give the caller.

The proof does not look at what `beforeSwap` does after the comparison.
-/

open Jaune Blanc Blanc.Lift

namespace Wethhook

open PccWethhook

variable {sevm : Sevm} {post : Devm}

/-! ## The two wrappers that can succeed -/

/-- `beforeInitialize`, entry 53: a run from its wrapper that ends the frame with success has
the manager as caller. From any state. -/
theorem beforeInitialize_wrapper {D : Devm}
    (run : SFunc.RunCut cert.prog sevm [] D t_0175_c53 (.done (.halted post))) :
    sevm.caller.toNat = ManagerOnlyEntry.mainnetManager := by
  -- JUMPDEST, POP, CALLVALUE, PUSH2 0172, JUMPI: a call with value reverts
  obtain ⟨D, run⟩ := Success.dest_any run
  wskip 3 at run
  obtain ⟨D, run⟩ := Success.branchTo_rejects (g := t_0172_c3) rfl rejections.2.2.2.1 run
  -- PUSH1 e0, PUSH32 ff…fc, CALLDATASIZE, ADD, SLT, PUSH2 0172, JUMPI: too few arguments revert
  wskip 6 at run
  obtain ⟨D, run⟩ := Success.branchTo_rejects (g := t_0172_c3) rfl rejections.2.2.2.1 run
  -- PUSH2 01ad, PUSH2 10b2, JUMP: the decoder of an address, entry 26
  wskip 2 at run
  obtain ⟨D, run⟩ := Success.call_returns decoders_dead (by decide) run
  -- JUMPDEST, POP, PUSH1 a0, PUSH32 ff…dc, CALLDATASIZE, ADD, SLT, PUSH2 0172, JUMPI
  obtain ⟨D, run⟩ := Success.dest_any run
  wskip 7 at run
  obtain ⟨D, run⟩ := Success.branchTo_rejects (g := t_0172_c3) rfl rejections.2.2.2.1 run
  -- PUSH2 01e0, PUSH2 129f, JUMP: the decoder of the pool key, entry 28
  wskip 2 at run
  obtain ⟨D, run⟩ := Success.call_returns decoders_dead (by decide) run
  exact check_beforeInitialize run

/-- `beforeSwap`, entry 45: a run from its wrapper that ends the frame with success has the
manager as caller. From any state. -/
theorem beforeSwap_wrapper {D : Devm}
    (run : SFunc.RunCut cert.prog sevm [] D t_0967_c45 (.done (.halted post))) :
    sevm.caller.toNat = ManagerOnlyEntry.mainnetManager := by
  -- JUMPDEST, POP, CALLVALUE, PUSH2 0cb9, JUMPI: a call with value reverts
  obtain ⟨D, run⟩ := Success.dest_any run
  wskip 3 at run
  obtain ⟨D, run⟩ := Success.branch_rejects rejections.2.2.2.2 run
  -- PUSH2 0140, PUSH32 ff…fc, CALLDATASIZE, ADD, SLT, PUSH2 0cb9, JUMPI
  wskip 6 at run
  obtain ⟨D, run⟩ := Success.branch_rejects rejections.2.2.2.2 run
  -- PUSH2 09a0, PUSH2 10b2, JUMP: the decoder of an address, entry 26
  wskip 2 at run
  obtain ⟨D, run⟩ := Success.call_returns decoders_dead (by decide) run
  -- JUMPDEST, POP, PUSH1 a0, PUSH32 ff…dc, CALLDATASIZE, ADD, SLT, PUSH2 0cb9, JUMPI
  obtain ⟨D, run⟩ := Success.dest_any run
  wskip 7 at run
  obtain ⟨D, run⟩ := Success.branch_rejects rejections.2.2.2.2 run
  -- PUSH1 60, PUSH32 ff…3c, CALLDATASIZE, ADD, SLT, PUSH2 0cb9, JUMPI
  wskip 6 at run
  obtain ⟨D, run⟩ := Success.branch_rejects rejections.2.2.2.2 run
  -- PUSH2 0124, CALLDATALOAD, PUSH8 ff…ff, DUP2, GT, PUSH2 0cb9, JUMPI
  wskip 6 at run
  obtain ⟨D, run⟩ := Success.branch_rejects rejections.2.2.2.2 run
  -- PUSH2 0a16, SWAP1, CALLDATASIZE, SWAP1, PUSH1 04, ADD, PUSH2 10d5, JUMP: the decoder of
  -- the hook data, entry 27
  wskip 7 at run
  obtain ⟨D, run⟩ := Success.call_returns decoders_dead (by decide) run
  exact check_beforeSwap run

/-! ## The walk through the dispatcher -/

/-- `afterDonate` is the last comparison of the dispatcher, written with SUB: the constant
minus the selector word is zero. -/
theorem afterDonate_sub :
    Bytes.toB256 [0xe1, 0xb4, 0xaf, 0x69] - Bytes.toB256 ManagerOnlyEntry.afterDonate = 0 := by
  decide +kernel

/-- A run of the first tree that ends the frame with success, on calldata that begins with one
of the ten selectors, reaches the comparisons with that selector on top of the stack. -/
theorem at_comparisons {msg : Msg} {a b c d : UInt8} (size : msg.data.length < 2 ^ 256)
    (take : msg.data.take 4 = [a, b, c, d]) (member : [a, b, c, d] ∈ ManagerOnlyEntry.callbacks)
    (run : SFunc.RunCut cert.prog (initSevm msg) [] (St (initDevm msg) [] .empty msg.gas)
      t_0000_c0 (.done (.halted post))) :
    ∃ S M G, SFunc.RunCut cert.prog (initSevm msg) []
      (St (initDevm msg) (Bytes.toB256 [a, b, c, d] :: S) M G) comparisons
      (.done (.halted post)) := by
  have four : 4 ≤ msg.data.length := by
    have length := congrArg List.length take
    simp only [List.length_take, List.length_cons, List.length_nil] at length
    omega
  -- PUSH1 80, DUP1, PUSH1 40, MSTORE, PUSH1 04, CALLDATASIZE, LT, ISZERO, PUSH2 001c, JUMPI
  winv 9 at run
  rcases ric_branch run with ⟨short, -⟩ | ⟨-, _, run⟩
  · exact absurd short (Success.size_not_short size four)
  -- JUMPDEST, PUSH0, SWAP1, PUSH0, CALLDATALOAD, PUSH1 e0, SHR, SWAP1, DUP2,
  -- PUSH4 0bc6bffc, EQ, PUSH2 1046, JUMPI
  winv 12 at run
  have word := Selector.word_shr (s := initSevm msg) take
  rw [show (Bytes.toB256 [0xe0]).toNat = 224 from by decide,
    show Sevm.dataWord (initSevm msg) (Bytes.toB256 []) = Sevm.dataWord (initSevm msg) 0 from rfl,
    word] at run
  rcases ric_branch run with ⟨-, _, run⟩ | ⟨equal, -⟩
  · -- POP
    winv 1 at run
    exact ⟨_, _, _, run⟩
  · exact absurd (first_comparison [a, b, c, d] member) equal

/-- The entries of the two wrappers that can succeed, and of the tree for short calldata. -/
theorem entries : cert.prog[53]? = some t_0175_c53 ∧ cert.prog[45]? = some t_0967_c45 ∧
    cert.prog[1]? = some t_000f_c1 :=
  ⟨rfl, rfl, rfl⟩

section Cases

variable {msg : Msg} {a b c d : UInt8} (size : msg.data.length < 2 ^ 256)
  (take : msg.data.take 4 = [a, b, c, d]) (member : [a, b, c, d] ∈ ManagerOnlyEntry.callbacks)
  (run : SFunc.RunCut cert.prog (initSevm msg) [] (St (initDevm msg) [] .empty msg.gas)
    t_0000_c0 (.done (.halted post)))

include size take member run

/-- There is no successful run for a callback that the comparisons send to an entry of a set
of entries that hold no STOP, RETURN or SELFDESTRUCT and refer only to each other. -/
theorem never_succeeds {j : Nat} {dead : List Nat}
    (sent : Selector.route (Bytes.toB256 [a, b, c, d]) comparisons =
      some (Bytes.toB256 [a, b, c, d], j))
    (closed : NoHaltSet cert.prog dead = true) (inside : j ∈ dead) : False := by
  obtain ⟨S, M, G, run⟩ := at_comparisons size take member run
  exact Selector.no_success_after_route sent closed inside run

/-- A successful run for a callback that the comparisons send to entry `j` holds a run from the
tree of that entry that ends the frame with success. -/
theorem enters {j : Nat} {g : SFunc}
    (sent : Selector.route (Bytes.toB256 [a, b, c, d]) comparisons =
      some (Bytes.toB256 [a, b, c, d], j))
    (entry : cert.prog[j]? = some g) :
    ∃ D, SFunc.RunCut cert.prog (initSevm msg) [] D g (.done (.halted post)) := by
  obtain ⟨S, M, G, run⟩ := at_comparisons size take member run
  obtain ⟨g', G', entry', run⟩ := Selector.run_of_route sent run
  rw [show cert.prog[(Bytes.toB256 [a, b, c, d], j).2]? = cert.prog[j]? from rfl, entry] at entry'
  cases entry'
  exact ⟨_, run⟩

/-- `afterDonate` matches no comparison with EQ. The dispatcher subtracts the selector word
from `e1b4af69` and goes on, when the difference is zero, in a tree of its own that never
succeeds. -/
theorem afterDonate_never_succeeds (selector : [a, b, c, d] = ManagerOnlyEntry.afterDonate) :
    False := by
  obtain ⟨S, M, G, run⟩ := at_comparisons size take member run
  rw [selector] at run
  obtain ⟨G', run⟩ := Selector.run_selWalk_inr route_afterDonate.1 run
  -- PUSH4 e1b4af69, SUB, PUSH2 000f, JUMPI
  winv 3 at run
  rcases ric_branchTo (by simp) entries.2.2 run with ⟨-, _, run⟩ | ⟨nonzero, -⟩
  · exact Success.no_success afterDonate_dead.2.2 afterDonate_dead.1 afterDonate_dead.2.1 run
  · exact absurd afterDonate_sub nonzero

end Cases

/-- A run of the first tree that ends the frame with success, on calldata that selects one of
the ten callbacks, has the manager as caller. -/
theorem caller_of_run {msg : Msg} (size : msg.data.length < 2 ^ 256)
    (selected : ManagerOnlyEntry.Selected msg.data)
    (run : SFunc.RunCut cert.prog (initSevm msg) [] (St (initDevm msg) [] .empty msg.gas)
      t_0000_c0 (.done (.halted post))) :
    msg.caller.toNat = ManagerOnlyEntry.mainnetManager := by
  simp only [ManagerOnlyEntry.Selected, ManagerOnlyEntry.callbacks, List.mem_cons,
    List.not_mem_nil, or_false] at selected
  rcases selected with take | take | take | take | take | take | take | take | take | take
  · -- beforeInitialize: entry 53
    obtain ⟨D, entered⟩ := enters size take (by decide) run route_beforeInitialize entries.1
    exact beforeInitialize_wrapper (sevm := initSevm msg) entered
  · -- afterInitialize: entry 47
    exact (never_succeeds size take (by decide) run route_afterInitialize afterInitialize_dead
      (by decide)).elim
  · -- beforeAddLiquidity: entry 43
    exact (never_succeeds size take (by decide) run route_beforeAddLiquidity
      beforeAddLiquidity_dead (by decide)).elim
  · -- afterAddLiquidity: entry 6
    exact (never_succeeds size take (by decide) run route_afterAddLiquidity afterLiquidity_dead
      (by decide)).elim
  · -- beforeRemoveLiquidity: entry 42
    exact (never_succeeds size take (by decide) run route_beforeRemoveLiquidity
      beforeRemoveLiquidity_dead (by decide)).elim
  · -- afterRemoveLiquidity: entry 6
    exact (never_succeeds size take (by decide) run route_afterRemoveLiquidity
      afterLiquidity_dead (by decide)).elim
  · -- beforeSwap: entry 45
    obtain ⟨D, entered⟩ := enters size take (by decide) run route_beforeSwap entries.2.1
    exact beforeSwap_wrapper (sevm := initSevm msg) entered
  · -- afterSwap: entry 48
    exact (never_succeeds size take (by decide) run route_afterSwap afterSwap_dead
      (by decide)).elim
  · -- beforeDonate: entry 49
    exact (never_succeeds size take (by decide) run route_beforeDonate beforeDonate_dead
      (by decide)).elim
  · -- afterDonate: a tree of the dispatcher
    exact (afterDonate_never_succeeds size take (by decide) run rfl).elim

/-! ## The theorem -/

/-- **WETHHook satisfies manager-only-entry on Ethereum mainnet.** -/
theorem manager_only_entry : ManagerOnlyEntryMainnet Wethhook.code := by
  intro msg post run image fork size selected
  have covered : CoveredFork msg.benv.stat.fork := by
    unfold CoveredFork coveredForks
    simpa only [ManagerOnlyEntry.Covered, List.mem_cons, List.not_mem_nil, or_false] using fork
  obtain ⟨f, entry, cut⟩ := Success.run_of_exec cert_check image covered run
  obtain rfl : t_0000_c0 = f := Option.some.inj entry
  exact caller_of_run size selected cut

#print axioms manager_only_entry

end Wethhook

-- The statement is the rule of `rules/ManagerOnlyEntry.lean` for the bytes of
-- `wethhook/Code.lean`.
example : ManagerOnlyEntryMainnet Wethhook.code := Wethhook.manager_only_entry

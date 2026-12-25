import rules.QuietTransferCandidates
import Blanc.Lift.WalkKitSupport

/-!
# Sanity of the quiet-transfer statement

Nothing here proves the rule for a token. The lemmas show that the statement means what it
is meant to say:

* how the candidate statements relate (`byShape_iff`, `noForeignCode_of_quiet`,
  `onSuccess_of_quiet`, `quiet_of_fresh`);
* that its forks are the forks Blanc's theorems cover (`covered_iff`);
* that the rule speaks about every frame the machine enters for a call, not only about the
  first frame of a transaction (`quiet_child`);
* that for any code a message of the kind the rule speaks about exists and has an execution
  (`entry_exists`);
* that the rule holds for some code (`still_quiet`) and fails for other code
  (`loud_not_quiet`), so it is neither always false nor always true.
-/

open Jaune Blanc Blanc.Lift

namespace QuietTransfer

/-! ## The candidates -/

/-- The forks of the rule are the forks that Blanc's lifting theorems cover. -/
theorem covered_iff (fork : Fork) : Covered fork ↔ CoveredFork fork := by
  unfold Covered CoveredFork coveredForks
  simp only [List.mem_cons, List.not_mem_nil, or_false]

/-- No point of the execution starts a message exactly when the derivation is built from
`halt` and `cont` alone. -/
theorem flat_iff {pc : Nat} {s : Sevm} {d : Devm} {out : Execution} (run : Exec pc s d out) :
    Flat run ↔ ∀ n ∈ Exec.rawNodes run, ¬ Calls n := by
  induction run with
  | halt step =>
      simp only [Flat, Exec.rawNodes, List.mem_singleton, forall_eq, Calls, step, true_iff]
      rintro ⟨_, _, _, h⟩
      cases h
  | cont step next ih =>
      simp only [Flat, Exec.rawNodes, List.mem_cons, forall_eq_or_imp, Calls, step, ih]
      refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
      rintro ⟨_, _, _, h⟩
      cases h
  | doneErr step _ _ =>
      simp only [Flat, Exec.rawNodes, List.mem_singleton, forall_eq, Calls, false_iff]
      exact fun h => h ⟨_, _, _, step⟩
  | doneOk step _ _ next _ =>
      simp only [Flat, Exec.rawNodes, List.mem_cons, forall_eq_or_imp, Calls, false_iff]
      exact fun h => h.1 ⟨_, _, _, step⟩
  | runErr step _ child _ _ =>
      simp only [Flat, Exec.rawNodes, List.mem_cons, forall_eq_or_imp, Calls, false_iff]
      exact fun h => h.1 ⟨_, _, _, step⟩
  | runOk step _ child _ next _ _ =>
      simp only [Flat, Exec.rawNodes, List.mem_cons, forall_eq_or_imp, Calls, false_iff]
      exact fun h => h.1 ⟨_, _, _, step⟩

/-- The recommended statement and its second form say the same. -/
theorem byShape_iff (code : ByteArray) : QuietTransfer code ↔ ByShape code :=
  ⟨fun h msg out run c f sz sel => (flat_iff run).mpr (h msg out run c f sz sel),
   fun h msg out run c f sz sel => (flat_iff run).mp (h msg out run c f sz sel)⟩

/-- The recommended statement implies candidate B. -/
theorem noForeignCode_of_quiet {code : ByteArray} (quiet : QuietTransfer code) :
    NoForeignCode code :=
  fun msg out run c f sz sel n member ⟨frame, resume, pc, _, step, _⟩ =>
    quiet msg out run c f sz sel n member ⟨frame, resume, pc, step⟩

/-- The recommended statement implies candidate C. -/
theorem onSuccess_of_quiet {code : ByteArray} (quiet : QuietTransfer code) : OnSuccess code :=
  fun msg post run => quiet msg (.ok post) run

/-- Candidate D implies the recommended statement: the first state of a message has an empty
stack and no memory. -/
theorem quiet_of_fresh {code : ByteArray} (fresh : FromFreshState code) : QuietTransfer code :=
  fun msg out run image fork size selected =>
    fresh (initSevm msg) (initDevm msg) out run image fork rfl rfl size selected

/-! ## The frames the rule speaks about -/

/-- The rule at a call site. When an instruction of any frame starts a message and the
machine enters `code` for it on a selected calldata, the execution of that frame has no
call. A market meets a token in such a frame. -/
theorem quiet_child {code : ByteArray} (quiet : QuietTransfer code) {frame : Frame}
    {child : Evm} (entered : frame.enter = .run child) (image : child.sta.code = code)
    (fork : Covered child.sta.benvStat.fork) (size : child.sta.data.length < 2 ^ 256)
    (selected : Selected child.sta.data) {out : Execution}
    (run : Exec child.pc child.sta child.dyna out) :
    ∀ n ∈ Exec.rawNodes run, ¬ Calls n := by
  obtain ⟨benv, -, rfl⟩ := Frame.enter_run_inv entered
  exact quiet _ out run image fork size selected

/-- Every frame has an execution: the model is total. -/
theorem runs (pc : Nat) (s : Sevm) (b : Devm) : ∃ out, Nonempty (Exec pc s b out) :=
  ⟨exec ⟨pc, s, b⟩, (exec_iff_exec_eq pc s b _).mpr rfl⟩

/-- A message of the kind the rule speaks about, for any code: a call of `transfer` without
arguments under Prague, with 5,221 gas and one more level of calls allowed. -/
def someMessage (code : ByteArray) : Msg :=
  { (default : Msg) with
    code := code, data := transfer, gas := 5221, depth := 1,
    benv := { (default : Benv) with stat := { (default : BenvStat) with fork := .prague } } }

/-- For any code there is a message that meets every hypothesis of the rule, and its frame
has an execution. The rule is never true for lack of executions. -/
theorem entry_exists (code : ByteArray) :
    ∃ (msg : Msg) (out : Execution), Nonempty (Exec 0 (initSevm msg) (initDevm msg) out) ∧
      msg.code = code ∧ Covered msg.benv.stat.fork ∧
      msg.data.length < 2 ^ 256 ∧ Selected msg.data := by
  obtain ⟨out, run⟩ := runs 0 (initSevm (someMessage code)) (initDevm (someMessage code))
  exact ⟨_, out, run, rfl, .inl rfl, show (4 : Nat) < 2 ^ 256 by decide, .inl rfl⟩

/-! ## A contract that satisfies the rule and one that does not -/

/-- The shortest contract: STOP. -/
def still : ByteArray := ⟨#[0x00]⟩

/-- The rule holds for `still`. -/
theorem still_quiet : QuietTransfer still := by
  intro msg out run image _ _ _
  have step : Evm.step ⟨0, initSevm msg, initDevm msg⟩ =
      .halt (Linst.stop.run (initSevm msg) (initDevm msg)) :=
    Evm.step_last (show msg.code.getInst 0 = _ by rw [image]; rfl)
  apply (flat_iff run).mp
  cases run with
  | halt _ => trivial
  | cont h _ => cases h.symm.trans step
  | doneErr h _ _ => cases h.symm.trans step
  | doneOk h _ _ _ => cases h.symm.trans step
  | runErr h _ _ _ => cases h.symm.trans step
  | runOk h _ _ _ _ => cases h.symm.trans step

/-- A contract that calls whatever the calldata: seven times PUSH1 0, then CALL, then STOP.
The call goes to address zero with no gas, no value, no input and no output. -/
def loud : ByteArray :=
  ⟨#[0x60, 0, 0x60, 0, 0x60, 0, 0x60, 0, 0x60, 0, 0x60, 0, 0x60, 0, 0xf1, 0x00]⟩

/-- A step that continues in the frame: what follows is part of the execution. -/
theorem nodes_of_cont {pc pc' : Nat} {s : Sevm} {d d' : Devm} {out : Execution}
    (run : Exec pc s d out) (step : Evm.step ⟨pc, s, d⟩ = .cont pc' d') :
    ∃ next : Exec pc' s d' out, ∀ n ∈ Exec.rawNodes next, n ∈ Exec.rawNodes run := by
  cases run with
  | halt h => cases h.symm.trans step
  | cont h next =>
      cases h.symm.trans step
      exact ⟨next, fun n member => by simp only [Exec.rawNodes, List.mem_cons, member, or_true]⟩
  | doneErr h _ _ => cases h.symm.trans step
  | doneOk h _ _ _ => cases h.symm.trans step
  | runErr h _ _ _ => cases h.symm.trans step
  | runOk h _ _ _ _ => cases h.symm.trans step

/-- A step that starts a message is a point of the execution that calls. -/
theorem calls_of_spawn {pc pc' : Nat} {s : Sevm} {d : Devm} {out : Execution} {frame : Frame}
    {resume : Resume} (run : Exec pc s d out)
    (step : Evm.step ⟨pc, s, d⟩ = .spawn frame resume pc') :
    ∃ n ∈ Exec.rawNodes run, Calls n :=
  ⟨⟨pc, s, d, out, run⟩, Exec.mem_rawNodes_self run, frame, resume, pc', step⟩

/-- PUSH1 0 with gas and room on the stack. -/
theorem push_zero {s : Sevm} {pc : Nat} {b : Devm} {S : List B256} {M : Mem} {G : Nat}
    (here : Ninst.At s.code pc (.push [0] (by decide))) (gas : 3 ≤ G) (room : S.length < 1024) :
    Evm.step ⟨pc, s, St b S M G⟩ = .cont (pc + 2) (St b (0 :: S) M (G - 3)) := by
  rw [Evm.step_next here, Ninst.step_push]
  simp only [List.cons_ne_nil, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    List.length_cons, List.length_nil]
  rw [chargeGas_eq_ok (show gVerylow ≤ (St b S M G).gasLeft from gas)]
  show Step.ofExecution _ (Devm.push _ _) = _
  rw [Devm.push_eq_ok (by exact room)]
  rfl

/-- CALL with seven zeros on the stack. It starts a message whenever the frame may still
call and has the gas for the access. -/
theorem call_zero {s : Sevm} {pc : Nat} {b : Devm} {M : Mem} {G : Nat}
    (here : Ninst.At s.code pc (.exec .call)) (fork : CoveredFork s.benvStat.fork)
    (depth : s.depth ≠ 0) (gas : 5200 ≤ G) :
    ∃ frame resume,
      Evm.step ⟨pc, s, St b [0, 0, 0, 0, 0, 0, 0] M G⟩ = .spawn frame resume (pc + 1) := by
  rcases route : accessDelegation (addAccessedAddress (St b [] M G) (0 : B256).toAdr)
    (0 : B256).toAdr with ⟨dp, dadr, code, dgc, d1⟩
  obtain ⟨_, _, left, cost⟩ := accessDelegation_inv route
  have access : accessCost (0 : B256).toAdr (St b [] M G).accessedAddresses ≤
      gasColdAccountAccess := accessCost_le
  have left' : d1.gasLeft = G := left
  have cold : gasColdAccountAccess = 2600 := rfl
  have ext : (St b [] M G).extCost
      [((0 : B256).toNat, (0 : B256).toNat), ((0 : B256).toNat, (0 : B256).toNat)] = 0 := by
    rw [B256.toNat_zero]
    change calculateMemoryGasCost M.size - calculateMemoryGasCost M.size = 0
    exact Nat.sub_self _
  have total : accessCost (0 : B256).toAdr (St b [] M G).accessedAddresses + dgc + 0 ≤
      d1.gasLeft := by omega
  have step := Xinst.step_call_zero_value_spawn (sevm := s)
    (devm := St b [0, 0, 0, 0, 0, 0, 0] M G) (s := [])
    (acc := accessCost (0 : B256).toAdr (St b [] M G).accessedAddresses + dgc)
    (fork.callEra dp) rfl ext route rfl (calculateMsgCallGas_zero total)
    (by rw [B256.toNat_zero, Nat.zero_min, Nat.zero_add]; exact total) depth
  rw [Evm.step_next here, Ninst.step_exec, step]
  exact ⟨_, _, rfl⟩

/-- The rule fails for `loud`. A call of `transfer` under Prague with 5,221 gas reaches the
CALL after seven pushes, and the CALL starts a message. -/
theorem loud_not_quiet : ¬ QuietTransfer loud := by
  intro quiet
  obtain ⟨out, ⟨run⟩⟩ :=
    runs 0 (initSevm (someMessage loud)) (St (initDevm (someMessage loud)) [] .empty 5221)
  have fork : CoveredFork (initSevm (someMessage loud)).benvStat.fork :=
    (covered_iff _).mp (.inl rfl)
  have at_ : ∀ pc inst, ByteArray.getInst loud pc = some inst →
      (initSevm (someMessage loud)).code.getInst pc = some inst := fun _ _ h => h
  obtain ⟨r1, k1⟩ := nodes_of_cont run (push_zero (at_ 0 _ rfl) (by decide) (by decide))
  obtain ⟨r2, k2⟩ := nodes_of_cont r1 (push_zero (at_ 2 _ rfl) (by decide) (by decide))
  obtain ⟨r3, k3⟩ := nodes_of_cont r2 (push_zero (at_ 4 _ rfl) (by decide) (by decide))
  obtain ⟨r4, k4⟩ := nodes_of_cont r3 (push_zero (at_ 6 _ rfl) (by decide) (by decide))
  obtain ⟨r5, k5⟩ := nodes_of_cont r4 (push_zero (at_ 8 _ rfl) (by decide) (by decide))
  obtain ⟨r6, k6⟩ := nodes_of_cont r5 (push_zero (at_ 10 _ rfl) (by decide) (by decide))
  obtain ⟨r7, k7⟩ := nodes_of_cont r6 (push_zero (at_ 12 _ rfl) (by decide) (by decide))
  obtain ⟨frame, resume, step⟩ :=
    call_zero (b := initDevm (someMessage loud)) (M := .empty) (at_ 14 _ rfl) fork
      (show (1 : Nat) ≠ 0 by decide) (show 5200 ≤ 5221 - 3 - 3 - 3 - 3 - 3 - 3 - 3 by decide)
  obtain ⟨n, member, calls⟩ := calls_of_spawn r7 step
  exact quiet (someMessage loud) out run rfl (.inl rfl) (show (4 : Nat) < 2 ^ 256 by decide)
    (.inl rfl) n (k1 n (k2 n (k3 n (k4 n (k5 n (k6 n (k7 n member))))))) calls

#print axioms byShape_iff
#print axioms quiet_child
#print axioms entry_exists
#print axioms still_quiet
#print axioms loud_not_quiet

end QuietTransfer

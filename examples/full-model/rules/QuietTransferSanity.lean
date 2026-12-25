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
  (`entry_exists`).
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

#print axioms byShape_iff
#print axioms quiet_child
#print axioms entry_exists

end QuietTransfer

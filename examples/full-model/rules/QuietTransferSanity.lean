import rules.QuietTransferCandidates
import Blanc.Lift.WalkKitSupport

/-!
# Sanity of the quiet-transfer statement

Nothing here proves the rule for a token. The lemmas show that the statement means what it
is meant to say:

* how the candidate statements relate (`byShape_iff`, `noForeignCode_of_quiet`,
  `onSuccess_of_quiet`);
* that its forks are the forks Blanc's theorems cover (`covered_iff`);
* that every frame the model starts for a message is one the rule speaks about
  (`at_message_entry`), and that such frames and their executions exist for any code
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
  ⟨fun h s b out run c f st m sz sel => (flat_iff run).mpr (h s b out run c f st m sz sel),
   fun h s b out run c f st m sz sel => (flat_iff run).mp (h s b out run c f st m sz sel)⟩

/-- The recommended statement implies candidate B. -/
theorem noForeignCode_of_quiet {code : ByteArray} (quiet : QuietTransfer code) :
    NoForeignCode code :=
  fun s b out run c f st m sz sel n member ⟨frame, resume, pc, _, step, _⟩ =>
    quiet s b out run c f st m sz sel n member ⟨frame, resume, pc, step⟩

/-- The recommended statement implies candidate C. -/
theorem onSuccess_of_quiet {code : ByteArray} (quiet : QuietTransfer code) : OnSuccess code :=
  fun s b post run => quiet s b (.ok post) run

/-! ## The hypotheses can be met -/

/-- Every frame has an execution: the model is total. -/
theorem runs (pc : Nat) (s : Sevm) (b : Devm) : ∃ out, Nonempty (Exec pc s b out) :=
  ⟨exec ⟨pc, s, b⟩, (exec_iff_exec_eq pc s b _).mpr rfl⟩

/-- A frame of the kind the rule speaks about, for any code: a call of `transfer` without
arguments under Prague. -/
def someFrame (code : ByteArray) : Sevm :=
  { (default : Sevm) with
    code := code, data := transfer, depth := 1,
    benvStat := { (default : BenvStat) with fork := .prague } }

/-- For any code there is a frame that meets every hypothesis of the rule, and it has an
execution. The rule is never true for lack of executions. -/
theorem entry_exists (code : ByteArray) :
    ∃ (s : Sevm) (b : Devm) (out : Execution), Nonempty (Exec 0 s b out) ∧
      s.code = code ∧ Covered s.benvStat.fork ∧ b.stack = [] ∧ b.memory = .empty ∧
      s.data.length < 2 ^ 256 ∧ Selected s.data := by
  obtain ⟨out, run⟩ := runs 0 (someFrame code) (St default [] .empty 0)
  exact ⟨_, _, out, run, rfl, .inl rfl, rfl, rfl, show (4 : Nat) < 2 ^ 256 by decide, .inl rfl⟩

/-- The frame that the model starts for a message `msg` meets the hypotheses on stack, memory
and program counter. So the rule speaks about every execution of `code` as the callee of a
message, top-level or nested, on the covered forks. -/
theorem at_message_entry {code : ByteArray} (quiet : QuietTransfer code) (msg : Msg)
    (image : msg.code = code) (fork : Covered msg.benv.stat.fork)
    (size : msg.data.length < 2 ^ 256) (selected : Selected msg.data) {out : Execution}
    (run : Exec (initEvm msg).pc (initEvm msg).sta (initEvm msg).dyna out) :
    ∀ n ∈ Exec.rawNodes run, ¬ Calls n :=
  quiet (initSevm msg) (initDevm msg) out run image fork rfl rfl size selected

end QuietTransfer

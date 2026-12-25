import rules.QuietTransfer

/-!
# A frame that never calls has no frames below it

`QuietTransfer` speaks about every point of an execution, the points inside the frames below
the first one included. A frame below exists only when a point of the first frame starts a
message. So it is enough to look at the first frame's own chain of instructions.

This file uses the model only.
-/

open Jaune

namespace QuietTransfer

/-- If no point on a frame's own chain starts a message, no point of its execution does.
`Exec.Deriv.ParentPrefix root n` says that `n` is a point of the frame `root` itself. -/
theorem quiet_of_own_chain {pc : Nat} {s : Sevm} {d : Devm} {out : Execution}
    (run : Exec pc s d out)
    (own : ∀ n, Exec.Deriv.ParentPrefix ⟨pc, s, d, out, run⟩ n → ¬ Calls n) :
    ∀ n ∈ Exec.rawNodes run, ¬ Calls n := by
  induction run with
  | halt step =>
      intro n member
      simp only [Exec.rawNodes, List.mem_singleton] at member
      subst member
      exact own _ (.refl _)
  | cont step next ih =>
      intro n member
      simp only [Exec.rawNodes, List.mem_cons] at member
      rcases member with rfl | member
      · exact own _ (.refl _)
      · exact ih (fun m chain => own m (.step (.cont step next) chain)) n member
  | doneErr step _ _ => exact (own _ (.refl _) ⟨_, _, _, step⟩).elim
  | doneOk step _ _ _ _ => exact (own _ (.refl _) ⟨_, _, _, step⟩).elim
  | runErr step _ _ _ _ => exact (own _ (.refl _) ⟨_, _, _, step⟩).elim
  | runOk step _ _ _ _ _ _ => exact (own _ (.refl _) ⟨_, _, _, step⟩).elim

#print axioms quiet_of_own_chain

end QuietTransfer

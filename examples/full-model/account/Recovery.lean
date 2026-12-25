import account.Payload

/-!
A copy of `experiments/evm-lift/Proofs/Authorization/Recovery.lean`: the proof of the wallet
theorem as it was first written. Changed for this folder: the imports. Nothing else.
-/

open Jaune Blanc Blanc.Lift OwnerEvm
namespace Payment
set_option maxHeartbeats 850000

theorem output {s : Sevm} {b : Devm} {input out : Bytes}
    (fork : CoveredFork s.benvStat.fork) (direct : Direct b)
    (answer : StaticAnswered s (afterSload s b 2) 1 input out) :
    out = ecrecoverOutput input := by
  obtain ⟨parent, child, xl, dp, na, code, gas, _, route, _, ran, clean, rfl⟩ := answer
  rcases route with ⟨_, rfl, _, rfl⟩ | ⟨other, delegated, _⟩
  · exact (ecrecover_output_of_processMessage_clean (ecrecover_active fork) ran clean fork).2
  · unfold Direct at direct
    rw [afterSload_getCode, direct] at delegated
    contradiction

private theorem load_output {m : Mem} (wf : Mem.Wf m) (zero : Bytes.toB256 (m.read 160 32).1 = 0)
    (out : Bytes) (shape : out = [] ∨ ∃ a : Adr, out = a.toB256.toBytes) :
    let expanded := m.extends [(0, 128), (160, 32)]
    Bytes.toB256 (((expanded.write 160 (out.take 32)).read 160 32).1) = Bytes.toB256 out := by
  dsimp only
  rcases shape with rfl | ⟨a, rfl⟩
  · exact zero
  · rw [List.take_of_length_le (le_of_eq (toBytes_length _)),
        Mem.read_write_word_of_wf (Mem.Wf.extends _ wf)]

theorem recovered {s : Sevm} {b mid : Devm} {out : Bytes} {n : B256}
    (fork : CoveredFork s.benvStat.fork) (direct : Direct b)
    (answer : StaticAnswered s (afterSload s b 2) 1 ((scratch s n).read 0 128).1 out)
    (post : StaticCallPost (afterSload s b 2) mid [] (scratch s n) 0 128 160 32 1 out) :
    Bytes.toB256 (mid.memory.read 160 32).1 = Bytes.toB256 (ecrecoverOutput (request s n)) := by
  rw [recovery_input] at answer
  have eq := output fork direct answer
  subst out
  rw [post.memory]
  exact load_output (scratch_wf s n) (unused s n) _ (ecrecoverOutput_spectrum _)

end Payment

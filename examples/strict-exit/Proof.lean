import Target

open Exit
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

-- Reduce the actual instructions, for every entry state and call. Both a
-- getter and a reverted call leave storage untouched in this model.
private theorem transition (s : State) (c : Call) :
    run Target.runtime s c =
      if c.value ≠ 0 then some s
      else if VM.flag (c.size = 0) ≠ 0 then some s
      else if c.size - 20 ≠ 0 then some s
      else if c.sender - s.owner ≠ 0 then some s
      else if VM.flag (c.target = 0) ≠ 0 then some s
      else some {s with active := c.target} := by rfl

private theorem different (x y : Word) : x - y ≠ 0 ↔ x ≠ y := by
  simp [Ne, BitVec.sub_eq_iff_eq_add]

-- The first 20 calldata bytes recover the entire 160-bit address.
private theorem unpack (owner dest time : Word) (fits : Address dest) :
    (request owner dest time).target = dest := by
  unfold Call.target request
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have bound : dest.toNat * 2^96 < 2^256 :=
    Nat.mul_lt_mul_of_pos_right (show dest.toNat < 2^160 from fits) (by decide)
  rw [Nat.mod_eq_of_lt bound, Nat.mul_div_cancel _ (by decide)]

theorem certificate : Target.property Target.runtime := by
  refine ⟨?_, ?_, ?_⟩
  · intro s now dest _ _ fits nonzero _
    refine ⟨{s with active := dest}, ?_, Or.inl ⟨rfl, rfl⟩⟩
    rw [transition, unpack _ _ _ fits]
    rw [show VM.flag (dest = 0) = 0 from ite_eq_right nonzero]
    simp [request, VM.flag]
  · intro s c outside
    rw [transition]
    rw [ite_eq_left ((different ..).mpr outside)]
    simp
  · intro s c next past step
    rw [transition] at step
    repeat' split at step
    all_goals cases Option.some.inj step; exact past

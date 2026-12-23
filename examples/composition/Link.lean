import Target

def evaluate (owner expected : Nat) : Bool := owner == expected

private theorem delegate (slot amount : Option Nat)
    (route : slot = some 1) (safe : amount = some 0) :
    slot.bind (fun k => if k = 1 then amount else none) = some 0 := by
  rw [route, safe]
  rfl

-- No implementation address or byte sequence is baked into this theorem.
theorem certificate (impl : Demo.Code)
    (hp : Target.p0 Target.runtime) (hi : Target.p1 impl)
    (owner expected : Nat) :
    Target.property Target.runtime impl.size impl.bytes owner expected ↔
      evaluate owner expected = true := by
  constructor
  · intro h
    exact beq_iff_eq.mpr h.1
  · intro h
    have same : owner = expected := beq_iff_eq.mp h
    refine ⟨same, ?_⟩
    intro caller balance outside
    have safe := hi owner caller balance
    rw [ite_eq_right (show caller ≠ owner by rwa [same])] at safe
    exact delegate _ _ hp safe

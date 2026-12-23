import Target

def evaluate (owner expected : Nat) : Bool := owner == expected

-- Both candidates need the outsider guarantee. Only the first needs to
-- attempt the full payment to its owner. No candidate bytes are fixed here.
theorem certificate (first second : Demo.Code)
    (p : Target.p0 first) (q : Target.p1 first) (r : Target.p2 second)
    (owner expected : Nat) :
    Target.property Target.runtime first.size first.bytes second.size second.bytes owner expected ↔
      evaluate owner expected = true := by
  constructor
  · intro h
    exact beq_iff_eq.mpr h.1
  · intro h
    have same : owner = expected := beq_iff_eq.mp h
    subst expected
    exact ⟨rfl, p owner, q owner, r owner⟩

import Target

def evaluate (owner expected : Nat) : Bool := owner == expected

-- The developer proves the size bound once for these exact runtime bytes.
-- The same proof covers every pair of values the wallet might later supply.
theorem certificate (owner expected : Nat) :
    Target.property Target.runtime owner expected ↔ evaluate owner expected = true := by
  change Target.runtime.size < 512 ∧ owner = expected ↔ (owner == expected) = true
  have small : Target.runtime.size < 512 := by decide
  simp [small]

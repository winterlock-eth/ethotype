import ExitModel

-- An outsider's call must leave the entire modeled state unchanged.
def NoOutsiderWrites (code : Demo.Code) : Prop :=
  ∀ s c, c.sender ≠ s.owner → Exit.run code s c = some s

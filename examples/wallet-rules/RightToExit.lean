import ExitModel

-- The owner can switch implementations within 48 hours.
def RightToExit (code : Demo.Code) : Prop :=
  Exit.Policy code (BitVec.ofNat 256 172800)

import Target

-- The proxy bytecode is fixed at proof time. The wallet supplies these three words.
def evaluate (chainId slot0 implementation : Nat) : Bool :=
  chainId == 1 && !(implementation == 0) && slot0 % 2^160 == implementation

theorem certificate (chainId slot0 implementation : Nat) :
    Target.property Target.runtime chainId slot0 implementation ↔
      evaluate chainId slot0 implementation = true := by
  simp [Target.property, Target.runtime, evaluate, and_assoc]

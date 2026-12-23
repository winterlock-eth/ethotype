import Target

def evaluate (impl count nonce verifier key bootloader expectedVerifier signer : Nat) : Bool :=
  decide (impl = bootloader ∧ count = 1 ∧ nonce = 0 ∧ verifier = expectedVerifier ∧
    0 < bootloader ∧ bootloader < 2^160 ∧ 0 < verifier ∧ verifier < 2^160 ∧
    0 < signer ∧ signer < 2^160 ∧ key = signer * 2^96 + 40)

theorem certificate (impl count nonce verifier key bootloader expectedVerifier signer : Nat) :
    Target.property Target.runtime impl count nonce verifier key bootloader expectedVerifier signer ↔
      evaluate impl count nonce verifier key bootloader expectedVerifier signer = true := by
  simp [Target.property, Target.runtime, evaluate]

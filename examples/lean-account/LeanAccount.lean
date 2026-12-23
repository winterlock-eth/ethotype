import Bytecode

-- The exact ERC1967Proxy runtime built by Lean Account c7b41de.
-- Solidity stores a 20-byte key left-aligned, with 2 * length in the low byte.
def LeanAccount (code : Demo.Code)
    (impl count nonce verifier key bootloader expectedVerifier signer : Nat) : Prop :=
  code.size = 141 ∧
  code.bytes = 0x60806040525f8073ffffffffffffffffffffffffffffffffffffffff7f360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc5416368280378136915af43d5f803e156053573d5ff35b3d5ffdfea264697066735822122004b109d51e63dd8b884062fc9d825ea74469493c57f573e194f49f52da80c39764736f6c63430008210033 ∧
  impl = bootloader ∧ count = 1 ∧ nonce = 0 ∧ verifier = expectedVerifier ∧
  0 < bootloader ∧ bootloader < 2^160 ∧ 0 < verifier ∧ verifier < 2^160 ∧
  0 < signer ∧ signer < 2^160 ∧ key = signer * 2^96 + 40

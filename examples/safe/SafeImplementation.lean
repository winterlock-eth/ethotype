import Bytecode

-- SafeProxy.deployedBytecode from @safe-global/safe-contracts 1.4.1.
-- Include the Solidity metadata and compare size too, preserving leading zeros.
def approvedProxy : Demo.Code :=
  ⟨171, 0x608060405273ffffffffffffffffffffffffffffffffffffffff600054167fa619486e0000000000000000000000000000000000000000000000000000000060003514156050578060005260206000f35b3660008037600080366000845af43d6000803e60008114156070573d6000fd5b3d6000f3fea264697066735822122003d1488ee65e08fa41e58e888a9865554c535f2c77126a82cb4c0f917f31441364736f6c63430007060033⟩

-- SafeProxy's fallback masks slot 0 to the low 160 bits before delegation.
def SafeImplementation (code : Demo.Code) (chainId slot0 implementation : Nat) : Prop :=
  code.size = approvedProxy.size ∧ code.bytes = approvedProxy.bytes ∧
  chainId = 1 ∧ implementation ≠ 0 ∧ slot0 % 2^160 = implementation

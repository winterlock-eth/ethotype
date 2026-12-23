import Opcodes

-- DELEGATECALL (f4) and CALLCODE (f2) let another contract's code use this
-- contract's storage and balance. Code that starts with ef belongs to an
-- account that hands every call to another contract (EIP-7702).
def OwnCodeOnly (code : Demo.Code) : Prop :=
  code.read 0 1 ≠ 0xef ∧
  ∀ i ∈ Opcodes.instructions code, i.opcode ≠ 0xf4 ∧ i.opcode ≠ 0xf2

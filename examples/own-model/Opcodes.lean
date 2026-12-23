import Bytecode
/- Reads runtime bytecode the way an Ethereum client does, one instruction after another. -/
namespace Opcodes

structure Instruction where
  position : Nat
  opcode : Nat

/-- PUSH1 to PUSH32 carry 1 to 32 bytes of data. An Ethereum client never runs that data. -/
def length (opcode : Nat) : Nat :=
  if 0x60 ≤ opcode ∧ opcode ≤ 0x7f then opcode - 0x5e else 1

def sweep (code : Demo.Code) : Nat → Nat → List Instruction
  | 0, _ => []
  | fuel + 1, position =>
    if position < code.size then
      let opcode := code.read position 1
      ⟨position, opcode⟩ :: sweep code fuel (position + length opcode)
    else []

/-- All instructions of a contract. A jump can only lead to one of them. -/
def instructions (code : Demo.Code) : List Instruction := sweep code code.size 0

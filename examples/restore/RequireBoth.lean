import Bytecode

-- Basic-block semantics for zero-value, canonical calls to
-- canWithdraw(bool,bool,bool) on these two Solidity fixtures.
-- Unsupported byte sequences return none. Each flag stands for a separate
-- authenticated approval of the same payment.
namespace Restore
open Demo (Code)

-- JUMPDEST, POP, ISZERO, ISZERO, DUP2, MSTORE, RETURN.
-- Stack at entry (top first) is [discard, decision, 128, 32].
def finish (c : Code) (pc : Nat) (decision : Bool) : Option Bool :=
  if c.read pc 7 = 0x5b5015158152f3 then some decision else none

-- Stack [top, next, 128, 32]. On a taken jump, SWAP1, POP, PUSH0
-- leave [0, top, 128, 32]. Either branch then reaches finish.
def choose (c : Code) (pc : Nat) (taken top next : Bool) : Option Bool :=
  if c.read (pc + 7) 7 ≠ 0x5b90505f600056 + (pc <<< 8) then none else
  finish c pc (if taken then top else next)

-- The first 75 bytes dispatch the selector and load the first two Boolean
-- words. The four PUSH1 revert targets differ between the two layouts.
-- On canonical input the resulting stack is [phone, 128, laptop].
def run (c : Code) (phone laptop admin : Bool) : Option Bool :=
  if c.size = 121 ∧
     c.read 0 75 = 0x60808060405260043610156011575f80fd5b5f3560e01c6379c5e034146023575f80fd5b346067576060366003190112606757600435908115158203606757602435918215158303606757 ∧
     c.read 75 8 = 0x6020926053606b56 ∧ c.read 103 4 = 0x5b5f80fd ∧
     c.read 107 14 = 0x5b60443590811515820360675756 ∧ c.read 83 6 = 0x5b5081606057 then
    -- The load at 107 validates admin and returns to 83. POP removes admin.
    -- DUP2, PUSH1 96, JUMPI test phone on [laptop, phone, 128, 32].
    choose c 89 phone laptop phone
  else if c.size = 125 ∧
     c.read 0 75 = 0x60808060405260043610156011575f80fd5b5f3560e01c6379c5e034146023575f80fd5b346079576060366003190112607957600435908115158203607957602435918215158303607957 ∧
     c.read 75 14 = 0x6044358015158103607957602093 ∧ c.read 89 4 = 0x82607257 ∧
     c.read 114 7 = 0x5b91505f605d56 ∧ c.read 93 7 = 0x5b508115606b57 ∧
     c.read 121 4 = 0x5b5f80fd then
    -- SWAP4 leaves [laptop, admin, phone, 128, 32]. DUP3 tests phone.
    -- The SWAP2 branch at 114 replaces the third word with laptop.
    let third := if phone then laptop else phone
    -- POP at 94 leaves [admin, third, 128, 32]. DUP2, ISZERO,
    -- PUSH1 107, JUMPI select the alternate path when third is zero.
    choose c 100 (!third) admin third
  else none

end Restore

def RequireBoth (code : Demo.Code) : Prop :=
  ∀ phone laptop admin : Bool,
    Restore.run code phone laptop admin = some (phone && laptop)

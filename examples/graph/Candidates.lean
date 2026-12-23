import Bytecode

-- Big-step semantics for one attempted payment to CALLER. The only terminal
-- blocks are STOP and a CALL with empty data, all available gas, and value
-- SELFBALANCE. Ignore call success and later execution by the recipient.
-- Unsupported paths return none, distinct from a modeled zero payment.
def payment (code : Demo.Code) (owner caller balance : Nat) : Option Nat :=
  let send (pc : Nat) :=
    -- PUSH0 × 4, SELFBALANCE, CALLER, GAS, CALL, STOP
    if code.size = pc + 9 ∧ code.read pc 9 = 0x5f5f5f5f47335af100 then some balance else none
  if code.size = 9 then send 0 else
  -- EQ, PUSH1 8, JUMPI, STOP, JUMPDEST. At byte 8 the stack is empty.
  if code.size = 18 ∧ code.read 3 6 = 0x14600857005b then
    let jump (top next : Nat) := if top = next then send 9 else some 0
    if code.read 0 3 = 0x335f54 then jump owner caller       -- CALLER, PUSH0, SLOAD
    else if code.read 0 3 = 0x5f5433 then jump caller owner  -- PUSH0, SLOAD, CALLER
    else none
  else none

-- Vet two candidate handlers using the same account owner. The root account
-- supplies the public configuration. Its routing behavior is outside this rule.
def Candidates (_account : Demo.Code)
    (firstSize firstBytes secondSize secondBytes owner expected : Nat) : Prop :=
  let first : Demo.Code := ⟨firstSize, firstBytes⟩
  let second : Demo.Code := ⟨secondSize, secondBytes⟩
  owner = expected ∧
    (∀ caller balance, caller ≠ expected → payment first owner caller balance = some 0) ∧
    (∀ balance, payment first owner expected balance = some balance) ∧
    (∀ caller balance, caller ≠ expected → payment second owner caller balance = some 0)

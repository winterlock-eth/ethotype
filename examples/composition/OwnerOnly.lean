import Bytecode

-- Decode the exact empty-calldata proxy. Four PUSH0s supply the input and
-- output offsets and lengths. PUSH1 k, SLOAD, GAS, DELEGATECALL, STOP
-- executes the code at storage[k] with this account's storage and caller.
def delegateSlot (proxy : Demo.Code) : Option Nat :=
  if proxy.size = 10 ∧ proxy.read 0 5 = 0x5f5f5f5f60 ∧ proxy.read 6 4 = 0x545af400 then
    some (proxy.read 5 1)
  else none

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

-- code:1 supplies the implementation bytes at the address stored in slot 1.
-- The other inputs are storage[0] and the wallet's independently supplied owner.
-- Only this single empty-calldata delegation is modeled. Require a defined
-- result and zero attempted outgoing value for every other caller.
def OwnerOnly (proxy : Demo.Code) (size bytes owner expected : Nat) : Prop :=
  owner = expected ∧ ∀ caller balance, caller ≠ expected →
    (delegateSlot proxy).bind (fun slot =>
      if slot = 1 then payment ⟨size, bytes⟩ owner caller balance else none) = some 0

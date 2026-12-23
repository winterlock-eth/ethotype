import Bytecode

-- Decode the exact empty-calldata proxy. Four PUSH0s supply the input and
-- output offsets and lengths. PUSH1 k, SLOAD, GAS, DELEGATECALL, STOP
-- executes the code at storage[k] with this account's storage and caller.
def delegateSlot (proxy : Demo.Code) : Option Nat :=
  if proxy.size = 10 ∧ proxy.read 0 5 = 0x5f5f5f5f60 ∧ proxy.read 6 4 = 0x545af400 then
    some (proxy.read 5 1)
  else none

def Delegates (proxy : Demo.Code) : Prop :=
  delegateSlot proxy = some 1

import Bytecode

-- The wallet reads slot 0 from its RPC and supplies the expected owner address.
-- This checks a size bound and equality of two words. It assumes the storage
-- layout and says nothing about who can spend or change the contract.
def OwnerCheck (code : Demo.Code) (owner expected : Nat) : Prop :=
  code.size < 512 ∧ owner = expected

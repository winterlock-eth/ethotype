import Bytecode

-- Basic-block model of the signed ETH transfer in account.py. The prefix
-- dispatches a five-word request and checks the EIP-191 digest via precompile
-- 1. Treat the recovered address as an arbitrary input, zero for failure.
-- The other entries (deposit, malformed request) never reach a CALL.
def signedRequest (c : Demo.Code) : Prop :=
  c.read 0 80 =
    0x3660a01460125736156010575b5f5ffd5b005b305f526019600a534660205260025460405260405f6060376096600a205f5260606040602037602060a060805f60015afa15600c5760a0518015600c57

-- JUMPI to REVERT on false, increment slot 2 (reject overflow), attempt
-- one CALL with the signed recipient and amount, revert if it fails.
def transferTail (c : Demo.Code) (pc : Nat) : Prop :=
  c.size = pc + 34 ∧
  c.read pc 34 = 0x15600c576002546001018060025515600c575f5f5f5f6020355f355af115600c5700

-- Decode one signer comparison from the guard. On entry the stack holds
-- the recovered signer. PUSH0 or PUSH1 selects a slot, SLOAD reads it and
-- EQ compares. Only the two authenticated signer slots are available.
def comparison (c : Demo.Code) (pc primary secondary recovered : Nat)
    (next : Nat → Prop → Prop) : Prop :=
  let push := c.read pc 1
  let slot := if push = 0x5f then 0 else c.read (pc+1) 1
  let load := if push = 0x5f then pc+1 else pc+2
  if (push = 0x5f ∨ push = 0x60) ∧ slot < 2 ∧ c.read load 2 = 0x5414 then
    next (load+2) (recovered = if slot = 0 then primary else secondary)
  else False

-- DUP1 preserves the signer for a second comparison. SWAP1 puts it back
-- on top and OR combines the two Boolean results. No other paths qualify.
def admitted (c : Demo.Code) (primary secondary recovered : Nat) : Prop :=
  signedRequest c ∧ recovered ≠ 0 ∧
  if c.read 80 1 = 0x80 then
    comparison c 81 primary secondary recovered fun swap first =>
    if c.read swap 1 = 0x90 then
      comparison c (swap+1) primary secondary recovered fun combine second =>
      if c.read combine 1 = 0x17 then transferTail c (combine+1) ∧ (first ∨ second)
      else False
    else False
  else
    comparison c 80 primary secondary recovered fun pc flag => transferTail c pc ∧ flag

-- One wallet question for all deployments and either runtime.
def SoleSigner (code : Demo.Code) (primary secondary expected : Nat) : Prop :=
  expected ≠ 0 ∧ primary = expected ∧
    ∀ recovered, admitted code primary secondary recovered ↔ recovered = expected

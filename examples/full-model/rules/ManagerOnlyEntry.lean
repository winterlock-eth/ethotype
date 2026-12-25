import Jaune.ExecChronology

/-!
# manager-only-entry

"Every successful call of a hook callback has the pool manager as caller."

A router asks this of a Uniswap v4 hook before it sends a trade through a pool with that
hook. The pool manager calls a hook through the ten functions of the interface `IHooks`. A
hook that lets another account call them can be driven by anyone.

The rule uses the definitions of Jaune, the model of the EVM, and nothing else: no lifted
program, no certificate, no proof library, no particular hook.

What a reader needs from the model:

* `Msg` is a message: the code to run, the calldata, caller, value, gas, the remaining call
  depth, the static flag, the block and the world state.
* `initSevm msg` and `initDevm msg` are the frame that the machine starts for a message: the
  part that stays fixed while the frame runs, and the first machine state, with an empty
  stack, no memory, no return data and the gas of the message. Every frame of the model that
  runs code starts this way, for a transaction and for a call inside one.
* `Exec pc s d out` is an execution of one frame: the code `s.code` runs from program counter
  `pc` in state `d` and ends with `out`. `out` is `.ok` after STOP, RETURN or SELFDESTRUCT,
  and after the last byte of the code, which the model reads as STOP. `out` is `.error` after
  REVERT and after an exceptional halt: no gas, a bad jump, an undefined instruction, a
  write in a static frame.
* `msg.caller` is what the instruction CALLER reads in the frame. `Adr.toNat` is an address
  as a number below 2^160.
-/

open Jaune

namespace ManagerOnlyEntry

/-- `beforeInitialize(address,(address,address,uint24,int24,address),uint160)` -/
def beforeInitialize : Bytes := [0xdc, 0x98, 0x35, 0x4e]

/-- `afterInitialize(address,(address,address,uint24,int24,address),uint160,int24)` -/
def afterInitialize : Bytes := [0x6f, 0xe7, 0xe6, 0xeb]

/-- `beforeAddLiquidity(address,(address,address,uint24,int24,address),(int24,int24,int256,bytes32),bytes)` -/
def beforeAddLiquidity : Bytes := [0x25, 0x99, 0x82, 0xe5]

/-- `afterAddLiquidity(address,(address,address,uint24,int24,address),(int24,int24,int256,bytes32),int256,int256,bytes)` -/
def afterAddLiquidity : Bytes := [0x9f, 0x06, 0x3e, 0xfc]

/-- `beforeRemoveLiquidity(address,(address,address,uint24,int24,address),(int24,int24,int256,bytes32),bytes)` -/
def beforeRemoveLiquidity : Bytes := [0x21, 0xd0, 0xee, 0x70]

/-- `afterRemoveLiquidity(address,(address,address,uint24,int24,address),(int24,int24,int256,bytes32),int256,int256,bytes)` -/
def afterRemoveLiquidity : Bytes := [0x6c, 0x2b, 0xbe, 0x7e]

/-- `beforeSwap(address,(address,address,uint24,int24,address),(bool,int256,uint160),bytes)` -/
def beforeSwap : Bytes := [0x57, 0x5e, 0x24, 0xb4]

/-- `afterSwap(address,(address,address,uint24,int24,address),(bool,int256,uint160),int256,bytes)` -/
def afterSwap : Bytes := [0xb4, 0x7b, 0x2f, 0xb1]

/-- `beforeDonate(address,(address,address,uint24,int24,address),uint256,uint256,bytes)` -/
def beforeDonate : Bytes := [0xb6, 0xa8, 0xb0, 0xfa]

/-- `afterDonate(address,(address,address,uint24,int24,address),uint256,uint256,bytes)` -/
def afterDonate : Bytes := [0xe1, 0xb4, 0xaf, 0x69]

/-- The first four bytes of a call of each of the ten callbacks of `IHooks`. -/
def callbacks : List Bytes :=
  [beforeInitialize, afterInitialize, beforeAddLiquidity, afterAddLiquidity,
   beforeRemoveLiquidity, afterRemoveLiquidity, beforeSwap, afterSwap, beforeDonate,
   afterDonate]

/-- The calldata selects one of the ten callbacks. Nothing is asked of the bytes after the
first four: missing or malformed arguments are included. Calldata of fewer than four bytes
selects nothing. -/
def Selected (data : Bytes) : Prop := data.take 4 ∈ callbacks

/-- The forks the rule speaks about: Prague, Osaka and the two blob-parameter forks after
Osaka. It says nothing about earlier forks or about Amsterdam. -/
def Covered (fork : Fork) : Prop :=
  fork = .prague ∨ fork = .osaka ∨ fork = .bpo1 ∨ fork = .bpo2

end ManagerOnlyEntry

open ManagerOnlyEntry in
/-- **manager-only-entry.** Take any message that runs `code` and whose calldata begins with
the selector of one of the ten callbacks. Take any execution of the frame that the machine
starts for it and that ends without an error: with STOP, RETURN or SELFDESTRUCT. Then the
caller of the message is the address `manager`.

`manager` is the pool manager as a number. A number of 2^160 or more is no address: the rule
then holds only for code whose callbacks never succeed.

Value, gas, depth, static or not, the account the code runs for, the world state and the
block are arbitrary. The frame can be the first of a transaction or a call inside one, and a
DELEGATECALL into the code counts with the caller that CALLER reads there.

The calldata is shorter than 2^256 bytes, as all calldata is. The model's CALLDATASIZE
wraps at 2^256, so without this bound a message that cannot exist could reach the code path
for empty calldata, which in many hooks accepts ether from anyone. -/
def ManagerOnlyEntry (code : ByteArray) (manager : Nat) : Prop :=
  ∀ (msg : Msg) (post : Devm) (_ : Exec 0 (initSevm msg) (initDevm msg) (.ok post)),
    msg.code = code → Covered msg.benv.stat.fork →
    msg.data.length < 2 ^ 256 → Selected msg.data →
    msg.caller.toNat = manager

/-- Uniswap v4's pool manager on Ethereum mainnet,
`0x000000000004444c5dc75cB358380D2e3dE08A90`. -/
def ManagerOnlyEntry.mainnetManager : Nat := 0x000000000004444c5dc75cB358380D2e3dE08A90

/-- **manager-only-entry on Ethereum mainnet.** The rule without an input: every successful
call of a callback comes from `0x000000000004444c5dc75cB358380D2e3dE08A90`. Another chain
has another pool manager and so another rule of this form. -/
def ManagerOnlyEntryMainnet (code : ByteArray) : Prop :=
  ManagerOnlyEntry code ManagerOnlyEntry.mainnetManager

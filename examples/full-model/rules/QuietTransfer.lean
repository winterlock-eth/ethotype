import Jaune.ExecChronology

/-!
# quiet-transfer

"`transfer` and `transferFrom` execute no call to another contract."

A lending market asks this of a token: "The token should not re-enter Morpho on `transfer`
nor `transferFrom`."

The rule uses the definitions of Jaune, the model of the EVM, and nothing else: no lifted
program, no certificate, no proof library, no particular token.

What a reader needs from the model:

* `Msg` is a message: the code to run, the calldata, caller, value, gas, the remaining call
  depth, the static flag, the block and the world state.
* `initSevm msg` and `initDevm msg` are the frame that the machine starts for a message: the
  part that stays fixed while the frame runs, and the first machine state, with an empty
  stack, no memory, no return data and the gas of the message. Every frame of the model that
  runs code starts this way, for a transaction and for a call inside one.
* `Exec pc s d out` is an execution of one frame: the code `s.code` runs from program counter
  `pc` in state `d` and ends with `out`. `out` is `.ok` after STOP, RETURN or SELFDESTRUCT and
  `.error` after REVERT or an exceptional halt.
* `Evm.step` executes one instruction. Its answer is `.spawn` exactly when CALL, CALLCODE,
  DELEGATECALL, STATICCALL, CREATE or CREATE2 has passed its own checks and starts a message.
* `Exec.rawNodes run` lists every point at which `Evm.step` was taken during the execution
  `run`, in order, the points inside the frames below it included.
-/

open Jaune

namespace QuietTransfer

/-- The first four bytes of a call of `transfer(address,uint256)`. -/
def transfer : Bytes := [0xa9, 0x05, 0x9c, 0xbb]

/-- The first four bytes of a call of `transferFrom(address,address,uint256)`. -/
def transferFrom : Bytes := [0x23, 0xb8, 0x72, 0xdd]

/-- The calldata selects one of the two functions. Nothing is asked of the bytes after the
first four: missing or malformed arguments are included. -/
def Selected (data : Bytes) : Prop :=
  data.take 4 = transfer ∨ data.take 4 = transferFrom

/-- The forks the rule speaks about: Prague, Osaka and the two blob-parameter forks after
Osaka. It says nothing about earlier forks or about Amsterdam. -/
def Covered (fork : Fork) : Prop :=
  fork = .prague ∨ fork = .osaka ∨ fork = .bpo1 ∨ fork = .bpo2

/-- At this point of an execution the instruction starts a message: a call of any kind or a
creation, to any address, with or without value. -/
def Calls (n : Exec.Deriv) : Prop :=
  ∃ frame resume pc, Evm.step ⟨n.pc, n.sevm, n.devm⟩ = .spawn frame resume pc

end QuietTransfer

open QuietTransfer in
/-- **quiet-transfer.** Take any message that runs `code` and whose calldata begins with the
selector of `transfer` or of `transferFrom`. Take any execution of the frame that the machine
starts for it, whatever its outcome. Then no instruction of that execution starts a message.

Caller, value, gas, depth, static or not, the account the code runs for, the world state and
the block are arbitrary.

The calldata is shorter than 2^256 bytes, as all calldata is. The model's CALLDATASIZE
wraps at 2^256, so without this bound a message that cannot exist could reach the code path
for calldata shorter than four bytes. -/
def QuietTransfer (code : ByteArray) : Prop :=
  ∀ (msg : Msg) (out : Execution) (run : Exec 0 (initSevm msg) (initDevm msg) out),
    msg.code = code → Covered msg.benv.stat.fork →
    msg.data.length < 2 ^ 256 → Selected msg.data →
    ∀ n ∈ Exec.rawNodes run, ¬ Calls n

import Jaune.ExecChronology

/-!
# exact-transfer

"After a successful `transfer`, the caller's balance is lower by exactly the amount, the
recipient's balance is higher by exactly the amount when it has room for it, and nothing else
in the world state has changed."

A lending market asks this of a token: "The token balance of the sender (resp. receiver)
should decrease (resp. increase) by exactly the given amount." A wallet that shows a call
before the user signs it asks: "the tokens and ether that move are exactly the displayed
amount, from the caller, to the displayed recipient."

The rule uses the definitions of Jaune, the model of the EVM, and nothing else: no lifted
program, no certificate, no proof library, no particular token.

What a reader needs from the model:

* `Msg` is a message: the code to run, the calldata, caller, value, gas, the remaining call
  depth, the static flag, the block and the world state. `msg.currentTarget` is the account
  the code runs for: its storage is the storage that SLOAD and SSTORE use.
* `initSevm msg` and `initDevm msg` are the frame that the machine starts for a message: the
  part that stays fixed while the frame runs, and the first machine state, with the world
  state of the message. Every frame of the model that runs code starts this way.
* `Exec pc s d (.ok post)` is an execution of one frame that ends without an error: with
  STOP, RETURN or SELFDESTRUCT, or after the last byte of the code. `post` is the machine
  state at that point: `post.output` is what the frame returns.
* `d.getStorVal owner key` is the word at `key` in the storage of the account `owner`.
  `d.getAcct a` is the account `a` with its nonce, its ether balance `bal` and its code.
  `d.world.transientStorage` is the storage of TSTORE and TLOAD, for all accounts.
  `d.accountsToDelete` are the accounts that SELFDESTRUCT has marked for removal at the end
  of the transaction.
* `Bytes.keccak` is Keccak-256, a function that Lean's kernel can compute.
-/

open Jaune

namespace ExactTransfer

/-- The first four bytes of a call of `transfer(address,uint256)`. -/
def transfer : Bytes := [0xa9, 0x05, 0x9c, 0xbb]

/-- The first four bytes of a call of `balanceOf(address)`. -/
def balanceOf : Bytes := [0x70, 0xa0, 0x82, 0x31]

/-- The forks the rule speaks about: Prague, Osaka and the two blob-parameter forks after
Osaka. It says nothing about earlier forks or about Amsterdam. -/
def Covered (fork : Fork) : Prop :=
  fork = .prague ∨ fork = .osaka ∨ fork = .bpo1 ∨ fork = .bpo2

/-- The 32 bytes of the calldata from byte `i` on, as a word. Bytes after the end of the
calldata count as zero. This is what CALLDATALOAD reads. -/
def argument (data : Bytes) (i : Nat) : B256 := Bytes.toB256 (data.sliceD i 32 0)

/-- The first argument as an address: the low 160 bits of the word at byte 4. The upper 96
bits are not looked at. In `balanceOf` it is the account asked about, in `transfer` the
recipient. -/
def account (data : Bytes) : Adr := (argument data 4).toAdr

/-- The second argument of `transfer` as a number: the word at byte 36. -/
def amount (data : Bytes) : Nat := (argument data 36).toNat

/-- Where the balance of `holder` is kept: the storage key that Solidity gives `m[holder]`
for a `mapping(address => uint256) m` declared at slot `base`. It is the Keccak-256 of 64
bytes: the address as a 32-byte word, then `base`. -/
def slot (base : B256) (holder : Adr) : B256 := (holder.toB256.toBytes ++ base.toBytes).keccak

/-- The storage key of the caller's balance. -/
def sender (base : B256) (msg : Msg) : B256 := slot base msg.caller

/-- The storage key of the recipient's balance. -/
def receiver (base : B256) (msg : Msg) : B256 := slot base (account msg.data)

/-- The word at `key` in the storage of the account the code runs for, as a number, when the
frame starts. -/
def before (msg : Msg) (key : B256) : Nat :=
  ((initDevm msg).getStorVal msg.currentTarget key).toNat

/-- The same word when the frame has ended. -/
def after (msg : Msg) (post : Devm) (key : B256) : Nat :=
  (post.getStorVal msg.currentTarget key).toNat

/-- **What `balanceOf` answers.** Every successful call of `balanceOf` returns 32 bytes: the
word at the key of the account asked about, as the storage held it when the frame started.
This is what makes the words at `slot base` the balances that a market or a wallet reads. -/
def Reads (code : ByteArray) (base : B256) : Prop :=
  ∀ (msg : Msg) (post : Devm) (_ : Exec 0 (initSevm msg) (initDevm msg) (.ok post)),
    msg.code = code → Covered msg.benv.stat.fork →
    msg.data.length < 2 ^ 256 → msg.data.take 4 = balanceOf →
    post.output =
      ((initDevm msg).getStorVal msg.currentTarget (slot base (account msg.data))).toBytes

/-- **The two balances after a transfer.**

`apart`: the caller's balance and the recipient's are two words. Then the caller's is lower by
exactly the amount, as numbers: it was at least the amount. The recipient's is higher by
exactly the amount, as numbers, when the sum is below 2^256. When the sum is 2^256 or more
the rule says nothing about the recipient's word.

`same`: the two are one word. That is so when the caller is the recipient. It would also be
so for two addresses whose 64 bytes Keccak-256 maps to one value. Then the word is unchanged,
and it was at least the amount. -/
structure Paid (base : B256) (msg : Msg) (post : Devm) : Prop where
  apart : sender base msg ≠ receiver base msg →
    after msg post (sender base msg) + amount msg.data = before msg (sender base msg) ∧
    (before msg (receiver base msg) + amount msg.data < 2 ^ 256 →
      after msg post (receiver base msg) = before msg (receiver base msg) + amount msg.data)
  same : sender base msg = receiver base msg →
    amount msg.data ≤ before msg (sender base msg) ∧
    after msg post (sender base msg) = before msg (sender base msg)

/-- **Everything else after a transfer.**

`rest`: every other word in the storage of the account the code runs for is unchanged:
other balances, allowances, the total supply, anything else the token keeps.

`foreign`: the storage of every other account is unchanged.

`accounts`: every account has the nonce, the ether balance and the code it had. So the
frame has moved no ether, created no account and installed no code.

`transient`: the transient storage of every account is unchanged.

`deletions`: the frame has marked no account for removal. -/
structure Untouched (base : B256) (msg : Msg) (post : Devm) : Prop where
  rest : ∀ key, key ≠ sender base msg → key ≠ receiver base msg →
    post.getStorVal msg.currentTarget key = (initDevm msg).getStorVal msg.currentTarget key
  foreign : ∀ owner key, owner ≠ msg.currentTarget →
    post.getStorVal owner key = (initDevm msg).getStorVal owner key
  accounts : ∀ a, (post.getAcct a).nonce = ((initDevm msg).getAcct a).nonce ∧
    (post.getAcct a).bal = ((initDevm msg).getAcct a).bal ∧
    (post.getAcct a).code = ((initDevm msg).getAcct a).code
  transient : post.world.transientStorage = (initDevm msg).world.transientStorage
  deletions : post.accountsToDelete = (initDevm msg).accountsToDelete

/-- **What `transfer` does.** Every successful call of `transfer` leaves the two balances as
`Paid` says and everything else as `Untouched` says. The recipient and the amount are read
from the calldata as CALLDATALOAD reads them, so calldata shorter than 68 bytes counts with
zeros after its end. -/
def Moves (code : ByteArray) (base : B256) : Prop :=
  ∀ (msg : Msg) (post : Devm) (_ : Exec 0 (initSevm msg) (initDevm msg) (.ok post)),
    msg.code = code → Covered msg.benv.stat.fork →
    msg.data.length < 2 ^ 256 → msg.data.take 4 = transfer →
    Paid base msg post ∧ Untouched base msg post

end ExactTransfer

open ExactTransfer in
/-- **exact-transfer.** The token keeps its balances in a Solidity mapping from addresses to
numbers, at some slot `base`. `balanceOf` answers from that mapping. Take any message that
runs `code` and whose calldata begins with the selector of `transfer`. Take any execution of
the frame that the machine starts for it and that ends without an error. Then the balance of
the caller is lower by exactly the amount; the balance of the recipient is higher by exactly
the amount, when it has room for it; and nothing else in the world state has changed: no
other word of the token's storage, no storage of another account, no ether balance, no
nonce, no code, no transient storage.

`base` is found by the proof. The rule does not name it.

Caller, value, gas, depth, static or not, the account the code runs for, the world state and
the block are arbitrary. The frame can be the first of a transaction or a call inside one.

The calldata is shorter than 2^256 bytes, as all calldata is. The model's CALLDATASIZE
wraps at 2^256, so without this bound a message that cannot exist could reach the code path
for calldata shorter than four bytes. -/
def ExactTransfer (code : ByteArray) : Prop :=
  ∃ base : B256, Reads code base ∧ Moves code base

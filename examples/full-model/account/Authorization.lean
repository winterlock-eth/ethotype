import Blanc.Lift.CheckFast
import Blanc.Lift.Check
import Blanc.Lift.WalkKitSupport
import Blanc.Lift.MutableCallPost
import OwnerEvm.Norm
import OwnerEvm.Steps
import Blanc.Lift.Ecrecover
import Blanc.Lift.RuntimeInstall

/-!
A copy of `experiments/evm-lift/Properties/Authorization.lean`: the statement of the wallet
theorem as it was first written. Changed for this folder: the imports. Nothing else.
-/

/- The payment rule is independent of the particular account bytecode. -/
open Jaune Blanc Blanc.Lift
namespace Payment

def message (s : Sevm) (nonce : B256) : Bytes :=
  [0x19, 0x00] ++ s.currentTarget.toBytes ++ s.benvStat.chainId.toB256.toBytes ++
  nonce.toBytes ++ (Sevm.dataWord s 0).toBytes ++ (Sevm.dataWord s 32).toBytes

def request (s : Sevm) (nonce : B256) : Bytes :=
  (message s nonce).keccak.toBytes ++ s.data.sliceD 64 96 0

-- Address 1 must dispatch directly to the fork's precompile.
def Direct (b : Devm) : Prop := getDelegatedCodeAddress (b.getCode 1) = none

-- The recipient can run arbitrary code. Specify the state at handoff.
def Sent (s : Sevm) (post : Devm) (nonce : B256) : Prop :=
  ∃ (parent child : Devm) (slot : Xlot) (gas : Nat) (target : Adr) (code : ByteArray) (dp : Bool),
    Xlot.Filled slot ∧
    (parent.getStorVal s.currentTarget 2).toNat = nonce.toNat + 1 ∧
    ProcessMessage
      (callMsg s parent gas (Sevm.dataWord s 32) s.currentTarget (Sevm.dataWord s 0).toAdr
        target true false [] code dp) slot (.ok child) ∧
    child.error.isSome = false ∧ post.state = child.state

def Authorized (s : Sevm) (b post : Devm) : Prop :=
  let owner := b.getStorVal s.currentTarget 0
  let nonce := b.getStorVal s.currentTarget 2
  s.data.length = 160 ∧ owner ≠ 0 ∧ ecrecoverOutput (request s nonce) = owner.toBytes ∧ Sent s post nonce

def Outcome (s : Sevm) (b post : Devm) : Prop :=
  if s.data.length = 0 then post.state = b.state else Authorized s b post

-- The two inputs are the authenticated storage word and the wallet address.
def property (runtime : ByteArray) (primary expected : Nat) : Prop :=
  expected ≠ 0 ∧ primary = expected ∧
  ∀ (s : Sevm) (b post : Devm), s.code = runtime →
    (b.getStorVal s.currentTarget 0).toNat = primary →
    (b.stack = [] ∧ b.memory = .empty) → CoveredFork s.benvStat.fork →
    s.data.length < 2^256 → Direct b → Exec 0 s b (.ok post) → Outcome s b post

end Payment

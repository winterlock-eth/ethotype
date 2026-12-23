import Properties.Authorization

open Jaune Blanc Blanc.Lift
namespace Payment

-- A positive, funded transfer to an ordinary, distinct, code-free address.
-- Conditions on entry to the account frame, before its first instruction.
def Ready (s : Sevm) (b : Devm) : Prop :=
  Sevm.dataWord s 32 ≠ 0 ∧
  (¬ b.getBal s.currentTarget < Sevm.dataWord s 32) ∧
  (Sevm.dataWord s 0).toAdr ≠ s.currentTarget ∧
  b.getCode (Sevm.dataWord s 0).toAdr = ByteArray.empty ∧
  s.benvStat.rules.isPrecomp (Sevm.dataWord s 0).toAdr = false ∧
  (b.getBal (Sevm.dataWord s 0).toAdr).toNat + (Sevm.dataWord s 32).toNat < 2^256 ∧
  s.depth ≠ 0 ∧
  s.isStatic = false ∧
  b.error = none ∧
  75000 ≤ b.gasLeft ∧
  b.gasLeft < 2^256 ∧
  s.data.length = 160 ∧
  (b.getStorVal s.currentTarget 2).toNat + 1 < 2^256 ∧
  ecrecoverOutput (request s (b.getStorVal s.currentTarget 2)) = (b.getStorVal s.currentTarget 0).toBytes

def Paid (s : Sevm) (b post : Devm) : Prop :=
  let nonce := b.getStorVal s.currentTarget 2
  let updated := b.state.setStorVal s.currentTarget 2 (1 + nonce)
  post.error = none ∧ ∃ mid, updated.subBal s.currentTarget (Sevm.dataWord s 32) = some mid ∧
    post.state = mid.addBal (Sevm.dataWord s 0).toAdr (Sevm.dataWord s 32)

def Credited (s : Sevm) (b post : Devm) : Prop :=
  let recipient := (Sevm.dataWord s 0).toAdr
  (post.getBal recipient).toNat = (b.getBal recipient).toNat + (Sevm.dataWord s 32).toNat

def Live (s : Sevm) (b : Devm) : Prop :=
  ∃ post, Nonempty (Exec 0 s b (.ok post)) ∧ Paid s b post ∧ Credited s b post ∧
    ∀ result, Exec 0 s b result → result = .ok post

-- The safety rule applies to every successful execution. The forward
-- direction additionally constructs success for the supported withdrawal.
def spending (runtime : ByteArray) (primary expected : Nat) : Prop :=
  property runtime primary expected ∧
  ∀ (s : Sevm) (b : Devm), s.code = runtime →
    (b.getStorVal s.currentTarget 0).toNat = primary →
    (b.stack = [] ∧ b.memory = .empty) → CoveredFork s.benvStat.fork →
    Direct b → Ready s b → Live s b

end Payment

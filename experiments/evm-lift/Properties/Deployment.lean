import Properties.Withdrawal

open Jaune Blanc Blanc.Lift
namespace Deployment

-- Exact factory runtime and constructor template. Both are part of the rule.
def factory : ByteArray := ⟨#[
  0x5f, 0x35, 0x60, 0x20, 0x36, 0x03, 0x80, 0x60, 0x20, 0x5f,
  0x37, 0x5f, 0x5f, 0xf5, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]⟩

def header (a b : Adr) : Bytes :=
  [0x73] ++ a.toBytes ++ [0x5f,0x55,0x73] ++ b.toBytes ++
  [0x60,1,0x55,0x60,0x75,0x80,0x60,0x38,0x5f,0x39,0x5f,0xf3]

def init (r : ByteArray) (a b : Adr) := header a b ++ r.toList

def target (s : Sevm) (salt : B256) (r : ByteArray) (a b : Adr) : Adr :=
  create2NewAddress s.currentTarget salt (init r a b)

-- Inputs to the factory frame. The predicted address may already have funds.
def Ready (s : Sevm) (d : Devm) (salt : B256) (r : ByteArray) (a b : Adr) : Prop :=
  let t := target s salt r a b
  s.code = factory ∧ s.data = salt.toBytes ++ init r a b ∧
  CoveredFork s.benvStat.fork ∧ s.isStatic = false ∧ s.depth ≠ 0 ∧
  d.stack = [] ∧ d.memory = Mem.empty ∧ d.error = none ∧ 110000 ≤ d.gasLeft ∧
  (d.state.get s.currentTarget).nonce ≠ UInt64.max ∧
  t ≠ s.currentTarget ∧ (d.state.get t).nonce = 0 ∧ (d.state.get t).code.size = 0

def Installed (d post : Devm) (t : Adr) (r : ByteArray) (a b : Adr) : Prop :=
  post.error = none ∧ post.output = t.toB256.toBytes ∧ post.getCode t = r ∧
  post.getStor t = (Stor.empty.set 0 a.toB256).set 1 b.toB256 ∧
  post.getBal t = d.getBal t

def Deploys (r : ByteArray) : Prop :=
  ∀ (s : Sevm) (d : Devm) (salt : B256) (a b : Adr), Ready s d salt r a b →
    ∃ post, Nonempty (Exec 0 s d (.ok post)) ∧ Installed d post (target s salt r a b) r a b ∧
      ∀ result, Exec 0 s d result → result = .ok post

-- The same runtime is bound in the deployment and payment guarantees.
def lifecycle (r : ByteArray) (primary expected : Nat) : Prop :=
  Deploys r ∧ Payment.spending r primary expected

end Deployment

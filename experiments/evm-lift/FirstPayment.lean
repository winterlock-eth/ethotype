import Properties.Deployment

open Jaune Blanc Blanc.Lift
namespace Deployment

-- A consumer can derive this directly from the exported rule. The later
-- frame reads its code and storage from the deployed account. No independent
-- assumptions about the deployed program, owner or initial nonce are needed.
theorem firstPayment {r : ByteArray} {a b : Adr} {expected : Nat}
    (checked : lifecycle r a.toB256.toNat expected)
    {s : Sevm} {d : Devm} {salt : B256} (ready : Ready s d salt r a b) :
    ∃ post, Nonempty (Exec 0 s d (.ok post)) ∧ Installed d post (target s salt r a b) r a b ∧
      ∀ (call : Sevm) (pre : Devm), call.currentTarget = target s salt r a b →
        call.code = pre.getCode call.currentTarget →
        pre.getCode call.currentTarget = post.getCode call.currentTarget →
        pre.getStor call.currentTarget = post.getStor call.currentTarget →
        pre.stack = [] ∧ pre.memory = .empty → CoveredFork call.benvStat.fork →
        Payment.Direct pre → Payment.Ready call pre →
        pre.getStorVal call.currentTarget 2 = 0 ∧ Payment.Live call pre := by
  obtain ⟨post, run, installed, _⟩ := checked.1 s d salt a b ready
  refine ⟨post, run, installed, ?_⟩
  intro call pre address direct code storage fresh fork dispatch request
  have image : call.code = r := by rw [direct, code, address, installed.2.2.1]
  have slots : pre.getStor call.currentTarget = (Stor.empty.set 0 a.toB256).set 1 b.toB256 :=
    storage.trans (by rw [address]; exact installed.2.2.2.1)
  have read (k : B256) : pre.getStorVal call.currentTarget k =
      (if 1 = k then b.toB256 else if 0 = k then a.toB256 else Stor.empty.get k) := by
    change (pre.getStor call.currentTarget).get k = _
    rw [slots, Stor.get_set_ite, Stor.get_set_ite]
  have owner : pre.getStorVal call.currentTarget 0 = a.toB256 := by
    rw [read, ite_eq_right (by decide), ite_eq_left rfl]
  refine ⟨?_, checked.2.2 call pre image (by rw [owner]) fresh fork dispatch request⟩
  rw [read, ite_eq_right (by decide), ite_eq_right (by decide)]
  rfl

#print axioms firstPayment
end Deployment

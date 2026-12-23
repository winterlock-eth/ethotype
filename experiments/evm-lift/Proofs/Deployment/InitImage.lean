import Properties.Deployment
import OwnerEvm.Fwd
open Jaune Blanc Blanc.Lift OwnerEvm
namespace Deployment
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

def image (r : ByteArray) (a b : Adr) : ByteArray := ⟨⟨init r a b⟩⟩

def body (a b : Adr) : SFunc :=
    (.next (.push a.toBytes (by change 20 ≤ 32; decide))
    (.next (.push [] (by decide))
    (.next (.reg .sstore)
    (.next (.push b.toBytes (by change 20 ≤ 32; decide))
    (.next (.push [0x01] (by decide))
    (.next (.reg .sstore)
    (.next (.push [0x75] (by decide))
    (.next (.reg (.dup 0))
    (.next (.push [0x38] (by decide))
    (.next (.push [] (by decide))
    (.next (.reg .codecopy)
    (.next (.push [] (by decide)) (.last .return_)))))))))))))

def plan (a b : Adr) : Cert := [(⟨0, [], 0⟩, body a b)]


private def Good (c : ByteArray) (es : List Entry) (pc : Nat) (a : List AVal) (f : SFunc) :=
  checkNode c es 0 pc a f = true ∧ jumpsOkNode c es f a = true

private theorem next {c es pc a n f} (a' : List AVal) (pc' : Nat)
    (bytes : bytesAt c pc (Ninst.toBytes n) = true) (free : Ninst.pcFree n = true)
    (transfer : absNinst n a = some a') (size : pc + n.size = pc')
    (rest : Good c es pc' a' f) : Good c es pc a (.next n f) := by
  constructor
  · rw [checkNode, bytes, free, transfer, size]
    exact rest.1
  · rw [jumpsOkNode, transfer]
    exact rest.2

theorem checked (r : ByteArray) (a b : Adr) :
    Cert.check (image r a b) (plan a b) = true ∧ Cert.jumpsOk (image r a b) (plan a b) = true := by
  have p0 : bytesAt (image r a b) 0 (0x73 :: a.toBytes) = true := by
    unfold bytesAt
    rw [decide_eq_true_eq]
    rfl
  have p23 : bytesAt (image r a b) 23 (0x73 :: b.toBytes) = true := by
    unfold bytesAt
    rw [decide_eq_true_eq]
    rfl

  suffices Good (image r a b) (plan a b).entries 0 [] (body a b) by
    simp only [Good, plan] at this
    simp only [Cert.check, Cert.jumpsOk, plan, List.all_cons, List.all_nil, this.1, this.2]
    exact ⟨rfl,rfl⟩
  unfold body
  refine next [.const (Bytes.toB256 a.toBytes)] 21 p0 rfl rfl rfl ?_
  refine next [.const 0, .const (Bytes.toB256 a.toBytes)] 22 rfl rfl rfl rfl ?_
  refine next [] 23 rfl rfl rfl rfl ?_
  refine next [.const (Bytes.toB256 b.toBytes)] 44 p23 rfl rfl rfl ?_
  refine next [.const 1, .const (Bytes.toB256 b.toBytes)] 46 rfl rfl rfl rfl ?_
  refine next [] 47 rfl rfl rfl rfl ?_
  refine next [.const 117] 49 rfl rfl rfl rfl ?_
  refine next [.const 117, .const 117] 50 rfl rfl rfl rfl ?_
  refine next [.const 56, .const 117, .const 117] 52 rfl rfl rfl rfl ?_
  refine next [.const 0, .const 56, .const 117, .const 117] 53 rfl rfl rfl rfl ?_
  refine next [.const 117] 54 rfl rfl rfl rfl ?_
  refine next [.const 0, .const 117] 55 rfl rfl rfl rfl ?_
  exact ⟨rfl, rfl⟩

theorem word (a : Adr) : Bytes.toB256 a.toBytes = a.toB256 := by
  have e : a.toB256.toBytes = [0,0,0,0,0,0,0,0,0,0,0,0] ++ a.toBytes := by
    have hi : (a.1.toUInt64 >>> 32).toUInt32 = 0 := by
      rw [← UInt32.toNat_inj, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight]
      change (a.1.toNat >>> 32) % 4294967296 = 0
      rw [Nat.shiftRight_eq_zero _ _ (UInt32.toNat_lt a.1)]
    simp only [Adr.toBytes, Adr.toB256, B256.toBytes, B128.toBytes, UInt64.toBytes,
      hi, UInt32.toUInt32_toUInt64]
    rfl
  have h := B256.toB256_toBytes a.toB256
  rw [e] at h
  exact h

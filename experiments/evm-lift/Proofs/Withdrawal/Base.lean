import Properties.Withdrawal
import OwnerEvm.Fwd
import Proofs.Authorization.Recovery
open Jaune Blanc Blanc.Lift OwnerEvm Blanc.Lift.PccSingle
namespace Payment
set_option maxHeartbeats 1500000
theorem jumps : Cert.jumpsOk code cert = true := by decide +kernel
#print axioms jumps

def Finishes (s : Sevm) (d : Devm) (f : SFunc) (Q : Devm → Prop) : Prop :=
  ∃ post, SFunc.RunExact cert.prog s d f (.halted post) ∧ Q post

variable {s : Sevm} {b : Devm} {M : Mem} {G : Nat} {S : List B256} {f : SFunc} {Q : Devm → Prop}

theorem Ready.positive (h : Ready s b) : Sevm.dataWord s 32 ≠ 0 := h.1
theorem Ready.funded (h : Ready s b) : ¬ b.getBal s.currentTarget < Sevm.dataWord s 32 := h.2.1
theorem Ready.distinct (h : Ready s b) : (Sevm.dataWord s 0).toAdr ≠ s.currentTarget := h.2.2.1
theorem Ready.plain (h : Ready s b) : b.getCode (Sevm.dataWord s 0).toAdr = ByteArray.empty := h.2.2.2.1
theorem Ready.ordinary (h : Ready s b) : s.benvStat.rules.isPrecomp (Sevm.dataWord s 0).toAdr = false := h.2.2.2.2.1
theorem Ready.fits (h : Ready s b) : (b.getBal (Sevm.dataWord s 0).toAdr).toNat + (Sevm.dataWord s 32).toNat < 2^256 := h.2.2.2.2.2.1
theorem Ready.depth (h : Ready s b) : s.depth ≠ 0 := h.2.2.2.2.2.2.1
theorem Ready.dynamic (h : Ready s b) : s.isStatic = false := h.2.2.2.2.2.2.2.1
theorem Ready.clean (h : Ready s b) : b.error = none := h.2.2.2.2.2.2.2.2.1
theorem Ready.budget (h : Ready s b) : 75000 ≤ b.gasLeft := h.2.2.2.2.2.2.2.2.2.1
theorem Ready.bounded (h : Ready s b) : b.gasLeft < 2^256 := h.2.2.2.2.2.2.2.2.2.2.1
theorem Ready.length (h : Ready s b) : s.data.length = 160 := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem Ready.nextNonce (h : Ready s b) : (b.getStorVal s.currentTarget 2).toNat + 1 < 2^256 := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem Ready.signed (h : Ready s b) : ecrecoverOutput (request s (b.getStorVal s.currentTarget 2)) = (b.getStorVal s.currentTarget 0).toBytes := h.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem back {x y : Devm} {t : SFunc}
    (step : ∀ p, SFunc.RunExact cert.prog s x t (.halted p) →
      SFunc.RunExact cert.prog s y f (.halted p))
    (h : Finishes s x t Q) : Finishes s y f Q :=
  let ⟨p, path, done⟩ := h
  ⟨p, step p path, done⟩

theorem splitGas (c : Nat) (hc : c ≤ G)
    (k : ∀ g, G = g + c → Finishes s (St b S M (g+c)) f Q) :
    Finishes s (St b S M G) f Q := by
  have h := k (G-c) (by omega)
  rwa [Nat.sub_add_cancel hc] at h

theorem load {key : B256} (fork : CoveredFork s.benvStat.fork) (gas : 2100 ≤ G)
    (room : S.length < 1024)
    (k : ∀ g, g ≤ G → G ≤ g + 2100 →
      Finishes s (St (afterSload s b key) (b.getStorVal s.currentTarget key :: S) M g) f Q) :
    Finishes s (St b (key :: S) M G) (.next (.reg .sload) f) Q := by
  have limit := sload_le s b key
  refine splitGas (sloadCost s b key) (by omega) fun g hg => ?_
  exact back (fun _ h => rx_sload_selC fork rfl room h) (k g (by omega) (by omega))

theorem save {key val : B256} (fork : CoveredFork s.benvStat.fork) (mutable : s.isStatic = false)
    (gas : 24401 ≤ G)
    (k : ∀ g, g ≤ G → G ≤ g + 22100 →
      Finishes s (St (afterSstore s b key val) S M g) f Q) :
    Finishes s (St b (key :: val :: S) M G) (.next (.reg .sstore) f) Q := by
  have limit := sstore_le s b key val
  refine splitGas (sstoreCost s b key val) (by omega) fun g hg => ?_
  refine back (fun _ h => rx_sstoreC fork rfl (by unfold gCallStipend; omega) mutable h) ?_
  exact k g (by omega) (by omega)

macro "walkP " n:num : tactic => `(tactic| iterate $n
  refine Payment.back (fun _ h => by ostep; exact h) ?_)
macro "stepP " t:term : tactic => `(tactic| refine Payment.back (fun _ h => $t h) ?_)
macro "payP " c:term : tactic => `(tactic| refine Payment.splitGas $c (by omega) fun _ _ => ?_)

theorem read_state (s : Sevm) (b : Devm) (k : B256) :
    (afterSload s b k).state = b.state := by unfold afterSload; split <;> rfl

theorem read_error (s : Sevm) (b : Devm) (k : B256) :
    (afterSload s b k).error = b.error := by unfold afterSload; split <;> rfl

theorem write_state (s : Sevm) (b : Devm) (k v : B256) :
    (afterSstore s b k v).state = b.state.setStorVal s.currentTarget k v := by
  unfold afterSstore
  split <;> rfl

theorem write_error (s : Sevm) (b : Devm) (k v : B256) :
    (afterSstore s b k v).error = b.error := by unfold afterSstore; split <;> rfl

end Payment

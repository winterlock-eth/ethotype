import Proofs.Withdrawal.Send

open Jaune Blanc Blanc.Lift OwnerEvm Blanc.Lift.PccSingle
namespace Payment
set_option maxHeartbeats 140000
variable {s : Sevm} {b origin : Devm} {M : Mem} {G : Nat}

private theorem next_ne {n : B256} (h : n.toNat + 1 < 2^256) : (1 : B256) + n ≠ 0 := by
  intro eq
  have hh := congrArg B256.toNat eq
  rw [B256.toNat_add, B256.toNat_one, Nat.lo, B256.toNat_zero] at hh
  omega

private theorem eqFlag {x y : B256} (h : x = y) :
    B256.eqCheck (B256.eqCheck x y) 0 = 0 := by
  subst y
  simp [B256.eqCheck]

private theorem isNotZero {x : B256} (h : x ≠ 0) : B256.eqCheck x 0 = 0 := by
  simp [B256.eqCheck,h]

theorem advance (fork : CoveredFork s.benvStat.fork) (ready : Ready s origin)
    (gas : 63000 ≤ G) (bound : G < 2^256) (hb : b.state = origin.state) (clean : b.error = none) :
    Finishes s (St b [] M G) t_0057_c0 (Paid s origin) := by
  have nonce : b.getStorVal s.currentTarget 2 = origin.getStorVal s.currentTarget 2 := by
    unfold Devm.getStorVal Devm.getAcct
    rw [hb]
  have inc := next_ne ready.nextNonce
  unfold t_0057_c0
  payP 3
  walkP 1
  refine load fork (by omega) (by wroom) fun g _ _ => ?_
  payP 12
  walkP 4
  refine save fork ready.dynamic (by omega) fun g' _ _ => ?_
  payP 16
  walkP 2
  stepP rx_bz (isNotZero (show (1 : B256) + b.getStorVal s.currentTarget 2 ≠ 0 by rw [nonce]; exact inc))
  apply send fork ready (by omega) (by omega)
  · rw [afterSstore_getCode,afterSload_getCode]
    unfold Devm.getCode Devm.getAcct
    rw [hb]
    exact ready.plain
  · rw [afterSstore_getBal]
    unfold Devm.getBal Devm.getAcct
    rw [read_state, hb]
    exact ready.funded
  · rw [write_error,read_error,clean]
  · rw [write_state,read_state,hb]
    exact congrArg (fun n => origin.state.setStorVal s.currentTarget 2 (1+n)) nonce

theorem accept (fork : CoveredFork s.benvStat.fork) (ready : Ready s origin)
    (gas : 66000 ≤ G) (bound : G < 2^256) (hb : b.state = origin.state) (clean : b.error = none)
    (owner : origin.getStorVal s.currentTarget 0 ≠ 0)
    (size : M.size = 192)
    (signer : Bytes.toB256 (M.read 160 32).1 = origin.getStorVal s.currentTarget 0) :
    Finishes s (St b [] M G) t_0048_c0 (Paid s origin) := by
  have eq : b.getStorVal s.currentTarget 0 = origin.getStorVal s.currentTarget 0 := by
    unfold Devm.getStorVal Devm.getAcct
    rw [hb]
  have push := fork.rules_push0
  unfold t_0048_c0
  payP 25
  walkP 1
  stepP rx_mloadN (i' := 160) (v := origin.getStorVal s.currentTarget 0) rfl size (by decide) (by decide) signer (by decide)
  walkP 3
  stepP rx_bz (isNotZero owner)
  unfold t_0050_c0
  payP 2
  walkP 1
  refine load fork (by omega) (by wroom) fun _ _ _ => ?_
  payP 19
  walkP 3
  stepP rx_bz (eqFlag eq)
  exact advance fork ready (by omega) (by omega) ((read_state ..).trans hb) ((read_error ..).trans clean)
end Payment

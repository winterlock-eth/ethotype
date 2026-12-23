import Properties.Deployment
import Proofs.Deployment.FactoryRun
import Proofs.Deployment.Install
import Proofs.Withdrawal.Certificate

open Jaune Blanc Blanc.Lift
namespace Deployment
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

theorem deploys {r : ByteArray} (length : r.toList.length = 117)
    (firstByte : r.toList.head? ≠ some 0xEF) : Deploys r := by
  intro s d salt a b h
  obtain ⟨code, data, fork, mutable, depth, stack, memory, clean, gas, nonce, distinct, unused, blank⟩ := h
  let t := target s salt r a b
  let g := d.gasLeft - 32112
  let input := init r a b
  let parent := prepared s d g salt input
  have same : parent.state.get t = d.state.get t := by
    change (d.state.incrNonce s.currentTarget).get t = _
    unfold State.incrNonce
    exact State.setAccount_get_ne _ (Ne.symm distinct) _
  have fresh : Create2TargetNoCollision parent t :=
    ⟨by rw [same]; exact unused, by rw [same]; exact blank⟩
  have enough : 68000 ≤ except64th g := by unfold except64th; omega
  have tail : 10 ≤ g - except64th g := by unfold except64th; omega
  have len : input.length = 173 := by
    unfold input init
    rw [List.length_append, length]
    rfl
  obtain ⟨child, result, ok, runtime, storage, balance⟩ :=
    install (createMsg s parent (except64th g) 0 t input) (r := r) (a := a) (b := b)
      rfl rfl rfl rfl fork enough length firstByte
  obtain ⟨post, path, error, state, output⟩ :=
    factoryRun (g := g) fork mutable data len nonce depth fresh result ok tail
  have budget : g + 32112 = d.gasLeft := by omega
  rw [budget, ← St.self stack memory] at path
  -- Lean checks the factory bytes in the rule against the generated certificate.
  have exactCode : s.code = PccFactory.code := code
  obtain ⟨run⟩ := lift_exact PccFactory.cert_check (by decide +kernel) exactCode fork.shanghaiOnwards path
  refine ⟨post, ⟨run⟩, ⟨error.trans clean, output, ?_, ?_, ?_⟩, fun _ e => Exec.result_unique e run⟩
  · unfold Devm.getCode Devm.getAcct
    rw [state]
    exact runtime
  · unfold Devm.getStor Devm.getAcct
    rw [state]
    exact storage
  · unfold Devm.getBal Devm.getAcct
    rw [state]
    exact balance.trans (congrArg Acct.bal same)

theorem certificate (primary expected : Nat) :
    lifecycle PccSingle.code primary expected ↔ Payment.evaluate primary expected = true := by
  have deployment : Deploys PccSingle.code := deploys (by decide +kernel) (by decide +kernel)
  exact ⟨fun h => (Payment.spendCertificate primary expected).mp h.2,
    fun ok => ⟨deployment, (Payment.spendCertificate primary expected).mpr ok⟩⟩

#print axioms certificate
end Deployment

import Proofs.Lift
import Proofs.Deployment.InitImage
open Jaune Blanc Blanc.Lift OwnerEvm Blanc.Lift.PccFactory
namespace Deployment
set_option maxHeartbeats 1500000

set_option maxRecDepth 4096
def copied (input : Bytes) := Mem.empty.write 0 input

def prepared (s : Sevm) (d : Devm) (g : Nat) (salt : B256) (input : Bytes) :=
  create2Prepared s d [] (copied input) g 0 173 (create2NewAddress s.currentTarget salt input)

theorem factoryRun {s : Sevm} {d child : Devm} {g : Nat} {salt : B256} {input : Bytes}
    (fork : CoveredFork s.benvStat.fork) (mutable : s.isStatic = false)
    (data : s.data = salt.toBytes ++ input) (len : input.length = 173)
    (nonce : (d.state.get s.currentTarget).nonce ≠ UInt64.max) (depth : s.depth ≠ 0)
    (fresh : Create2TargetNoCollision (prepared s d g salt input) (create2NewAddress s.currentTarget salt input))
    (deploy : processCreateMessage (createMsg s (prepared s d g salt input)
      (except64th g) 0 (create2NewAddress s.currentTarget salt input) input) = .ok child)
    (ok : child.error = none) (tail : 10 ≤ g - except64th g) :
    ∃ post, SProg.RunExact cert.prog s (St d [] Mem.empty (g + 32112)) post ∧
      post.error = d.error ∧ post.state = child.state ∧
      post.output = (create2NewAddress s.currentTarget salt input).toB256.toBytes := by
  let addr := create2NewAddress s.currentTarget salt input
  have nonempty : input ≠ [] := by intro e; rw [e] at len; contradiction
  have size : (copied input).size = 192 :=
    Mem.size_write_of_size (n := 0) rfl (by decide) len
  have bytes : create2InitCode (copied input) 0 173 = input := by
    have read := Mem.read_write_zero Mem.empty nonempty
    rw [len] at read
    change ((Mem.empty.write 0 input).read 0 173).1 = input
    exact read
  have rules : s.benvStat.rules.op.create2 = true ∧ s.benvStat.rules.creation.initCodeLimit = true ∧
      s.benvStat.rules.gas.createAccess = 32000 ∧ s.benvStat.rules.code.maxInitCodeSize = 49152 :=
    fork.cases (motive := fun f => (Fork.ruleSet f).op.create2 = true ∧
      (Fork.ruleSet f).creation.initCodeLimit = true ∧ (Fork.ruleSet f).gas.createAccess = 32000 ∧
      (Fork.ruleSet f).code.maxInitCodeSize = 49152)
      ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl,rfl⟩
  have charge : create2ChargeH s (copied input) 0 173 = 32048 := by
    unfold create2ChargeH
    rw [size, rules.2.2.1, rules.2.1]
    rfl
  have step := create2_runCompiledH_of_nonce_code (sevm := s) (b := d) (S := [])
    (M := copied input) (G := g) (v := 0) (i := 0) (sz := 173) (salt := salt) (child := child)
    fork.rules_stateGas_none rules.1 (fun _ => by rw [rules.2.2.2]; decide)
    mutable (B256.not_lt.mpr (B256.zero_le _)) nonce depth
    (by rw [bytes]; exact fresh) (by rw [bytes]; exact deploy) ok (by decide)
  rw [bytes, charge] at step
  let d2 := incorporateChildOnSuccess (prepared s d g salt input) child []
  let m := (copied input).extends [(0,173)]
  let out := m.write 0 addr.toB256.toBytes
  let left := (g - except64th g + child.gasLeft) - 10
  have msize : m.size = 192 := by
    change memExtsSize (copied input).size [(0,173)] = 192
    rw [size]
    rfl
  have osize : out.size = 192 :=
    Mem.size_write_of_size msize (by decide) (B256.length_toBytes _)
  have after : create2Post (prepared s d g salt input) child addr =
      St d2 [addr.toB256] m (left + 10) := by
    have eq : left + 10 = g - except64th g + child.gasLeft := by omega
    rw [eq]
    rfl
  refine ⟨returnPost (St d2 [0,32] out left) 0 32 [], ⟨t_0000_c0, rfl, ?_⟩, rfl, rfl, ?_⟩
  · unfold t_0000_c0
    refine rx_push0 fork.rules_push0 (by wroom) ?_
    refine rx_calldataload (by wroom) ?_
    have word : Sevm.dataWord s 0 = salt := by
      have h := Bytes.sliceD_append_middle [] salt.toBytes input
      rw [List.nil_append, B256.length_toBytes] at h
      unfold Sevm.dataWord
      rw [data]
      exact (congrArg Bytes.toB256 h).trans (B256.toB256_toBytes _)
    rw [word]
    refine rx_push (w := 32) rfl (by wroom) ?_
    refine rx_calldatasize (by wroom) ?_
    rw [data, List.length_append, B256.length_toBytes, len]
    refine rx_sub' (v := 173) (by decide) (by wroom) ?_
    refine rx_dup (n := 0) rfl (by wroom) ?_
    refine rx_push (w := 32) rfl (by wroom) ?_
    refine rx_push0 fork.rules_push0 (by wroom) ?_
    refine rx_calldatacopy (M' := copied input) (c := 39) ?_ ?_ ?_
    · rw [St.extCost_eq rfl]; rfl
    · have h := Bytes.sliceD_append_middle salt.toBytes input []
      rw [List.append_nil, B256.length_toBytes, len] at h
      rw [data]
      exact congrArg (Mem.empty.write 0) h
    refine rx_push0 fork.rules_push0 (by wroom) ?_
    refine rx_push0 fork.rules_push0 (by wroom) ?_
    refine .next step ?_
    change SFunc.RunExact _ _ (create2Post (prepared s d g salt input) child addr) _ _
    rw [after]
    refine rx_push0 fork.rules_push0 (by wroom) ?_
    refine rx_mstore (M' := out) (c := 3) ?_ rfl ?_
    · rw [St.extCost_eq msize]; rfl
    refine rx_push (w := 32) rfl (by wroom) ?_
    refine rx_push0 fork.rules_push0 (by wroom) ?_
    exact rx_return_any rfl (by rw [St.extCost_eq osize]; rfl)
  · have read := Mem.read_write_zero m (ys := addr.toB256.toBytes) (by
      intro eq
      have h := B256.length_toBytes addr.toB256
      rw [eq] at h
      contradiction)
    rw [B256.length_toBytes] at read
    exact read
end Deployment

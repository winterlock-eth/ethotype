import Proofs.Deployment.InitImage
import Proofs.Withdrawal.Base
open Jaune Blanc Blanc.Lift OwnerEvm
namespace Deployment
set_option maxHeartbeats 1200000

theorem construct {s : Sevm} {d : Devm} {a b : Adr} {r : ByteArray} {G : Nat}
    (code : s.code = image r a b) (length : r.toList.length = 117)
    (fork : CoveredFork s.benvStat.fork) (mutable : s.isStatic = false) (gas : 68000 ≤ G) :
    ∃ raw, SProg.RunExact (plan a b).prog s (St d [] Mem.empty G) raw ∧
      raw.error = d.error ∧ raw.output = r.toList ∧ 23400 ≤ raw.gasLeft ∧
      raw.getStor s.currentTarget = ((d.getStor s.currentTarget).set 0 a.toB256).set 1 b.toB256 ∧
      raw.getBal s.currentTarget = d.getBal s.currentTarget := by
  let c0 := sstoreCost s d 0 a.toB256
  let d0 := afterSstore s d 0 a.toB256
  let c1 := sstoreCost s d0 1 b.toB256
  let d1 := afterSstore s d0 1 b.toB256
  have h0 : c0 ≤ 22100 := sstore_le ..
  have h1 : c1 ≤ 22100 := sstore_le ..
  let g := G - (c0 + c1 + 51)
  have spare : 23400 ≤ g := by omega
  have eq : G = g + 40 + c1 + 3 + 3 + c0 + 2 + 3 := by omega
  let window := s.code.sliceD 56 117 0
  let raw := (St d1 [] (Mem.empty.write 0 window) g).withOutput window
  refine ⟨raw, ⟨body a b, rfl, ?_⟩, ?_, ?_, spare, ?_, ?_⟩
  · rw [eq]
    unfold body
    refine rx_push (w := a.toB256) (word a) (by wroom) ?_
    refine rx_push0 fork.rules_push0 (by wroom) ?_
    refine rx_sstoreC (c := c0) fork rfl (by unfold gCallStipend; omega) mutable ?_
    refine rx_push (w := b.toB256) (word b) (by wroom) ?_
    refine rx_push (w := 1) rfl (by wroom) ?_
    refine rx_sstoreC (c := c1) fork rfl (by unfold gCallStipend; omega) mutable ?_
    exact push0RuntimeReturn_runExact (G := g) (size := 117) (offset := 56)
      fork.rules_push0 rfl rfl (by decide) (by decide)
  · change d1.error = _
    unfold d1 d0
    rw [Payment.write_error, Payment.write_error]
  · change s.code.sliceD 56 117 0 = _
    rw [code, ← length]
    exact creation_runtime_window (header a b) r
  · change d1.getStor s.currentTarget = _
    unfold d1 d0
    rw [afterSstore_getStor_self, afterSstore_getStor_self]
  · change d1.getBal s.currentTarget = _
    unfold d1 d0
    rw [afterSstore_getBal, afterSstore_getBal]

-- Include the balance in the settlement result so prefunding is covered.
theorem install (m : Msg) {r : ByteArray} {a b : Adr}
    (addr : m.codeAddress = none) (code : m.code = image r a b)
    (value : m.value = 0) (mutable : m.isStatic = false)
    (fork : CoveredFork m.benv.stat.fork) (gas : 68000 ≤ m.gas)
    (length : r.toList.length = 117) (firstByte : r.toList.head? ≠ some 0xEF) :
    ∃ post, processCreateMessage m = .ok post ∧ post.error = none ∧
      post.getCode m.currentTarget = r ∧
      post.getStor m.currentTarget = (Stor.empty.set 0 a.toB256).set 1 b.toB256 ∧
      post.getBal m.currentTarget = (m.benv.state.get m.currentTarget).bal := by
  let entry := processCreateMessage.msg m
  obtain ⟨raw, run, error, out, left, slots, bal⟩ :=
    construct (s := initSevm entry) (d := initDevm entry) code length fork mutable gas
  have none : raw.error = Option.none := error
  have deposit : raw.output.length * gasCodeDeposit ≤ raw.gasLeft := by
    rw [out, length]
    exact left
  have max : raw.output.length ≤ m.benv.stat.rules.code.maxCodeSize := by
    rw [out, length, covered_maxCodeSize fork]
    decide
  have ht := Msg.benvAfterTransfer_of_value_zero (show entry.value = 0 from value)
  have hc := checked r a b
  have result := liftCreate_postH hc.1 hc.2 m addr code fork.rules_stateGas_none ht run none
    (by rw [out]; exact firstByte) deposit max
  have facts := liftCreatePost_facts m.currentTarget
    (raw.recordTouch m.benv.stat.rules true m.currentTarget)
  have get := facts.2.2.1
  rw [Devm.recordTouch_state, Devm.recordTouch_output, out, byteArray_of_toList] at get
  refine ⟨_, result, facts.1.trans ((Devm.recordTouch_error _ _ _ _).trans none), ?_, ?_, ?_⟩
  · unfold Devm.getCode Devm.getAcct
    rw [get, Acct.clearIfEmpty_code]
  · have existsCode : r.size ≠ 0 := by
      rw [ByteArray.toList_eq_toList_data, Array.length_toList] at length
      change r.data.size ≠ 0
      omega
    have nonempty : ¬ ({ raw.state.get m.currentTarget with code := r } : Acct).Empty :=
      fun h => existsCode h.1
    unfold Devm.getStor Devm.getAcct
    rw [get, Acct.clearIfEmpty_stor, ite_eq_right nonempty]
    have empty : (initDevm entry).getStor (initSevm entry).currentTarget = Stor.empty :=
      processCreateMessage_msg_getStor_currentTarget m
    rw [empty] at slots
    exact slots
  · unfold Devm.getBal Devm.getAcct
    rw [get, Acct.clearIfEmpty_bal]
    exact bal.trans (congrFun (processCreateMessage_msg_bal_eq m) m.currentTarget)

#print axioms install
end Deployment

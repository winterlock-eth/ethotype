import Blanc.Lift.WalkKitSupport
import Blanc.Lift.WalkInvKit
import Blanc.Lift.ExactWalkSolc
import Blanc.Lift.MemMap

/-!
# What SLOAD, SSTORE, STOP and RETURN leave of the world

A proof about balances walks a path of the lifted program and meets SLOADs and SSTOREs. Blanc
names the machine state after each: `afterSload` and `afterSstore`. This file says what those
two leave of the world in the two relations a proof needs, so that a walk can chain them
without unfolding the model:

* `Kept d d'`: the same accounts, the same transient storage, the same accounts marked for
  removal. SLOAD keeps the world, and so do the instructions that touch only stack, memory
  and gas.
* `Stored owner key value d d'`: `d'` is `d` with one word written in the storage of `owner`,
  and the rest as `Kept` says.

It also has the end of a path: STOP and RETURN end a run in the world they are reached in.
-/

open Jaune Blanc Blanc.Lift

namespace Storage

/-- Two machine states with the same accounts, the same transient storage and the same
accounts marked for removal. -/
structure Kept (d d' : Devm) : Prop where
  accounts : ∀ a, d'.getAcct a = d.getAcct a
  transient : d'.world.transientStorage = d.world.transientStorage
  deletions : d'.accountsToDelete = d.accountsToDelete

theorem Kept.refl (d : Devm) : Kept d d := ⟨fun _ => rfl, rfl, rfl⟩

theorem Kept.trans {d d' d'' : Devm} (first : Kept d d') (second : Kept d' d'') : Kept d d'' :=
  ⟨fun a => (second.accounts a).trans (first.accounts a),
   second.transient.trans first.transient, second.deletions.trans first.deletions⟩

/-- SLOAD keeps the world: it adds a key to the set of accessed keys at most. -/
theorem kept_afterSload (sevm : Sevm) (b : Devm) (key : B256) : Kept b (afterSload sevm b key) :=
  ⟨fun a => afterSload_getAcct a, by unfold afterSload; split <;> rfl,
   afterSload_accountsToDelete⟩

/-- A change of stack, memory and gas keeps the world. -/
theorem kept_St (b : Devm) (S : List B256) (M : Mem) (G : Nat) : Kept b (St b S M G) :=
  ⟨fun _ => rfl, rfl, rfl⟩

/-- `d'` is `d` after one SSTORE in the storage of `owner`: that storage has `value` at `key`
and is otherwise as it was. No other storage has changed, and no account has another nonce,
ether balance or code. -/
structure Stored (owner : Adr) (key value : B256) (d d' : Devm) : Prop where
  own : d'.getStor owner = (d.getStor owner).set key value
  foreign : ∀ a, a ≠ owner → d'.getStor a = d.getStor a
  accounts : ∀ a, ∃ stor, d'.getAcct a = { d.getAcct a with stor := stor }
  transient : d'.world.transientStorage = d.world.transientStorage
  deletions : d'.accountsToDelete = d.accountsToDelete

/-- SSTORE stores: Blanc's state after an SSTORE is the state before with one word written. -/
theorem stored_afterSstore (sevm : Sevm) (b : Devm) (key value : B256) :
    Stored sevm.currentTarget key value b (afterSstore sevm b key value) :=
  ⟨afterSstore_getStor_self sevm b key value,
   fun a other => afterSstore_getStor_ne sevm b key value a other.symm,
   fun a => afterSstore_getAcct a, by unfold afterSstore; split <;> rfl,
   afterSstore_accountsToDelete sevm b key value⟩

/-- A write and then steps that keep the world. -/
theorem Stored.after {owner : Adr} {key value : B256} {d d' d'' : Devm}
    (stored : Stored owner key value d d') (kept : Kept d' d'') : Stored owner key value d d'' :=
  ⟨by show (d''.getAcct owner).stor = _; rw [kept.accounts]; exact stored.own,
   fun a other => by
    show (d''.getAcct a).stor = _; rw [kept.accounts]; exact stored.foreign a other,
   fun a => by rw [kept.accounts]; exact stored.accounts a,
   kept.transient.trans stored.transient, kept.deletions.trans stored.deletions⟩

/-- Steps that keep the world and then a write. -/
theorem Stored.before {owner : Adr} {key value : B256} {d d' d'' : Devm}
    (kept : Kept d d') (stored : Stored owner key value d' d'') : Stored owner key value d d'' :=
  ⟨by rw [stored.own]; show ((d'.getAcct owner).stor).set key value = _; rw [kept.accounts]; rfl,
   fun a other => by
    rw [stored.foreign a other]; show (d'.getAcct a).stor = _; rw [kept.accounts]; rfl,
   fun a => by obtain ⟨stor, same⟩ := stored.accounts a; exact ⟨stor, by rw [same, kept.accounts]⟩,
   stored.transient.trans kept.transient, stored.deletions.trans kept.deletions⟩

/-- The written word reads back. -/
theorem Stored.here {owner : Adr} {key value : B256} {d d' : Devm}
    (stored : Stored owner key value d d') : d'.getStorVal owner key = value := by
  show (d'.getStor owner).get key = _
  rw [stored.own]
  exact Stor.get_set_self _ _ _

/-- Every other word of that storage is as it was. -/
theorem Stored.there {owner : Adr} {key value : B256} {d d' : Devm}
    (stored : Stored owner key value d d') {probe : B256} (other : probe ≠ key) :
    d'.getStorVal owner probe = d.getStorVal owner probe := by
  show (d'.getStor owner).get probe = (d.getStor owner).get probe
  rw [stored.own]
  exact Stor.get_set_ne _ (Ne.symm other) _

/-- Every word of another storage is as it was. -/
theorem Stored.elsewhere {owner : Adr} {key value : B256} {d d' : Devm}
    (stored : Stored owner key value d d') {a : Adr} (other : a ≠ owner) (probe : B256) :
    d'.getStorVal a probe = d.getStorVal a probe := by
  show (d'.getStor a).get probe = (d.getStor a).get probe
  rw [stored.foreign a other]

/-- Nonce, ether balance and code of every account are as they were. -/
theorem Stored.fields {owner : Adr} {key value : B256} {d d' : Devm}
    (stored : Stored owner key value d d') (a : Adr) :
    (d'.getAcct a).nonce = (d.getAcct a).nonce ∧ (d'.getAcct a).bal = (d.getAcct a).bal ∧
      (d'.getAcct a).code = (d.getAcct a).code := by
  obtain ⟨stor, same⟩ := stored.accounts a
  rw [same]
  exact ⟨rfl, rfl, rfl⟩

/-- What a read finds in a world that was kept. -/
theorem Kept.word {d d' : Devm} (kept : Kept d d') (owner : Adr) (key : B256) :
    d'.getStorVal owner key = d.getStorVal owner key := by
  show ((d'.getAcct owner).stor).get key = ((d.getAcct owner).stor).get key
  rw [kept.accounts]

/-- LT answers zero: the second word is not above the first. -/
theorem le_of_ltCheck_zero {x y : B256} (zero : B256.ltCheck x y = 0) : y ≤ x := by
  rw [B256.le_iff_toNat_le_toNat]
  by_contra above
  have less : x < y := B256.lt_iff_toNat_lt_toNat.mpr (by omega)
  simp only [B256.ltCheck, less, ↓reduceIte] at zero
  exact absurd zero (by decide)

/-- A word written to memory reads back as its 32 bytes. -/
theorem read_written (μ : Mem) (n : Nat) (v : B256) :
    ((μ.write n v.toBytes).read n 32).1 = v.toBytes := by
  have word := (Mem.memWord_write_word μ n v).1
  have long : ((μ.write n v.toBytes).read n 32).1.length = 32 := by
    simp only [Mem.read, Array.sliceD_eq_map, List.length_map, List.length_range]
  unfold memWord at word
  rw [← Bytes.toBytes_toB256_of_length long, word]

variable {fs : List SFunc} {sevm : Sevm} {C : List Nat}

/-- STOP ends a successful run in the state it is reached in. -/
theorem halted_stop {d post : Devm}
    (run : SFunc.RunCut fs sevm C d (.last .stop) (.done (.halted post))) : post = d := by
  cases run with
  | last h =>
    simp only [Linst.Run, Linst.run] at h
    cases h
    rfl

/-- RETURN ends a successful run with the bytes of memory it names as the output, in the
world it is reached in. -/
theorem halted_return {b : Devm} {i sz : B256} {S : List B256} {M : Mem} {G : Nat} {post : Devm}
    (run : SFunc.RunCut fs sevm C (St b (i :: sz :: S) M G) (.last .return_)
      (.done (.halted post))) :
    post.output = (M.read i.toNat sz.toNat).1 ∧ Kept b post := by
  cases run with
  | last h =>
    simp only [Linst.Run, Linst.run] at h
    rw [show (St b (i :: sz :: S) M G).popToNat = .ok (i.toNat, St b (sz :: S) M G) from rfl] at h
    simp only [Except.bind_ok] at h
    rw [show (St b (sz :: S) M G).popToNat = .ok (sz.toNat, St b S M G) from rfl] at h
    simp only [Except.bind_ok] at h
    rcases Except.bind_eq_ok h with ⟨s1, h1, h2⟩
    have e1 := Devm.eq_setGas_of_burn (Devm.burn_of_chargeGas h1)
    cases h2
    rw [e1]
    exact ⟨rfl, fun _ => rfl, rfl, rfl⟩

end Storage

namespace Storage

/-- A log entry keeps the world: LOG0 to LOG4 add to the logs of the frame and touch no
account, no transient storage and no account marked for removal. -/
theorem kept_addLog (b : Devm) (entry : Log) : Kept b (b.addLog entry) :=
  ⟨fun _ => rfl, rfl, rfl⟩

end Storage

import ExitModel

namespace Exit
open Demo (Code)

def immediate := runtime% "runtime/ImmediateExit.hex"
def delayed := runtime% "runtime/DelayedExit.hex"
def veto := runtime% "runtime/VendorVeto.hex"

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
open VM (flag)

theorem imm_raw (s : State) (c : Call) :
    run immediate s c =
      if c.value ≠ 0 then some s
      else if flag (c.size = 0) ≠ 0 then some s
      else if c.sender - s.owner ≠ 0 then some s
      else if flag (c.target = 0) ≠ 0 then some s
      else some {s with active := c.target} := by rfl

def waitSeconds : Nat := 172800

theorem delayed_raw (s : State) (c : Call) :
    run delayed s c =
      if c.value ≠ 0 then some s
      else if flag (c.size = 0) ≠ 0 then some s
      else if c.sender - s.owner ≠ 0 then some s
      else if flag (c.target = 0) ≠ 0 then some s
      else if c.target - s.pending ≠ 0 then some {s with pending := c.target, since := c.time}
      else if flag (c.time - s.since < (172800 : Word)) ≠ 0 then some s
      else some {s with active := c.target, pending := 0} := by rfl

theorem veto_raw (s : State) (c : Call) :
    run veto s c =
      if c.value ≠ 0 then some s
      else if flag (c.size = 0) ≠ 0 then some s
      else if flag (c.sender = s.vendor) ≠ 0 then some {s with pending := c.target}
      else if c.sender - s.owner ≠ 0 then some s
      else if flag (c.target = 0) ≠ 0 then some s
      else if s.pending - c.target ≠ 0 then some s
      else some {s with active := c.target, pending := 0} := by rfl

@[simp] theorem flag_true (p : Prop) [Decidable p] : flag p ≠ 0 ↔ p := by
  by_cases h : p <;> simp [flag,h]

@[simp] theorem sub_ne (x y : Word) : x - y ≠ 0 ↔ x ≠ y := by
  simp [Ne, BitVec.sub_eq_iff_eq_add]

theorem target_ok {dest : Word} (h : Address dest) (owner time : Word) :
    (request owner dest time).target = dest := by
  unfold Call.target request
  apply BitVec.toNat_inj.mp
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have lt : dest.toNat * 2^96 < 2^256 :=
    Nat.mul_lt_mul_of_pos_right (show dest.toNat < 2^160 from h) (by decide)
  rw [Nat.mod_eq_of_lt lt, Nat.mul_div_cancel _ (by decide)]

theorem unchanged {code : Code} (safe : NoOutsiderWrites code) {s : State}
    (calls : List Call) (outside : ∀ c ∈ calls, c.sender ≠ s.owner) :
    trace code s calls = some s := by
  induction calls with
  | nil => rfl
  | cons c cs ih =>
    rw [trace, safe s c (outside c (by simp))]
    exact ih fun a ha => outside a (by simp [ha])

theorem immediate_safe : NoOutsiderWrites immediate := by
  intro s c outside
  rw [imm_raw]
  simp only [sub_ne]
  rw [ite_eq_left outside]
  simp

theorem delayed_safe : NoOutsiderWrites delayed := by
  intro s c outside
  rw [delayed_raw]
  simp only [sub_ne]
  rw [ite_eq_left outside]
  simp

theorem immediate_exit (budget : Word) : ExitWithin immediate budget := by
  intro s now dest _ _ addr nz _
  refine ⟨{s with active := dest}, ?_, Or.inl ⟨rfl, rfl⟩⟩
  rw [imm_raw, target_ok addr]
  simp only [flag_true, sub_ne, ite_eq_right nz]
  simp [request]

theorem delayed_exit {budget : Word} (ok : waitSeconds ≤ budget.toNat) :
    ExitWithin delayed budget := by
  intro s now dest past _ addr nz _
  have step (u : State) (time : Word) (owner : u.owner = s.owner) :
      run delayed u (request s.owner dest time) =
        if dest ≠ u.pending then some {u with pending := dest, since := time}
        else if time - u.since < (172800 : Word) then some u
        else some {u with active := dest, pending := 0} := by
    rw [delayed_raw, target_ok addr]
    simp only [flag_true, sub_ne, ite_eq_right nz]
    simp [request, owner]
  have finish (u : State) (owner : u.owner = s.owner)
      (pending : u.pending = dest) (started : u.since ≤ now)
      (other : List Call) (later : Word) (outside : ∀ c ∈ other, c.sender ≠ s.owner)
      (elapsed : now.toNat + budget.toNat ≤ later.toNat) :
      ∃ last, ((trace delayed u other).bind fun z =>
        run delayed z (request s.owner dest later)) = some last ∧ finished last s.owner dest := by
    rw [unchanged delayed_safe other (by rw [owner]; exact outside)]
    rw [BitVec.le_def] at started
    have age : u.since ≤ later := by rw [BitVec.le_def]; omega
    have ready : ¬ later - u.since < (172800 : Word) := by
      rw [BitVec.lt_def, BitVec.toNat_sub_of_le age]
      change ¬ later.toNat - u.since.toNat < waitSeconds
      omega
    refine ⟨{u with active := dest, pending := 0}, ?_, owner, rfl⟩
    simp only [Option.bind_some, step u later owner, pending, ne_eq, not_true_eq_false, ite_false, ite_eq_right ready]
  rw [step s now rfl]
  split
  · exact ⟨_, rfl, Or.inr (finish _ rfl rfl (by exact BitVec.le_refl _))⟩
  · rename_i same
    have h : s.pending = dest := (Classical.byContradiction same).symm
    split
    · exact ⟨_, rfl, Or.inr (finish _ rfl h past)⟩
    · exact ⟨_, rfl, Or.inl ⟨rfl, rfl⟩⟩

-- With no prior consent, even arbitrarily many retries cannot help.
theorem veto_stuck {s : State} (empty : s.pending = 0) (c : Call)
    (silent : c.sender ≠ s.vendor) : run veto s c = some s := by
  rw [veto_raw]
  simp only [flag_true, sub_ne, ite_eq_right silent, empty]
  by_cases z : c.target = 0
  · simp only [ite_eq_left z, ite_self]
  · simp only [ite_eq_left (Ne.symm z), ite_self]

theorem vendor_can_block {s : State} (empty : s.pending = 0)
    (calls : List Call) (silent : ∀ c ∈ calls, c.sender ≠ s.vendor) :
    trace veto s calls = some s := by
  induction calls with
  | nil => rfl
  | cons c cs ih =>
    rw [trace, veto_stuck empty c (silent c (by simp))]
    exact ih fun a ha => silent a (by simp [ha])

-- One valid initial state is enough to disprove a universal guarantee.
def initial : State := {owner := 0x1111, active := 0x2222, vendor := 0x3333}
def replacement : Word := 0x4444

theorem missed_deadline {code : Code} {budget : Word} {mid : State}
    (first : run code initial (request initial.owner replacement 0) = some mid)
    (unchangedActive : mid.active = initial.active)
    (retry : run code mid (request initial.owner replacement budget) = some mid) :
    ¬ ExitWithin code budget := by
  intro good
  obtain ⟨after, step, exit⟩ := good initial 0 replacement (by decide)
    (by change 0 + budget.toNat < 2^256; omega) (by unfold Address; decide) (by decide) (by decide)
  rw [first] at step
  cases Option.some.inj step
  have stuck : ¬ finished mid initial.owner replacement := by
    intro h
    exact (by decide : initial.active ≠ replacement) (unchangedActive.symm.trans h.2)
  rcases exit with done | later
  · exact stuck done
  obtain ⟨last, step', done⟩ := later [] budget (by simp) (by simp)
  change run code mid (request initial.owner replacement budget) = some last at step'
  rw [retry] at step'
  cases Option.some.inj step'
  exact stuck done

theorem veto_fails (budget : Word) : ¬ ExitWithin veto budget := by
  have stay (t : Word) : run veto initial (request initial.owner replacement t) = some initial :=
    veto_stuck rfl _ (by change initial.owner ≠ initial.vendor; decide)
  exact missed_deadline (stay 0) rfl (stay budget)

theorem delayed_minimum {budget : Word} (early : budget.toNat < waitSeconds) :
    ¬ ExitWithin delayed budget := by
  refine missed_deadline (mid := {initial with pending := replacement}) (by rfl) rfl ?_
  have h : budget < (172800 : Word) := early
  rw [delayed_raw]
  have age : (request initial.owner replacement budget).time - initial.since < (172800 : Word) := by
    change budget - 0 < (172800 : Word)
    simpa using h
  simp only [flag_true, ite_eq_left age, sub_ne]
  simp [request, Call.target, replacement]

-- A cooperative vendor can make a single demonstration look successful.
example : trace veto initial [request initial.vendor replacement 0,
    request initial.owner replacement 0] = some {initial with active := replacement} := by rfl

theorem immediate_time : PreservesTime immediate := by
  intro s c next past step
  rw [imm_raw] at step
  repeat' split at step
  all_goals cases Option.some.inj step; exact past

theorem delayed_time : PreservesTime delayed := by
  intro s c next past step
  rw [delayed_raw] at step
  repeat' split at step
  all_goals cases Option.some.inj step
  all_goals first | exact past | exact BitVec.le_refl _

-- Portable proof roots. Each application closes over a concrete wallet budget.
theorem immediate_pass (b : Word) : Policy immediate b :=
  ⟨immediate_exit b, immediate_safe, immediate_time⟩

theorem delayed_pass (b : Word) (ok : decide (waitSeconds ≤ b.toNat) = true) :
    Policy delayed b :=
  ⟨delayed_exit (of_decide_eq_true ok), delayed_safe, delayed_time⟩

theorem delayed_fail (b : Word) (early : decide (b.toNat < waitSeconds) = true) :
    ¬ Policy delayed b :=
  fun p => delayed_minimum (of_decide_eq_true early) p.1

theorem veto_fail (b : Word) : ¬ Policy veto b :=
  fun p => veto_fails b p.1

end Exit

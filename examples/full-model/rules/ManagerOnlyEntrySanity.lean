import rules.ManagerOnlyEntryCandidates
import Blanc.Lift.WalkKitSupport

/-!
# Sanity of the manager-only-entry statement

Nothing here proves the rule for a hook. The lemmas show that the statement means what it is
meant to say:

* that the ten selectors are the first four bytes of the Keccak-256 of the ten signatures
  (`beforeInitialize_eq` to `afterDonate_eq`), and that calldata too short for a selector
  selects nothing, also when it is read with zeros after its end (`selected_padded`);
* that its forks are the forks Blanc's theorems cover (`covered_iff`);
* how the candidate statements relate (`rejects_iff`, `rule_of_withUnlock`, `clean_of_rule`,
  `rule_of_fresh`, `unnamed_of_rule`, `named_iff`, `rule_of_marked`);
* what a proof for both directions needs: with one successful call of a callback the rule
  holds for exactly one number (`iff_of_live`), and without one it holds for every number
  (`all_of_not_live`);
* that the rule speaks about every frame the machine enters for a call, not only about the
  first frame of a transaction (`rule_child`);
* that for any code a message of the kind the rule speaks about exists and has an execution
  (`entry_exists`);
* that the rule fails for some code whatever the manager (`open_not_rule`), holds for other
  code whatever the manager (`shut_rule`), and for a third holds for one manager and fails
  for every other (`guard_iff`);
* what two of the candidates lose, on that third contract (`guard_unnamed`,
  `guard_not_marked`).
-/

open Jaune Blanc Blanc.Lift

namespace ManagerOnlyEntry

/-! ## The selectors -/

/-- A signature as bytes. The signatures hold ASCII characters only. -/
def ascii (signature : String) : Bytes := signature.toList.map fun c => c.toNat.toUInt8

/-- The selector of a function: the first four bytes of the Keccak-256 of its signature. -/
def selectorOf (signature : String) : Bytes := (ascii signature).keccak.toBytes.take 4

/-! Each selector of the rule is the selector of its signature in `IHooks`, with the pool key,
the liquidity parameters and the swap parameters written out as tuples. Lean's kernel computes
each hash with the model's Keccak-256, one decision for each so that no decision is large. -/

theorem beforeInitialize_eq : beforeInitialize = selectorOf
    "beforeInitialize(address,(address,address,uint24,int24,address),uint160)" := by
  decide +kernel

theorem afterInitialize_eq : afterInitialize = selectorOf
    "afterInitialize(address,(address,address,uint24,int24,address),uint160,int24)" := by
  decide +kernel

theorem beforeAddLiquidity_eq : beforeAddLiquidity = selectorOf
    "beforeAddLiquidity(address,(address,address,uint24,int24,address),(int24,int24,int256,bytes32),bytes)" := by
  decide +kernel

theorem afterAddLiquidity_eq : afterAddLiquidity = selectorOf
    "afterAddLiquidity(address,(address,address,uint24,int24,address),(int24,int24,int256,bytes32),int256,int256,bytes)" := by
  decide +kernel

theorem beforeRemoveLiquidity_eq : beforeRemoveLiquidity = selectorOf
    "beforeRemoveLiquidity(address,(address,address,uint24,int24,address),(int24,int24,int256,bytes32),bytes)" := by
  decide +kernel

theorem afterRemoveLiquidity_eq : afterRemoveLiquidity = selectorOf
    "afterRemoveLiquidity(address,(address,address,uint24,int24,address),(int24,int24,int256,bytes32),int256,int256,bytes)" := by
  decide +kernel

theorem beforeSwap_eq : beforeSwap = selectorOf
    "beforeSwap(address,(address,address,uint24,int24,address),(bool,int256,uint160),bytes)" := by
  decide +kernel

theorem afterSwap_eq : afterSwap = selectorOf
    "afterSwap(address,(address,address,uint24,int24,address),(bool,int256,uint160),int256,bytes)" := by
  decide +kernel

theorem beforeDonate_eq : beforeDonate = selectorOf
    "beforeDonate(address,(address,address,uint24,int24,address),uint256,uint256,bytes)" := by
  decide +kernel

theorem afterDonate_eq : afterDonate = selectorOf
    "afterDonate(address,(address,address,uint24,int24,address),uint256,uint256,bytes)" := by
  decide +kernel

theorem unlockCallback_eq : unlockCallback = selectorOf "unlockCallback(bytes)" := by
  decide +kernel

/-- Selected calldata has at least four bytes. -/
theorem selected_length {data : Bytes} (selected : Selected data) : 4 ≤ data.length := by
  have four : (data.take 4).length = 4 := by
    have member : ∀ s ∈ callbacks, s.length = 4 := by decide
    exact member _ selected
  rw [List.length_take] at four
  omega

/-- Reading short calldata with zeros after its end selects nothing either: no selector of
a callback ends with a zero byte. `List.takeD 4 0` is how CALLDATALOAD reads the first four
bytes. -/
theorem selected_padded (data : Bytes) : data.takeD 4 0 ∈ callbacks ↔ Selected data := by
  rcases data with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
    simp [Selected, callbacks, List.takeD, beforeInitialize, afterInitialize, beforeAddLiquidity,
      afterAddLiquidity, beforeRemoveLiquidity, afterRemoveLiquidity, beforeSwap, afterSwap,
      beforeDonate, afterDonate]

/-! ## The candidates -/

/-- The forks of the rule are the forks that Blanc's lifting theorems cover. -/
theorem covered_iff (fork : Fork) : Covered fork ↔ CoveredFork fork := by
  unfold Covered CoveredFork coveredForks
  simp only [List.mem_cons, List.not_mem_nil, or_false]

/-- The recommended statement and its second form say the same. -/
theorem rejects_iff (code : ByteArray) (manager : Nat) :
    ManagerOnlyEntry code manager ↔ Rejects code manager := by
  constructor
  · intro rule msg out run image fork size selected other
    cases out with
    | error error => exact ⟨error, rfl⟩
    | ok post => exact absurd (rule msg post run image fork size selected) other
  · intro rejects msg post run image fork size selected
    by_contra other
    obtain ⟨error, impossible⟩ := rejects msg (.ok post) run image fork size selected other
    cases impossible

/-- The candidate with the unlock callback implies the recommended statement. -/
theorem rule_of_withUnlock {code : ByteArray} {manager : Nat} (all : WithUnlock code manager) :
    ManagerOnlyEntry code manager :=
  fun msg post run image fork size selected => all msg post run image fork size (.inl selected)

/-- The recommended statement implies the candidate that asks for a last state without a
recorded error. -/
theorem clean_of_rule {code : ByteArray} {manager : Nat} (rule : ManagerOnlyEntry code manager) :
    Clean code manager :=
  fun msg post run image fork size selected _ => rule msg post run image fork size selected

/-- The candidate from any fresh state implies the recommended statement: the first state of
a message has an empty stack and no memory. -/
theorem rule_of_fresh {code : ByteArray} {manager : Nat} (fresh : FromFreshState code manager) :
    ManagerOnlyEntry code manager :=
  fun msg post run image fork size selected =>
    fresh (initSevm msg) (initDevm msg) post run image fork rfl rfl size selected

/-- The sketch of the hand-over implies the candidate `Clean`. -/
theorem clean_of_sketch {code : ByteArray} {manager : Nat} (sketch : Sketch code manager) :
    Clean code manager :=
  fun msg post run image fork _ selected clean =>
    sketch (initSevm msg) (initDevm msg) post run image fork rfl rfl clean selected

/-- The recommended statement implies the candidate without a named manager. -/
theorem unnamed_of_rule {code : ByteArray} {manager : Nat} (rule : ManagerOnlyEntry code manager) :
    Unnamed code :=
  ⟨manager, rule⟩

/-- The candidate that compares its input with the address in the rule holds exactly when the
input is that address and the mainnet rule holds. -/
theorem named_iff (code : ByteArray) (manager : Nat) :
    Named code manager ↔ manager = mainnetManager ∧ ManagerOnlyEntryMainnet code := by
  constructor
  · rintro ⟨rfl, rule⟩
    exact ⟨rfl, rule⟩
  · rintro ⟨rfl, rule⟩
    exact ⟨rfl, rule⟩

/-- The candidate with the pattern in the bytes implies the recommended statement. -/
theorem rule_of_marked {code : ByteArray} {manager : Nat} (marked : Marked code manager) :
    ManagerOnlyEntry code manager :=
  marked.2

/-! ## What a proof for both directions needs -/

/-- When some call of a callback succeeds, the rule holds for one number at most. -/
theorem unique_of_live {code : ByteArray} {m m' : Nat} (live : Live code)
    (rule : ManagerOnlyEntry code m) (rule' : ManagerOnlyEntry code m') : m = m' := by
  obtain ⟨msg, post, ⟨run⟩, image, fork, size, selected⟩ := live
  rw [← rule msg post run image fork size selected, ← rule' msg post run image fork size selected]

/-- With the rule for one number and one successful call of a callback, the rule holds for
exactly that number. This is the statement a checker wants for a rule with the manager as
input: the evaluator compares the input with `m`. -/
theorem iff_of_live {code : ByteArray} {m : Nat} (live : Live code)
    (rule : ManagerOnlyEntry code m) (input : Nat) : ManagerOnlyEntry code input ↔ input = m :=
  ⟨fun other => unique_of_live live other rule, fun same => same ▸ rule⟩

/-- When no call of a callback succeeds, the rule holds for every number. For such code an
evaluator that compares the input with an address is wrong. -/
theorem all_of_not_live {code : ByteArray} (dead : ¬ Live code) (manager : Nat) :
    ManagerOnlyEntry code manager :=
  fun msg post run image fork size selected =>
    (dead ⟨msg, post, ⟨run⟩, image, fork, size, selected⟩).elim

/-- The rule fails for a number exactly when some call of a callback from another caller
succeeds. -/
theorem not_rule_iff (code : ByteArray) (manager : Nat) :
    ¬ ManagerOnlyEntry code manager ↔
      ∃ (msg : Msg) (post : Devm), Nonempty (Exec 0 (initSevm msg) (initDevm msg) (.ok post)) ∧
        msg.code = code ∧ Covered msg.benv.stat.fork ∧ msg.data.length < 2 ^ 256 ∧
        Selected msg.data ∧ msg.caller.toNat ≠ manager := by
  constructor
  · intro fails
    by_contra none
    apply fails
    intro msg post run image fork size selected
    by_contra other
    exact none ⟨msg, post, ⟨run⟩, image, fork, size, selected, other⟩
  · rintro ⟨msg, post, ⟨run⟩, image, fork, size, selected, other⟩ rule
    exact other (rule msg post run image fork size selected)

/-- The candidate that compares its input with the address in the rule needs no successful
call: with the mainnet rule it holds for exactly one input. -/
theorem named_iff_input {code : ByteArray} (rule : ManagerOnlyEntryMainnet code) (input : Nat) :
    Named code input ↔ input = mainnetManager :=
  ⟨fun named => named.1, fun same => ⟨same, same ▸ rule⟩⟩

/-- The candidate with the pattern in the bytes needs no successful call either: when the
bytes compare the caller with `m` and with nothing else, and the rule holds for `m`, the
candidate holds for exactly the input `m`. -/
theorem marked_iff_input {code : ByteArray} {m : Nat} (found : callerComparands code ≠ [])
    (only : ∀ c ∈ callerComparands code, c = m) (rule : ManagerOnlyEntry code m) (input : Nat) :
    Marked code input ↔ input = m := by
  constructor
  · rintro ⟨⟨-, all⟩, -⟩
    obtain ⟨c, member⟩ := List.exists_mem_of_ne_nil _ found
    rw [← all c member, only c member]
  · rintro rfl
    exact ⟨⟨found, only⟩, rule⟩

/-! ## The frames the rule speaks about -/

/-- The rule at a call site. When an instruction of any frame starts a message, the machine
enters `code` for it on selected calldata, and that frame ends without an error, then the
caller of that frame is the manager. The pool manager meets a hook in such a frame. -/
theorem rule_child {code : ByteArray} {manager : Nat} (rule : ManagerOnlyEntry code manager)
    {frame : Frame} {child : Evm} (entered : frame.enter = .run child)
    (image : child.sta.code = code) (fork : Covered child.sta.benvStat.fork)
    (size : child.sta.data.length < 2 ^ 256) (selected : Selected child.sta.data) {post : Devm}
    (run : Exec child.pc child.sta child.dyna (.ok post)) :
    child.sta.caller.toNat = manager := by
  obtain ⟨benv, -, rfl⟩ := Frame.enter_run_inv entered
  exact rule _ post run image fork size selected

/-- Every frame has an execution: the model is total. -/
theorem runs (pc : Nat) (s : Sevm) (b : Devm) : ∃ out, Nonempty (Exec pc s b out) :=
  ⟨exec ⟨pc, s, b⟩, (exec_iff_exec_eq pc s b _).mpr rfl⟩

/-- A message of the kind the rule speaks about, for any code and caller: a call of
`beforeSwap` without arguments under Prague, with 100,000 gas and one more level of calls
allowed. -/
def someMessage (code : ByteArray) (caller : Adr) : Msg :=
  { (default : Msg) with
    code := code, data := beforeSwap, gas := 100000, depth := 1, caller := caller,
    benv := { (default : Benv) with stat := { (default : BenvStat) with fork := .prague } } }

theorem someMessage_selected (code : ByteArray) (caller : Adr) :
    Selected (someMessage code caller).data :=
  show beforeSwap.take 4 ∈ callbacks by decide

/-- For any code there is a message that meets every hypothesis of the rule but the outcome,
and its frame has an execution. Whether that execution ends without an error depends on the
code. -/
theorem entry_exists (code : ByteArray) (caller : Adr) :
    ∃ (msg : Msg) (out : Execution), Nonempty (Exec 0 (initSevm msg) (initDevm msg) out) ∧
      msg.code = code ∧ Covered msg.benv.stat.fork ∧
      msg.data.length < 2 ^ 256 ∧ Selected msg.data ∧ msg.caller = caller := by
  obtain ⟨out, run⟩ :=
    runs 0 (initSevm (someMessage code caller)) (initDevm (someMessage code caller))
  exact ⟨_, out, run, rfl, .inl rfl, show (4 : Nat) < 2 ^ 256 by decide,
    someMessage_selected code caller, rfl⟩

/-! ## A contract that fails the rule and one that satisfies it for every manager -/

/-- The shortest contract: STOP. Every call succeeds, whoever calls. -/
def «open» : ByteArray := ⟨#[0x00]⟩

/-- A call of `beforeSwap` to `open` from any caller succeeds. -/
theorem open_succeeds (caller : Adr) :
    Nonempty (Exec 0 (initSevm (someMessage «open» caller)) (initDevm (someMessage «open» caller))
      (.ok (initDevm (someMessage «open» caller)))) :=
  ⟨.halt (Evm.step_last (l := .stop) (show ByteArray.getInst «open» 0 = _ from rfl))⟩

/-- The rule fails for `open`, whatever the manager: a call from address 0 and a call from
address 1 both succeed. -/
theorem open_not_rule (manager : Nat) : ¬ ManagerOnlyEntry «open» manager := by
  intro rule
  obtain ⟨zero⟩ := open_succeeds 0
  obtain ⟨one⟩ := open_succeeds 1
  have first := rule _ _ zero rfl (.inl rfl) (show (4 : Nat) < 2 ^ 256 by decide)
    (someMessage_selected _ _)
  have second := rule _ _ one rfl (.inl rfl) (show (4 : Nat) < 2 ^ 256 by decide)
    (someMessage_selected _ _)
  have same : (0 : Adr).toNat = (1 : Adr).toNat := first.trans second.symm
  revert same
  decide

/-- A contract that never succeeds: REVERT. -/
def shut : ByteArray := ⟨#[0xfd]⟩

/-- No frame that runs `shut` ends without an error. -/
theorem shut_fails {msg : Msg} {post : Devm} (image : msg.code = shut)
    (run : Exec 0 (initSevm msg) (initDevm msg) (.ok post)) : False := by
  have last : Linst.At (initSevm msg).code 0 .revert := by
    show ByteArray.getInst msg.code 0 = _
    rw [image]
    rfl
  exact Linst.not_run_revert_ok (Exec.last_inv run last).symm

/-- The rule holds for `shut`, whatever the manager: no call succeeds. The rule alone does
not say that a callback can be called at all. -/
theorem shut_rule (manager : Nat) : ManagerOnlyEntry shut manager :=
  fun _ _ run image _ _ _ => (shut_fails image run).elim

/-! ## A contract that checks its caller

`guard` compares the caller with one address and reverts for any other:

    00  CALLER
    01  PUSH20 1111111111111111111111111111111111111111
    16  EQ
    17  PUSH1 1b
    19  JUMPI
    1a  REVERT
    1b  JUMPDEST
    1c  STOP

Both directions are proved in the way planned for a hook: a certificate that Lean's kernel
checks, Blanc's `lift_sound` to read every successful execution off the lifted tree, and
Blanc's `lift_exact` to build one successful execution from a run of the lifted tree with
exact gas. -/

/-- The 20 bytes of the address that `guard` accepts. -/
def ownerBytes : Bytes :=
  [0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11,
   0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11]

/-- The address that `guard` accepts, as a number. -/
def owner : Nat := 0x1111111111111111111111111111111111111111

/-- The same address as the model's type of addresses. -/
def ownerAdr : Adr := (Bytes.toB256 ownerBytes).toAdr

def guard : ByteArray :=
  ⟨#[0x33,
     0x73, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11,
           0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11,
     0x14, 0x60, 0x1b, 0x57, 0xfd, 0x5b, 0x00]⟩

/-- `guard` as one tree, written by hand. -/
def guardTree : SFunc :=
  .next (.reg .caller) (.next (.push ownerBytes (by decide)) (.next (.reg .eq)
    (.next (.push [0x1b] (by decide)) (.branch (.last .revert) (.dest (.last .stop))))))

def guardCert : Cert := [(⟨0, [], 0⟩, guardTree)]

/-- The tree fits the bytes. -/
theorem guard_check : Cert.check guard guardCert = true := by decide +kernel

/-- The jump of the tree goes to a JUMPDEST of the bytes. -/
theorem guard_jumps : Cert.jumpsOk guard guardCert = true := by decide +kernel

/-- The rule holds for `guard` and its address: a successful execution took the jump, so the
comparison of the caller with the address was not zero. -/
theorem guard_rule : ManagerOnlyEntry guard owner := by
  intro msg post run image fork _ _
  obtain ⟨f, entry, big⟩ := lift_sound guard_check image ((covered_iff _).mp fork) run
  cases entry
  have h : SFunc.RunCut guardCert.prog (initSevm msg) [] (St (initDevm msg) [] .empty msg.gas)
      guardTree (.done (.halted post)) := SFunc.Run.cut big
  obtain ⟨d, step, h⟩ := ric_next h
  obtain ⟨_, rfl⟩ := ri_caller step
  obtain ⟨d, step, h⟩ := ric_next h
  obtain ⟨_, rfl⟩ := ri_push step
  obtain ⟨d, step, h⟩ := ric_next h
  obtain ⟨_, rfl⟩ := ri_eq step
  obtain ⟨d, step, h⟩ := ric_next h
  obtain ⟨_, rfl⟩ := ri_push step
  rcases ric_branch h with ⟨-, _, h⟩ | ⟨nonzero, -⟩
  · exact (ric_revert h).elim
  · have caller : msg.caller = ownerAdr := by
      rw [← toAdr_toB256 msg.caller]
      exact congrArg B256.toAdr (B256.eq_of_eqCheck_ne_zero nonzero).symm
    rw [caller]
    decide

/-- A call of `beforeSwap` to `guard` from its address succeeds: seven instructions and 22
gas. -/
theorem guard_live : Live guard := by
  have exact : SProg.RunExact guardCert.prog (initSevm (someMessage guard ownerAdr))
      (initDevm (someMessage guard ownerAdr))
      (St (initDevm (someMessage guard ownerAdr)) [] .empty 99978) := by
    refine ⟨guardTree, rfl, ?_⟩
    show SFunc.RunExact _ _
      (St (initDevm (someMessage guard ownerAdr)) [] .empty (99978 + 1 + 10 + 3 + 3 + 3 + 2)) _ _
    refine rx_caller (by decide) ?_
    refine rx_push rfl (by decide) ?_
    refine rx_eq rfl (by decide) ?_
    refine rx_push rfl (by decide) ?_
    refine rx_branch_succ (by decide) ?_
    refine rx_dest ?_
    exact .last rfl
  obtain ⟨run⟩ := lift_exact guard_check guard_jumps rfl (by decide) exact
  exact ⟨_, _, ⟨run⟩, rfl, .inl rfl, show (4 : Nat) < 2 ^ 256 by decide, someMessage_selected _ _⟩

/-- For `guard` the rule holds for its address and fails for every other number. This is the
theorem a checker wants for a rule with the manager as input. -/
theorem guard_iff (input : Nat) : ManagerOnlyEntry guard input ↔ input = owner :=
  iff_of_live guard_live guard_rule input

/-- What the candidate without a named manager loses: `guard` satisfies it, and its callbacks
cannot be called by Uniswap's pool manager. -/
theorem guard_unnamed : Unnamed guard ∧ ¬ ManagerOnlyEntryMainnet guard :=
  ⟨⟨owner, guard_rule⟩, fun mainnet => absurd ((guard_iff _).mp mainnet) (by decide)⟩

/-- What the candidate with the pattern in the bytes loses: `guard` satisfies the rule for
its address and fails that candidate for every input, because it compares with EQ. -/
theorem guard_not_marked (input : Nat) : ¬ Marked guard input :=
  fun marked => marked.1.1 (by decide)

#print axioms beforeSwap_eq
#print axioms selected_padded
#print axioms rejects_iff
#print axioms iff_of_live
#print axioms not_rule_iff
#print axioms marked_iff_input
#print axioms rule_child
#print axioms entry_exists
#print axioms open_not_rule
#print axioms shut_rule
#print axioms guard_iff
#print axioms guard_unnamed
#print axioms guard_not_marked

end ManagerOnlyEntry

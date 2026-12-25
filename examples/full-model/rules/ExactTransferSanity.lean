import rules.ExactTransferCandidates
import lib.Selector
import lib.CutRoute
import lib.Success
import lib.Paid

/-!
# exact-transfer: checks of the statement

1. The hypotheses of the rule can be met for any code, for `transfer` and for `balanceOf`.
2. A contract that does not satisfy the rule: STOP. It ends every call of `transfer` without
   an error and moves nothing.
3. A contract that satisfies the rule only because no call succeeds: REVERT.
4. A token of 164 bytes, written by hand, that satisfies the rule: `balanceOf` reads a
   mapping at slot 3 and `transfer` moves the amount between two of its words. The proof has
   the shape of a proof for a deployed token: a certificate that the kernel checks, Blanc's
   soundness theorem, and a walk of the two paths.

The fourth check uses Blanc. The first three use the model only.
-/

open Jaune Blanc Blanc.Lift

namespace ExactTransfer

/-! ## The hypotheses can be met -/

/-- Every frame has an execution: the model is total. -/
theorem runs (pc : Nat) (s : Sevm) (b : Devm) : ∃ out, Nonempty (Exec pc s b out) :=
  ⟨exec ⟨pc, s, b⟩, (exec_iff_exec_eq pc s b _).mpr rfl⟩

/-- The 32 bytes of the number one. -/
def one : Bytes := (1 : B256).toBytes

/-- A message for any code and any calldata: under Prague, with 100,000 gas and one more
level of calls allowed, in a world without accounts. -/
def someMessage (code : ByteArray) (data : Bytes) : Msg :=
  { (default : Msg) with
    code := code, data := data, gas := 100000, depth := 1,
    benv := { (default : Benv) with stat := { (default : BenvStat) with fork := .prague } } }

/-- A call of `transfer` of one unit to address 1. -/
def pay (code : ByteArray) : Msg := someMessage code (transfer ++ one ++ one)

/-- A call of `balanceOf` for address 1. -/
def ask (code : ByteArray) : Msg := someMessage code (balanceOf ++ one)

/-- For any code there is a message that meets every hypothesis of `Moves`, and its frame has
an execution. The rule is never true for lack of executions. -/
theorem transfer_exists (code : ByteArray) :
    ∃ (msg : Msg) (out : Execution), Nonempty (Exec 0 (initSevm msg) (initDevm msg) out) ∧
      msg.code = code ∧ Covered msg.benv.stat.fork ∧
      msg.data.length < 2 ^ 256 ∧ msg.data.take 4 = transfer := by
  obtain ⟨out, run⟩ := runs 0 (initSevm (pay code)) (initDevm (pay code))
  exact ⟨_, out, run, rfl, .inl rfl, show (68 : Nat) < 2 ^ 256 by decide, rfl⟩

/-- The same for `Reads`. -/
theorem balanceOf_exists (code : ByteArray) :
    ∃ (msg : Msg) (out : Execution), Nonempty (Exec 0 (initSevm msg) (initDevm msg) out) ∧
      msg.code = code ∧ Covered msg.benv.stat.fork ∧
      msg.data.length < 2 ^ 256 ∧ msg.data.take 4 = balanceOf := by
  obtain ⟨out, run⟩ := runs 0 (initSevm (ask code)) (initDevm (ask code))
  exact ⟨_, out, run, rfl, .inl rfl, show (36 : Nat) < 2 ^ 256 by decide, rfl⟩

/-- The amount of `pay` is one. -/
theorem pay_amount (code : ByteArray) : amount (pay code).data = 1 := by
  show amount (transfer ++ one ++ one) = 1
  decide

/-- Empty storage reads zero. -/
theorem empty_get (key : B256) : Stor.empty.get key = 0 :=
  Std.TreeMap.getD_emptyc (cmp := compare) (a := key) (fallback := (0 : B256))

/-- In the world of `pay` every storage word is zero. -/
theorem pay_before (code : ByteArray) (key : B256) : before (pay code) key = 0 := by
  unfold before Devm.getStorVal Devm.getAcct State.get
  rw [show (initDevm (pay code)).state = (∅ : State) from rfl, Std.TreeMap.getD_emptyc]
  show (Stor.empty.get key).toNat = 0
  rw [empty_get]
  rfl

/-! ## A contract that does not satisfy the rule -/

/-- The shortest contract: STOP. -/
def still : ByteArray := ⟨#[0x00]⟩

/-- A call of `transfer` to `still` succeeds and leaves the state it started in. -/
theorem still_succeeds :
    Nonempty (Exec 0 (initSevm (pay still)) (initDevm (pay still)) (.ok (initDevm (pay still)))) :=
  ⟨.halt (Evm.step_last (l := .stop) (show ByteArray.getInst still 0 = _ from rfl))⟩

/-- `Moves` fails for `still`, whatever the slot: a transfer of one unit succeeds and no word
has changed. If the two balances are two words, the caller's is not lower. If they are one
word, it does not cover the amount. -/
theorem still_not_moves (base : B256) : ¬ Moves still base := by
  intro moves
  obtain ⟨run⟩ := still_succeeds
  obtain ⟨paid, -⟩ := moves _ _ run rfl (.inl rfl) (show (68 : Nat) < 2 ^ 256 by decide) rfl
  have unit := pay_amount still
  have empty := pay_before still (sender base (pay still))
  by_cases same : sender base (pay still) = receiver base (pay still)
  · have covered := (paid.same same).1
    omega
  · have lower := (paid.apart same).1
    have unchanged : after (pay still) (initDevm (pay still)) (sender base (pay still)) =
        before (pay still) (sender base (pay still)) := rfl
    omega

/-- The rule fails for `still`. -/
theorem still_not_rule : ¬ ExactTransfer still :=
  fun ⟨base, _, moves⟩ => still_not_moves base moves

/-- So do the candidates that the rule implies and that keep Solidity's layout, and the two
that imply the rule. -/
theorem still_not_words : ¬ Words still := fun ⟨base, moves⟩ => still_not_moves base moves

theorem still_not_strict : ¬ Strict still := fun strict => still_not_rule (rule_of_strict strict)

/-! ## A contract that satisfies the rule for lack of successes -/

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

/-- The rule holds for `shut` with any slot: no call succeeds. The rule alone does not say
that `transfer` or `balanceOf` can be called at all. -/
theorem shut_rule : ExactTransfer shut :=
  ⟨0, fun _ _ run image _ _ _ => (shut_fails image run).elim,
    fun _ _ run image _ _ _ => (shut_fails image run).elim⟩

/-! ## A token that satisfies the rule

`tiny` is a token of 164 bytes with two functions. Its balances are a mapping at slot 3.

    00  PUSH1 00, CALLDATALOAD, PUSH1 e0, SHR              the selector
    06  DUP1, PUSH4 70a08231, EQ, PUSH2 0020, JUMPI        balanceOf
    11  DUP1, PUSH4 a9059cbb, EQ, PUSH2 0051, JUMPI        transfer
    1c  PUSH1 00, DUP1, REVERT

    20  JUMPDEST, POP                                      balanceOf(holder)
    22  PUSH1 04, CALLDATALOAD, PUSH20 ff…ff, AND          the holder, 160 bits
    3b  PUSH1 00, MSTORE, PUSH1 03, PUSH1 20, MSTORE
    43  PUSH1 40, PUSH1 00, KECCAK256                      the key of the holder
    48  SLOAD, PUSH1 00, MSTORE, PUSH1 20, PUSH1 00, RETURN

    51  JUMPDEST, POP                                      transfer(recipient, amount)
    53  CALLER, PUSH1 00, MSTORE, PUSH1 03, PUSH1 20, MSTORE
    5c  PUSH1 40, PUSH1 00, KECCAK256                      the key of the caller
    61  PUSH1 24, CALLDATALOAD, DUP2, SLOAD                amount, balance of the caller
    66  DUP2, DUP2, LT, PUSH2 009f, JUMPI                  balance < amount: revert
    6d  SUB, SWAP1, SSTORE                                 the caller's word, lower
    70  PUSH1 04, CALLDATALOAD, PUSH20 ff…ff, AND          the recipient, 160 bits
    89  PUSH1 00, MSTORE, PUSH1 03, PUSH1 20, MSTORE
    91  PUSH1 40, PUSH1 00, KECCAK256                      the key of the recipient
    96  PUSH1 24, CALLDATALOAD, DUP2, SLOAD, ADD           balance of the recipient plus amount
    9c  SWAP1, SSTORE, STOP                                the recipient's word, higher

    9f  JUMPDEST, PUSH1 00, DUP1, REVERT

It adds without a check, as WETH9 does, and it reads the recipient's word after it has
written the caller's, as WETH9 does. -/

def tiny : ByteArray := ⟨#[
  0x60, 0x00, 0x35, 0x60, 0xe0, 0x1c, 0x80, 0x63, 0x70, 0xa0, 0x82, 0x31, 0x14, 0x61, 0x00, 0x20,
  0x57, 0x80, 0x63, 0xa9, 0x05, 0x9c, 0xbb, 0x14, 0x61, 0x00, 0x51, 0x57, 0x60, 0x00, 0x80, 0xfd,
  0x5b, 0x50, 0x60, 0x04, 0x35, 0x73, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x16, 0x60, 0x00, 0x52, 0x60, 0x03,
  0x60, 0x20, 0x52, 0x60, 0x40, 0x60, 0x00, 0x20, 0x54, 0x60, 0x00, 0x52, 0x60, 0x20, 0x60, 0x00,
  0xf3, 0x5b, 0x50, 0x33, 0x60, 0x00, 0x52, 0x60, 0x03, 0x60, 0x20, 0x52, 0x60, 0x40, 0x60, 0x00,
  0x20, 0x60, 0x24, 0x35, 0x81, 0x54, 0x81, 0x81, 0x10, 0x61, 0x00, 0x9f, 0x57, 0x03, 0x90, 0x55,
  0x60, 0x04, 0x35, 0x73, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x16, 0x60, 0x00, 0x52, 0x60, 0x03, 0x60, 0x20,
  0x52, 0x60, 0x40, 0x60, 0x00, 0x20, 0x60, 0x24, 0x35, 0x81, 0x54, 0x01, 0x90, 0x55, 0x00, 0x5b,
  0x60, 0x00, 0x80, 0xfd]⟩


abbrev mask : Bytes := [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]

def tReject : SFunc := .next (.push [0x00] (by decide)) (.next (.reg (.dup 0)) (.last .revert))

def tSecond : SFunc :=
  .next (.reg (.dup 0)) (.next (.push [0xa9, 0x05, 0x9c, 0xbb] (by decide)) (.next (.reg .eq)
    (.next (.push [0x00, 0x51] (by decide)) (.branchTo tReject 2))))

def tDispatch : SFunc :=
  .next (.push [0x00] (by decide)) (.next (.reg .calldataload) (.next (.push [0xe0] (by decide))
    (.next (.reg .shr) (.next (.reg (.dup 0)) (.next (.push [0x70, 0xa0, 0x82, 0x31] (by decide))
    (.next (.reg .eq) (.next (.push [0x00, 0x20] (by decide)) (.branchTo tSecond 1))))))))

def tBalanceOf : SFunc :=
  .dest (.next (.reg .pop) (.next (.push [0x04] (by decide)) (.next (.reg .calldataload)
    (.next (.push mask (by decide)) (.next (.reg .and) (.next (.push [0x00] (by decide))
    (.next (.reg .mstore) (.next (.push [0x03] (by decide)) (.next (.push [0x20] (by decide))
    (.next (.reg .mstore) (.next (.push [0x40] (by decide)) (.next (.push [0x00] (by decide))
    (.next (.reg .keccak256) (.next (.reg .sload) (.next (.push [0x00] (by decide))
    (.next (.reg .mstore) (.next (.push [0x20] (by decide)) (.next (.push [0x00] (by decide))
    (.last .return_)))))))))))))))))))

def tCredit : SFunc :=
  .next (.reg .sub) (.next (.reg (.swap 0)) (.next (.reg .sstore) (.next (.push [0x04] (by decide))
    (.next (.reg .calldataload) (.next (.push mask (by decide)) (.next (.reg .and)
    (.next (.push [0x00] (by decide)) (.next (.reg .mstore) (.next (.push [0x03] (by decide))
    (.next (.push [0x20] (by decide)) (.next (.reg .mstore) (.next (.push [0x40] (by decide))
    (.next (.push [0x00] (by decide)) (.next (.reg .keccak256) (.next (.push [0x24] (by decide))
    (.next (.reg .calldataload) (.next (.reg (.dup 1)) (.next (.reg .sload) (.next (.reg .add)
    (.next (.reg (.swap 0)) (.next (.reg .sstore) (.last .stop))))))))))))))))))))))

def tPoor : SFunc := .dest (.next (.push [0x00] (by decide)) (.next (.reg (.dup 0)) (.last .revert)))

def tTransfer : SFunc :=
  .dest (.next (.reg .pop) (.next (.reg .caller) (.next (.push [0x00] (by decide))
    (.next (.reg .mstore) (.next (.push [0x03] (by decide)) (.next (.push [0x20] (by decide))
    (.next (.reg .mstore) (.next (.push [0x40] (by decide)) (.next (.push [0x00] (by decide))
    (.next (.reg .keccak256) (.next (.push [0x24] (by decide)) (.next (.reg .calldataload)
    (.next (.reg (.dup 1)) (.next (.reg .sload) (.next (.reg (.dup 1)) (.next (.reg (.dup 1))
    (.next (.reg .lt) (.next (.push [0x00, 0x9f] (by decide))
    (.branch tCredit tPoor)))))))))))))))))))

def tinyCert : Cert :=
  [(⟨0x0, [], 0⟩, tDispatch), (⟨0x20, [.unk], 0⟩, tBalanceOf), (⟨0x51, [.unk], 0⟩, tTransfer)]


/-- Blanc's checker accepts the certificate for `tiny`. -/
theorem tiny_check : Cert.check tiny tinyCert = true := by decide +kernel

/-- The slot of the balances of `tiny`. -/
abbrev tinyBase : B256 := Bytes.toB256 [0x03]

theorem tiny_route_balanceOf :
    Selector.route (Bytes.toB256 balanceOf) (Selector.afterNexts 4 tDispatch) =
      some (Bytes.toB256 balanceOf, 1) := by decide +kernel

theorem tiny_route_transfer :
    Selector.route (Bytes.toB256 transfer) (Selector.afterNexts 4 tDispatch) =
      some (Bytes.toB256 transfer, 2) := by decide +kernel

/-- `balanceOf` of `tiny` answers with the word of the holder. -/
theorem tiny_reads : Reads tiny tinyBase := by
  intro msg post run image fork size selected
  have covered := covered_blanc fork
  have shanghai : ShanghaiOnwards (initSevm msg).benvStat.fork := covered.shanghaiOnwards
  obtain ⟨f, entry, h⟩ := Success.run_of_exec tiny_check image covered run
  obtain rfl : tDispatch = f := Option.some.inj entry
  -- PUSH1 00, CALLDATALOAD, PUSH1 e0, SHR
  winv 4 at h
  rw [show (Bytes.toB256 [0xe0]).toNat = 224 from by decide,
    show Sevm.dataWord (initSevm msg) (Bytes.toB256 [0x00]) = Sevm.dataWord (initSevm msg) 0
      from rfl,
    Selector.word_shr (s := initSevm msg) selected] at h
  obtain ⟨g, G', entry, h⟩ := Selector.run_of_route tiny_route_balanceOf h
  obtain rfl : tBalanceOf = g := Option.some.inj entry
  -- JUMPDEST, POP, PUSH1 04, CALLDATALOAD, PUSH20 ff…ff, AND, PUSH1 00, MSTORE, PUSH1 03,
  -- PUSH1 20, MSTORE, PUSH1 40, PUSH1 00, KECCAK256
  winv 14 at h
  rw [keccak_scratch, ff20_and_word, word4, slot_account] at h
  -- SLOAD
  obtain ⟨d, step, h⟩ := ric_next h
  obtain ⟨_, rfl⟩ := ri_sload shanghai step
  clear step
  -- PUSH1 00, MSTORE, PUSH1 20, PUSH1 00, RETURN
  winv 4 at h
  obtain ⟨output, -⟩ := Storage.halted_return h
  rw [output]
  exact Storage.read_written _ _ _

/-- `transfer` of `tiny` moves the amount from the caller's word to the recipient's. -/
theorem tiny_moves : Moves tiny tinyBase := by
  intro msg post run image fork size selected
  have covered := covered_blanc fork
  have shanghai : ShanghaiOnwards (initSevm msg).benvStat.fork := covered.shanghaiOnwards
  obtain ⟨f, entry, h⟩ := Success.run_of_exec tiny_check image covered run
  obtain rfl : tDispatch = f := Option.some.inj entry
  -- PUSH1 00, CALLDATALOAD, PUSH1 e0, SHR
  winv 4 at h
  rw [show (Bytes.toB256 [0xe0]).toNat = 224 from by decide,
    show Sevm.dataWord (initSevm msg) (Bytes.toB256 [0x00]) = Sevm.dataWord (initSevm msg) 0
      from rfl,
    Selector.word_shr (s := initSevm msg) selected] at h
  obtain ⟨g, G', entry, h⟩ := Selector.run_of_route tiny_route_transfer h
  obtain rfl : tTransfer = g := Option.some.inj entry
  -- JUMPDEST, POP, CALLER, PUSH1 00, MSTORE, PUSH1 03, PUSH1 20, MSTORE, PUSH1 40, PUSH1 00,
  -- KECCAK256
  winv 11 at h
  rw [keccak_scratch, slot_sender] at h
  -- PUSH1 24, CALLDATALOAD, DUP2, SLOAD
  winv 3 at h
  rw [word36] at h
  obtain ⟨d, step, h⟩ := ric_next h
  obtain ⟨_, rfl⟩ := ri_sload shanghai step
  clear step
  -- DUP2, DUP2, LT, PUSH2 009f, JUMPI: the arm that reverts has no successful run
  winv 4 at h
  rcases ric_branch h with ⟨enough, _, h⟩ | ⟨-, _, h⟩
  swap
  · exact (SFunc.RunCutP.false_of_noOk h (by decide)).elim
  -- SUB, SWAP1, SSTORE
  winv 2 at h
  obtain ⟨d, step, h⟩ := ric_next h
  obtain ⟨_, rfl⟩ := ri_sstore shanghai step
  clear step
  -- PUSH1 04, CALLDATALOAD, PUSH20 ff…ff, AND, PUSH1 00, MSTORE, PUSH1 03, PUSH1 20, MSTORE,
  -- PUSH1 40, PUSH1 00, KECCAK256
  winv 12 at h
  rw [keccak_scratch, ff20_and_word, word4, slot_account] at h
  -- PUSH1 24, CALLDATALOAD, DUP2, SLOAD
  winv 3 at h
  rw [word36] at h
  obtain ⟨d, step, h⟩ := ric_next h
  obtain ⟨_, rfl⟩ := ri_sload shanghai step
  clear step
  -- ADD, SWAP1, SSTORE, STOP
  winv 2 at h
  obtain ⟨d, step, h⟩ := ric_next h
  obtain ⟨_, rfl⟩ := ri_sstore shanghai step
  clear step
  obtain rfl := Storage.halted_stop h
  exact paid_of_stored (base := tinyBase) (Storage.le_of_ltCheck_zero enough)
    ((Storage.stored_afterSstore (initSevm msg) _ _ _).before (Storage.kept_afterSload _ _ _))
    (((Storage.stored_afterSstore (initSevm msg) _ _ _).before
      (Storage.kept_afterSload _ _ _)).after (Storage.kept_St _ _ _ _))

/-- **The rule holds for `tiny`.** -/
theorem tiny_rule : ExactTransfer tiny := ⟨tinyBase, tiny_reads, tiny_moves⟩

end ExactTransfer

#print axioms ExactTransfer.transfer_exists
#print axioms ExactTransfer.balanceOf_exists
#print axioms ExactTransfer.still_not_rule
#print axioms ExactTransfer.shut_rule
#print axioms ExactTransfer.tiny_rule

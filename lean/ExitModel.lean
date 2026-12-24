import Bytecode

namespace Exit
open Demo (Code)

abbrev Word := BitVec 256

structure State where
  owner : Word
  active : Word
  pending : Word := 0
  since : Word := 0
  vendor : Word := 0
  deriving DecidableEq, Repr

structure Call where
  sender : Word
  time : Word
  value : Word := 0
  size : Word := 20
  data : Word := 0  -- CALLDATALOAD(0), including any padding

def Call.target (c : Call) : Word := c.data >>> 96

-- Reverts roll back. Unsupported instructions or exhausted fuel yield none.
-- We observe storage, so the getter's memory output can be discarded.
namespace VM

def load (s : State) : Nat → Option Word
  | 0 => some s.owner
  | 1 => some s.active
  | 2 => some s.pending
  | 3 => some s.since
  | 4 => some s.vendor
  | _ => none

def store (s : State) (x : Word) : Nat → Option State
  | 1 => some {s with active := x}
  | 2 => some {s with pending := x}
  | 3 => some {s with since := x}
  | _ => none

def flag (b : Prop) [Decidable b] : Word := if b then 1 else 0

def exec (code : Code) (orig : State) (c : Call) :
    Nat → Nat → List Word → State → Option State
  | 0, _, _, _ => none
  | fuel + 1, pc, stack, s =>
    if pc >= code.size then none else
    let atPc := exec code orig c fuel
    let next := atPc (pc+1)
    let push := fun width =>
      if pc + 1 + width ≤ code.size then
        atPc (pc+1+width) (BitVec.ofNat 256 (code.read (pc+1) width) :: stack) s
      else none
    match code.read pc 1, stack with
    | 0x00, _ => some s
    | 0x03, x :: y :: t => next ((x - y) :: t) s
    | 0x10, x :: y :: t => next (flag (x < y) :: t) s
    | 0x14, x :: y :: t => next (flag (x = y) :: t) s
    | 0x15, x :: t => next (flag (x = 0) :: t) s
    | 0x1c, x :: y :: t => next ((y >>> x.toNat) :: t) s
    | 0x33, t => next (c.sender :: t) s
    | 0x34, t => next (c.value :: t) s
    | 0x35, x :: t => if x = 0 then next (c.data :: t) s else none
    | 0x36, t => next (c.size :: t) s
    | 0x42, t => next (c.time :: t) s
    | 0x52, _ :: _ :: t => next t s
    | 0x54, x :: t => (load s x.toNat).bind fun v => next (v :: t) s
    | 0x55, x :: y :: t => (store s y x.toNat).bind fun updated => next t updated
    | 0x57, dst :: cond :: t =>
      if cond ≠ 0 then
        if dst.toNat < code.size && code.read dst.toNat 1 == 0x5b &&
            code.boundary dst.toNat (dst.toNat + 1) 0 then atPc dst.toNat t s
        else none
      else next t s
    | 0x5b, t => next t s
    | 0x5f, _ => push 0
    | 0x60, _ => push 1
    | 0x62, _ => push 3
    | 0x80, x :: t => next (x :: x :: t) s
    | 0x81, x :: y :: t => next (y :: x :: y :: t) s
    | 0xf3, _ :: _ :: _ => some s
    | 0xfd, _ :: _ :: _ => some orig
    | _, _ => none

end VM

def run (code : Code) (s : State) (c : Call) := VM.exec code s c 64 0 [] s

def request (owner dest time : Word) : Call :=
  { sender := owner, time := time, data := dest <<< 96 }

def Address (a : Word) := a.toNat < 2^160

def trace (code : Code) (s : State) : List Call → Option State
  | [] => some s
  | c :: tail => (run code s c).bind fun next => trace code next tail

def NoOutsiderWrites (code : Code) : Prop :=
  ∀ s c, c.sender ≠ s.owner → run code s c = some s

def finished (s : State) (owner target : Word) : Prop :=
  s.owner = owner ∧ s.active = target

/-- A wallet's exit requirement. The owner picks any nonzero replacement.
    Either one call switches the pointer, or one more call suffices after
    the wait, despite any finite sequence of calls by other parties. -/
def ExitWithin (code : Code) (budget : Word) : Prop :=
  ∀ (s : State) (now dest : Word), s.since ≤ now →
    now.toNat + budget.toNat < 2^256 →
    Address dest → dest ≠ 0 → dest ≠ s.active →
    ∃ mid, run code s (request s.owner dest now) = some mid ∧
      (finished mid s.owner dest ∨
       ∀ (other : List Call) (later : Word),
         (∀ c ∈ other, c.sender ≠ s.owner) →
         now.toNat + budget.toNat ≤ later.toNat →
         ∃ last, ((trace code mid other).bind fun u =>
           run code u (request s.owner dest later)) = some last ∧ finished last s.owner dest)

-- The timestamp premise holds initially (slot 3 is zero) and survives
-- every call as long as chain time never moves backwards.
def PreservesTime (code : Code) : Prop :=
  ∀ (s : State) (c : Call) (next : State), s.since ≤ c.time →
    run code s c = some next → next.since ≤ c.time


def Policy (code : Code) (budget : Word) : Prop :=
  ExitWithin code budget ∧ NoOutsiderWrites code ∧ PreservesTime code

end Exit

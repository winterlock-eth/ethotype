import Std
import Lean.Elab.BuiltinTerm

namespace Demo

structure Code where
  size : Nat
  bytes : Nat
  deriving DecidableEq

-- Cap the teaching interpreter at 512 bytes. Preserve leading zero bytes.
def parse (hex : String) : Code :=
  let chars := (hex.trimAscii.toString.dropPrefix "0x").toString.toList
  if chars.length > 1024 || chars.length % 2 != 0 ||
      !chars.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')) then
    ⟨0, 0⟩
  else
    let value := chars.foldl (fun acc c =>
      acc * 16 + (if c.isDigit then c.toNat - 48 else c.toLower.toNat - 87)) 0
    ⟨chars.length / 2, value⟩

def Code.read (c : Code) (pc width : Nat) : Nat :=
  (c.bytes >>> (8 * (c.size - (pc + width)))) % (256 ^ width)

-- A byte inside a PUSH operand cannot be a jump destination.
def Code.boundary (c : Code) (dst : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, pc =>
    if pc >= dst then pc == dst else
    let op := c.read pc 1
    let width := if 0x60 ≤ op && op ≤ 0x7f then op - 0x5f else 0
    c.boundary dst fuel (pc + 1 + width)

def readSmall (path : String) : IO String := do
  let bytes ← IO.FS.withFile path .read fun h => h.read 4097
  if bytes.size > 4096 then throw (IO.userError s!"File too large: {path}")
  let some text := String.fromUTF8? bytes | throw (IO.userError s!"Invalid text: {path}")
  return text

-- Embed the exact byte length and integer as literals for kernel reduction.
open Lean Elab Term in
elab "runtime% " path:str : term => do
  let lit ← elabTerm (← `(include_str $path)) (some (mkConst ``String))
  let .lit (.strVal hex) := lit | throwError "expected hex text"
  let c := parse hex
  if c.size == 0 then throwError "invalid or empty bytecode"
  return mkApp2 (mkConst ``Code.mk) (mkNatLit c.size) (mkNatLit c.bytes)

end Demo

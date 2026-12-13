/-
  Zkvm.Cli.Common

  What the command-line drivers of `cli/` share. No proof imports it.
-/

module

public import Spec.Zkvm.Verifier.Lib
public import Spec.Zkvm.Encoding
import Zkvm.Cli.FastBytecode
public import Security.Isa

/-!
# What the drivers share

The Rust's files read into arrays, the hexadecimal digits and little-endian bit vectors of the
test cases (`guest-diff`, `scheme-vectors`), and a program from its bytecode table. No proof
imports this module.
-/

@[expose] public section

namespace LeanVM.Cli

open LeanVM.Parameters LeanVM.Protocol Common.KeccakHash Common.Parameters

/-! ## The Rust's files, read into arrays

`decodeWords` (`Zkvm.Verifier`) builds the list of a file's bytes, and a list per word:
for the guest's bytecode and an execution's memory, tens of millions of bytes. The executor's and
the prover's drivers read the words from the bytes in place. -/

/-- The little-endian 64-bit word of bytes `offset` to `offset + 7`. -/
def laneAt (bytes : ByteArray) (offset : Nat) : UInt64 :=
  let b (k : Nat) : UInt64 := (bytes.get! (offset + k)).toUInt64
  b 0 ||| b 1 <<< 8 ||| b 2 <<< 16 ||| b 3 <<< 24 ||| b 4 <<< 32 ||| b 5 <<< 40 ||| b 6 <<< 48 |||
    b 7 <<< 56

/-- `decodeWords`, into an array: a `K` word per eight little-endian bytes, `none` unless the bytes
are whole words. -/
def wordsOfBytes (bytes : ByteArray) : Option (Array K) :=
  if bytes.size % 8 = 0 then
    some ((Array.range (bytes.size / 8)).map fun i ↦ K.ofLane (laneAt bytes (8 * i)))
  else none

/-- An `E` element per sixteen bytes, its limbs `c0, c1`, `none` unless the bytes are whole
elements. -/
def scalarsOfBytes (bytes : ByteArray) : Option (Array E) :=
  if bytes.size % 16 = 0 then
    some ((Array.range (bytes.size / 16)).map fun i ↦
      E.ofLimbs (K.ofLane (laneAt bytes (16 * i))) (K.ofLane (laneAt bytes (16 * i + 8))))
  else none

/-! ## Test cases -/

/-- A hexadecimal digit's value. -/
def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10) else none

/-- The little-endian number of `n` bits of some bytes. -/
def bitsLE (n : Nat) (bytes : List Nat) : BitVec n :=
  BitVec.ofNat n (bytes.foldr (fun b acc ↦ b + 256 * acc) 0)

/-! ## Programs -/

section

open LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol.Verifier

/-- `opcodeOf?`, compiled with the bus codes' table. -/
def opcodeOfFast (c : K) : Option Opcode :=
  [Opcode.xor, .mulNative, .setConstant, .deref, .jump, .keccak].find? (·.busCode = c)

@[csimp] theorem opcodeOf_eq_opcodeOfFast : @opcodeOf? = @opcodeOfFast := rfl

/-- `instrOf?`, compiled with `opcodeOfFast`. -/
def instrOfFast (e : Array K) : Option LeanIsaInstruction := do
  let op ← opcodeOf? (e.getD 0 0)
  let x (i : Nat) : K := e.getD i 0
  match op with
  | .xor => some (.xor (x 1) (x 2) (x 3))
  | .mulNative => some (.mulNative (x 1) (x 2) (x 3))
  | .setConstant => some (.setConstant (x 1) (E.ofLimbs (x 2) (x 3)))
  | .deref => do
    let mode ← derefModeOf? (x 4) (x 5)
    some (.deref (x 1) (x 2) (x 3) mode)
  | .jump => some (.jump (x 1) (x 2) (x 3))
  | .keccak => do
    let flags ← keccakFlagsOf? (x 11)
    some (.keccak (quad (x 1) (x 2) (x 3) (x 4)) (x 5) (x 6) (x 7) (x 8) (pair (x 9) (x 10)) flags)

@[csimp] theorem instrOf_eq_instrOfFast : @instrOf? = @instrOfFast := rfl

/-- `decodeTable`, compiled with `instrOfFast`. -/
def decodeTableFast (words : Array K) : Except String LeanIsaProgram := do
  let n := words.size / 16
  let logSize := Nat.log2 n
  unless 16 * 2 ^ logSize = words.size do throw "the bytecode is not 16 · 2^k words"
  if h : logSize ≤ maxLogBytecode then
    let code ← (Array.range n).mapM fun i ↦
      match instrOf? ((Array.range 13).map fun j ↦ words.getD (i + n * (3 + j)) 0) with
      | some ins => pure ins
      | none => throw s!"instruction {i} does not decode"
    return ⟨logSize, h, fun i ↦ code.getD i.val (.jump 0 0 0)⟩
  else throw "the bytecode is too long"

@[csimp] theorem decodeTable_eq_decodeTableFast : @decodeTable = @decodeTableFast := rfl

/-- `decodeProgram`, compiled with `decodeTableFast` and `bytecodeWordsFast`. -/
def decodeProgramFast (words : Array K) : Except String LeanIsaProgram :=
  match decodeTable words with
  | .ok program =>
    if (bytecodeWords program).toArray = words then .ok program
    else .error "the bytecode does not re-encode"
  | .error e => .error e

@[csimp] theorem decodeProgram_eq_decodeProgramFast : @decodeProgram = @decodeProgramFast := rfl

end

end LeanVM.Cli

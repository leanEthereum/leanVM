/-
  LeanVM.Cli.Common

  What the command-line drivers of `cli/` share. No proof imports it.
-/

module

import LeanVM.Cli.FastBytecode
public import Statement.LeanIsa
public import Statement.LeanSphincs

/-!
# What the drivers share

The Rust's files read into arrays, the hexadecimal digits and little-endian bit vectors of the
test cases (`guest-diff`, `scheme-vectors`), and a program from its bytecode table. No proof
imports this module.
-/

@[expose] public section

namespace LeanVM.Cli

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-! ## The Rust's files, read into arrays

`decodeWords` (`LeanVM.Protocol.Verifier`) builds the list of a file's bytes, and a list per word:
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

/-- An `E` element per twenty-four bytes, its limbs `c0, c1, c2`, `none` unless the bytes are
whole elements. -/
def scalarsOfBytes (bytes : ByteArray) : Option (Array E) :=
  if bytes.size % 24 = 0 then
    some ((Array.range (bytes.size / 24)).map fun i ↦
      E.ofLimbs (K.ofLane (laneAt bytes (24 * i))) (K.ofLane (laneAt bytes (24 * i + 8)))
        (K.ofLane (laneAt bytes (24 * i + 16))))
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

/-- A leanSPHINCS public key of exactly its `36` bytes. -/
def sphincsPublicKey? (bytes : List UInt8) : Option Sphincs.PublicKey :=
  if bytes.length = 36 then some (Sphincs.PublicKey.ofBytes bytes) else none

/-- A leanSPHINCS signature of exactly its `signatureByteCount` bytes. -/
def sphincsSignature? (bytes : List UInt8) : Option Sphincs.Signature :=
  if bytes.length = Sphincs.signatureByteCount then some (Sphincs.Signature.ofBytes bytes) else none

/-! ## Programs -/

section

open LeanVM.Semantics LeanVM.Arithmetization
/-- The opcode of a code. -/
def opcodeOf? (c : K) : Option Opcode :=
  [Opcode.xor, .mulNative, .setConstant, .deref, .jump, .keccak].find? (·.code = c)

/-- A flag word. -/
def flagOf? (c : K) : Option Bool :=
  if c = 0 then some false else if c = 1 then some true else none

/-- The `DEREF` mode of its two flags. -/
def derefModeOf? (fpc ffp : K) : Option DerefMode :=
  if fpc = 0 ∧ ffp = 0 then some .cell
  else if fpc = 1 ∧ ffp = 0 then some .pc
  else if fpc = 0 ∧ ffp = 1 then some .fp
  else none

/-- The `KECCAK` flags of a flag word, `keccakFlagWord`'s inverse: none for a word with a bit
past the thirteen flags, two `place` bits, or flags that are no valid combination. -/
def keccakFlagsOf? (word : K) : Option KeccakFlags :=
  let bit (k : Nat) : Bool := (word.lane >>> k.toUInt64) &&& 1 == 1
  let places := (List.finRange 8).filter fun c ↦ bit (5 + c.val)
  if 2 ^ 13 ≤ word.lane.toNat ∨ 1 < places.length then none
  else
    let f : KeccakFlagBits :=
      { odd := bit 0, outOdd := bit 1, outTwo := bit 2, outAll := bit 3, val := bit 4,
        place := places.head? }
    if h : f.valid = true then some ⟨f, h⟩ else none

/-- The instruction of an entry (the inverse of `instructionEntry`, where it is one). -/
def instrOf? (e : Array K) : Option LeanIsaInstruction := do
  let op ← opcodeOf? (e.getD 0 0)
  let x (i : Nat) : K := e.getD i 0
  match op with
  | .xor => some (.xor (x 1) (x 2) (x 3))
  | .mulNative => some (.mulNative (x 1) (x 2) (x 3))
  | .setConstant => some (.setConstant (x 1) (E.ofLimbs (x 2) (x 3) (x 4)))
  | .deref => do
    let mode ← derefModeOf? (x 4) (x 5)
    some (.deref (x 1) (x 2) (x 3) mode)
  | .jump => some (.jump (x 1) (x 2) (x 3))
  | .keccak => do
    let flags ← keccakFlagsOf? (x 11)
    some (.keccak (quad (x 1) (x 2) (x 3) (x 4)) (x 5) (x 6) (x 7) (x 8) (pair (x 9) (x 10)) flags)

/-- The program a bytecode table encodes: `16 · 2^logSize` words, word `i + 2^logSize · s` slot
`s` of instruction `i`; checked to re-encode to the same words. -/
def decodeProgram (words : Array K) : Except String LeanIsaProgram := do
  let n := words.size / 16
  let logSize := Nat.log2 n
  unless 16 * 2 ^ logSize = words.size do throw "the bytecode is not 16 · 2^k words"
  if h : logSize ≤ maxLogBytecode then
    let mut code : Array LeanIsaInstruction := #[]
    for i in [0:n] do
      let e := (Array.range 13).map fun j ↦ words.getD (i + n * (3 + j)) 0
      match instrOf? e with
      | some ins => code := code.push ins
      | none => throw s!"instruction {i} does not decode"
    let prog : LeanIsaProgram := ⟨logSize, h, fun i ↦ code.getD i.val (.jump 0 0 0)⟩
    unless (LeanVM.bytecodeWords prog).toArray == words do throw "the bytecode does not re-encode"
    return prog
  else throw "the bytecode is too long"

end

end LeanVM.Cli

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

/-- An `E` element per sixteen bytes, its limbs `c0, c1`, `none` unless the bytes are whole
elements. -/
def scalarsOfBytes (bytes : ByteArray) : Option (Array E) :=
  if bytes.size % 16 = 0 then
    some ((Array.range (bytes.size / 16)).map fun i ↦
      E.ofLimbs (K.ofLane (laneAt bytes (16 * i))) (K.ofLane (laneAt bytes (16 * i + 8))))
  else none

/-- The `KECCAK` table's rows of `keccak_rows.txt` (`scripts/export-rust.sh`): a `<pc> <fp>` line per
row, as indices, read as the registers `(g^pc, g^fp)`. -/
def keccakRowsOf (text : String) : Except String (List (LeanVM.Semantics.Registers K)) :=
  ((text.splitOn "\n").filter (· ≠ "")).mapM fun line ↦
    match (line.splitOn " ").map String.toNat? with
    | [some pc, some fp] => pure ⟨addressOfIndex pc, addressOfIndex fp⟩
    | _ => throw s!"bad keccak_rows.txt line: {line}"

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
  [Opcode.xor, .mulNative, .setConstant, .deref, .jump, .keccak].find? (·.busCode = c)

/-- A flag word. -/
def flagOf? (c : K) : Option Bool :=
  if c = 0 then some false else if c = 1 then some true else none

/-- The `DEREF` mode of its two flags. -/
def derefModeOf? (fpc ffp : K) : Option DerefMode :=
  if fpc = 0 ∧ ffp = 0 then some .cell
  else if fpc = 1 ∧ ffp = 0 then some .pc
  else if fpc = 0 ∧ ffp = 1 then some .fp
  else none

/-- The `KECCAK` flags of a flag word (`keccakFlagWord`'s inverse where it is one; a word it does
not give decodes to flags of another word, which `decodeProgram`'s re-encoding rejects). -/
def keccakFlagsOf? (word : K) : Option KeccakFlags :=
  let bit (k : Nat) : Bool := (word.lane >>> k.toUInt64) &&& 1 == 1
  let one (k : Nat) : Option (Fin 8) := (List.finRange 8).find? fun s ↦ bit (k + s.val)
  if 2 ^ 30 ≤ word.lane.toNat then none
  else
    -- the fields in order: odd w0 w1 trunc more cont kp start chain nodeL nodeR shift dig sw enc
    let f : KeccakFlagBits := ⟨bit 0, bit 1, bit 2, bit 3, bit 4, bit 5 || bit 6, bit 7, bit 8,
      bit 9, bit 10, bit 11, one 12, bit 20, one 21, bit 29⟩
    if h : f.valid = true then some ⟨f, h⟩ else none

/-- The instruction of a bus entry (the inverse of `entry`, where it is one). -/
def instrOf? (e : Array K) : Option LeanIsaInstruction := do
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
    some (.keccak #v[x 1, x 2, x 3, x 4, x 5, x 6] (x 7) (x 8) (x 9) (x 10) (x 12) flags)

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

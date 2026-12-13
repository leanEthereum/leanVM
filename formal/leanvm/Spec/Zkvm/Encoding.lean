module

public import Security.Isa

/-!
# How the verifier receives a program and a public input

The bus code of each opcode, an instruction as sixteen `K` slots (specification §8.1), the program
as the table of words the verifier reads (`bytecodeWords`), and the public input as its digest
(`publicInputDigest`); and back, the program and the public input from the bytes of the verifier's
files (`decodeWords`, `decodeProgram`, `decodeDigest`). The ISA (`Security.Isa`) knows
none of this: it is how the proof system writes the ISA's objects down.
-/

@[expose] public section

namespace LeanVM.Parameters

open Common.Parameters

/-- The bus code of an opcode: `g^0, …, g^5` in constructor order (specification §6.4). -/
def Opcode.busCode : Opcode → K
  | .xor => addressOfIndex 0
  | .mulNative => addressOfIndex 1
  | .setConstant => addressOfIndex 2
  | .deref => addressOfIndex 3
  | .jump => addressOfIndex 4
  | .keccak => addressOfIndex 5

end LeanVM.Parameters

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics Common.Parameters

/-! ## The bytecode encoding (specification §8.1) -/

/-- The `DEREF` store-mode flags `(f_pc, f_fp)`: `cell ↦ (0, 0)`, `pc ↦ (1, 0)`, `fp ↦ (0, 1)`
(specification §7.4). -/
def derefFlags : DerefMode → K × K
  | .cell => (0, 0)
  | .pc => (1, 0)
  | .fp => (0, 1)

/-- `KECCAK`'s flag word: bit `0` `odd`, `1` `outOdd`, `2` `outTwo`, `3` `outAll`, `4` `val`,
`5 + c` under `place = some c`. -/
def keccakFlagWord (f : KeccakFlags) : K :=
  K.ofBits (f.odd.toNat + 2 * f.outOdd.toNat + 4 * f.outTwo.toNat + 8 * f.outAll.toNat +
    16 * f.val.toNat + (f.place.map fun c ↦ 2 ^ (5 + c.val)).getD 0)

/-- The bus entry of an instruction, `(opcode, op₁, …, op₁₂)`: slots 3 to 15 of specification
§8.1, the thirteen public columns: offsets as g-powers, a `SET` immediate as its two limbs, the
`DEREF` store-mode flags as `0` or `1`, `KECCAK`'s ten offsets and flag word, unused slots zero. -/
def busEntry : LeanIsaInstruction → Vector K 13
  | .xor oA oB oC => #v[Opcode.xor.busCode, oA, oB, oC, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | .mulNative oA oB oC => #v[Opcode.mulNative.busCode, oA, oB, oC, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | .setConstant o k =>
      #v[Opcode.setConstant.busCode, o, k.limb 0, k.limb 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | .deref o1 o2 o3 mode =>
      #v[Opcode.deref.busCode, o1, o2, o3, (derefFlags mode).1, (derefFlags mode).2, 0, 0, 0, 0,
        0, 0, 0]
  | .jump oc od of => #v[Opcode.jump.busCode, oc, od, of, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | .keccak om otail ob8 ocap oout ox flags =>
      #v[Opcode.keccak.busCode, om 0, om 1, om 2, om 3, otail, ob8, ocap, oout, ox 0, ox 1,
        keccakFlagWord flags, 0]

/-- The sixteen slots of an instruction (specification §8.1): the entry at slots 3 to 15, zero
at slots 0 to 2. -/
def instructionSlots (i : LeanIsaInstruction) : Vector K 16 :=
  let e := busEntry i
  #v[0, 0, 0, e[0], e[1], e[2], e[3], e[4], e[5], e[6], e[7], e[8], e[9], e[10], e[11], e[12]]

end LeanVM.Arithmetization

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Common Common.Parameters

/-- The bytecode the verifier reads: the sixteen slots of every instruction (`instructionSlots`),
slot by slot: word `i + 2^logSize · s` is slot `s` of instruction `i`. -/
def bytecodeWords (program : LeanIsaProgram) : List K :=
  (List.finRange 16).flatMap fun s ↦
    (List.finRange (2 ^ program.logSize)).map fun i ↦ (instructionSlots (program.instructions i))[s]

/-- The public input as the verifier reads it: its four lanes, the digest's four words. -/
def publicInputDigest (input : PublicInput) : Digest256 :=
  #v[(input.lanes 0).lane, (input.lanes 1).lane, (input.lanes 2).lane, (input.lanes 3).lane]

/-- The public input whose digest is `d` (`publicInputDigest`'s inverse): its four lanes as `K`
words. -/
def Semantics.PublicInput.ofDigest (d : Digest256) : PublicInput :=
  ⟨fun i ↦ K.ofLane d[i]⟩

end LeanVM

/-! ## Decoding: the program and the public input from the verifier's files

The bytecode file is the table of words, eight little-endian bytes each (`decodeWords`), and the
words are a program's when they are `16 · 2^k` words that decode slot by slot to instructions and
re-encode to themselves (`decodeProgram`), as the deployed verifier accepts a bytecode table
(`is_valid_encoding_of_a_leanisa_program`, `crates/verifier/src/bytecode.rs`). The public input
file is its 32 bytes, four little-endian words (`decodeDigest`). -/

namespace LeanVM.Protocol.Verifier

open Common Common.Parameters

/-- The 64-bit word of eight little-endian bytes. -/
def laneOfBytes (b : List UInt8) : UInt64 :=
  UInt64.ofNat ((List.range 8).foldr (fun i acc ↦ (b.getD i 0).toNat + 256 * acc) 0)

/-- Read `n` values of `size` bytes each with `decode`, and the bytes after them; `none` if the
bytes run out (checked on the next `size` bytes, not on the length of all the rest). -/
def readMany {α : Type} (size : Nat) (decode : List UInt8 → α) :
    Nat → List UInt8 → Option (List α × List UInt8)
  | 0, b => some ([], b)
  | n + 1, b =>
    if (b.take size).length = size then
      (readMany size decode n (b.drop size)).map fun r ↦ (decode (b.take size) :: r.1, r.2)
    else none

/-- The `K` word of eight little-endian bytes. -/
def kOfBytes (b : List UInt8) : K := K.ofLane (laneOfBytes b)

/-- The digest of 32 bytes, its four words little-endian. -/
def digestOfBytes (b : List UInt8) : Digest256 :=
  Vector.ofFn fun j : Fin 4 ↦ laneOfBytes (b.drop (8 * j))

/-- Read exactly the whole of a byte string as values of `size` bytes. -/
def decodeAll {α : Type} (size : Nat) (decode : List UInt8 → α) (b : List UInt8) :
    Option (List α) :=
  match readMany size decode (b.length / size) b with
  | some (xs, []) => some xs
  | _ => none

/-- `bytecode.bin`: the bytecode's words. -/
def decodeWords (b : List UInt8) : Option (List K) := decodeAll 8 kOfBytes b

/-- `public_input.bin`: the 32-byte public input. -/
def decodeDigest (b : List UInt8) : Option Digest256 :=
  if b.length = 32 then some (digestOfBytes b) else none

end LeanVM.Protocol.Verifier

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics Common.Parameters

/-- The opcode of a bus code. -/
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

/-- The instruction of a bus entry (the inverse of `busEntry`, where it is one). -/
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
    some (.keccak (quad (x 1) (x 2) (x 3) (x 4)) (x 5) (x 6) (x 7) (x 8) (pair (x 9) (x 10)) flags)

/-- The program a bytecode table's shape and slots give: `16 · 2^logSize` words, `logSize` at most
`maxLogBytecode`, instruction `i`'s bus entry its slots 3 to 15, words `i + 2^logSize · s`; not
checked to re-encode to the table. -/
def decodeTable (words : Array K) : Except String LeanIsaProgram := do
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

end LeanVM.Arithmetization

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Common.Parameters

/-- **The program a bytecode table encodes** (`bytecodeWords`' inverse): the program of its shape
and slots (`decodeTable`), checked to re-encode to exactly the table. -/
def decodeProgram (words : Array K) : Except String LeanIsaProgram :=
  match decodeTable words with
  | .ok program =>
    if (bytecodeWords program).toArray = words then .ok program
    else .error "the bytecode does not re-encode"
  | .error e => .error e

end LeanVM

end

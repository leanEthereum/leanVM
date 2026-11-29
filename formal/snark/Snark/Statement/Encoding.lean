module

public import Isa.Statement.LeanIsa

/-!
# How the verifier receives a program and a public input

The bus code of each opcode, an instruction as sixteen `K` slots (specification §8.1), the program
as the table of words the verifier reads (`bytecodeWords`), and the public input as its digest
(`publicInputDigest`). The ISA (`Isa.Statement.LeanIsa`) knows none of this: it is how the proof
system writes the ISA's objects down.
-/

@[expose] public section

namespace LeanVM.Parameters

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

open LeanVM.Parameters LeanVM.Semantics

/-! ## The bytecode encoding (specification §8.1) -/

/-- The `DEREF` store-mode flags `(f_pc, f_fp)`: `cell ↦ (0, 0)`, `pc ↦ (1, 0)`, `fp ↦ (0, 1)`
(`crates/isa/src/lib.rs`; specification §7.4). -/
def derefFlags : DerefMode → K × K
  | .cell => (0, 0)
  | .pc => (1, 0)
  | .fp => (0, 1)

/-- A layout flag as the bytecode carries it: `0` or `1` (`encode`,
`crates/isa/src/program.rs`). -/
def layoutFlagWord (b : Bool) : K := if b then 1 else 0

/-- `KECCAK`'s output flags `(out_two, out_all)`: whether output cell `1` is written, and whether
cells `2` to `12` are: `one ↦ (0, 0)`, `two ↦ (1, 0)`, `all ↦ (1, 1)` (`OutCells::flags`,
`crates/isa/src/lib.rs`; `encode`, `crates/isa/src/program.rs`). -/
def keccakOutputFlags (outCells : KeccakOutputCells) : K × K :=
  (layoutFlagWord (outCells != .one), layoutFlagWord (outCells == .all))

/-- The bus entry of an instruction, `(opcode, op₁, …, op₁₂)`: slots 3 to 15 of specification
§8.1, the thirteen public columns of `encode` (`crates/isa/src/program.rs`): offsets as
g-powers, a `SET` immediate as its two limbs, the `DEREF` store-mode flags and `KECCAK`'s
layout and output flags as `0` or `1`, unused slots zero. -/
def busEntry : LeanIsaInstruction → Vector K 13
  | .xor oA oB oC => #v[Opcode.xor.busCode, oA, oB, oC, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | .mulNative oA oB oC => #v[Opcode.mulNative.busCode, oA, oB, oC, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | .setConstant o k =>
      #v[Opcode.setConstant.busCode, o, k.limb 0, k.limb 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | .deref o1 o2 o3 mode =>
      #v[Opcode.deref.busCode, o1, o2, o3, (derefFlags mode).1, (derefFlags mode).2, 0, 0, 0, 0,
        0, 0, 0]
  | .jump oc od of => #v[Opcode.jump.busCode, oc, od, of, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | .keccak om otail ob8 ocap oout inOdd outOdd outCells =>
      #v[Opcode.keccak.busCode, om 0, om 1, om 2, om 3, otail, ob8, ocap, oout,
        layoutFlagWord inOdd, layoutFlagWord outOdd, (keccakOutputFlags outCells).1,
        (keccakOutputFlags outCells).2]

/-- The sixteen slots of an instruction (specification §8.1; `OPCODE_SLOT = 3`,
`crates/isa/src/program.rs`): the entry at slots 3 to 15, zero at slots 0 to 2. -/
def instructionSlots (i : LeanIsaInstruction) : Vector K 16 :=
  let e := busEntry i
  #v[0, 0, 0, e[0], e[1], e[2], e[3], e[4], e[5], e[6], e[7], e[8], e[9], e[10], e[11], e[12]]

end LeanVM.Arithmetization

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol

/-- The bytecode the verifier reads: the sixteen slots of every instruction (`instructionSlots`),
slot by slot: word `i + 2^logSize · s` is slot `s` of instruction `i`. -/
def bytecodeWords (program : LeanIsaProgram) : List K :=
  (List.finRange 16).flatMap fun s ↦
    (List.finRange (2 ^ program.logSize)).map fun i ↦ (instructionSlots (program.instructions i))[s]

/-- The public input as the verifier reads it: its four lanes, the digest's four words
(`public_input_bytes`, `crates/lean_vm_core/src/cpu/mod.rs`; `Digest::halves`,
`crates/verifier/src/hash.rs`). -/
def publicInputDigest (input : PublicInput) : Digest :=
  #v[(input.lanes 0).lane, (input.lanes 1).lane, (input.lanes 2).lane, (input.lanes 3).lane]

/-- The public input whose digest is `d` (`publicInputDigest`'s inverse): its four lanes as `K`
words. -/
def Semantics.PublicInput.ofDigest (d : Digest) : PublicInput :=
  ⟨![K.ofLane d[0], K.ofLane d[1], K.ofLane d[2], K.ofLane d[3]]⟩

end LeanVM

end

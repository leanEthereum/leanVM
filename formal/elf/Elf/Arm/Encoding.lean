module

public import Kraken.AArch64.Syntax

/-!
# The A64 encoding of the scalar instructions of `sphincs_verify` (statement)

`Encodes pc w i` says that the 32-bit word `w`, at address `pc`, is the A64 encoding of the Kraken
instruction `i`. It is a relation, with one constructor for each encoding it covers: the fixed bits
of the encoding as equations on bit fields of the word, the constraints the Arm Architecture
Reference Manual (Arm ARM, DDI 0487, chapter C6 "A64 Base Instruction Descriptions") puts on the
variable fields, and the instruction whose operands those fields give. Each constructor's docstring
names the manual's instruction and encoding and gives its bit diagram, from bit 31 to bit 0.

This file is a statement: it imports no proof and no decoder. `Elf.Arm.Encoding.Sound` proves that
the decoder of the linked-ELF checker returns only instructions that `Encodes` relates to the word,
and `Elf.Arm.Encoding.Det` that a word encodes at most one instruction.

What is trusted here:

- The constructors of `Encodes` and the helpers they use (`fld`, `gprs`, `zr`, `sp`, `sfW`, `sext`,
  the `…Code` tables, `bitmask`, `LogicalImm`, `extRegWidth`), as a transcription of the manual.
- The reading of an encoding as a Kraken instruction: which Kraken `Operation` an encoding is, and
  how Kraken writes its operands. A PC-relative target is the literal absolute address `.int64 a`;
  `Elf.Arm.ByteMachine.relativize` turns it into the offset Kraken's semantics reads.

`Encodes` covers the encodings the proved functions use, not the instruction set: a word of any
other encoding (floating point, SIMD, system, signed loads, …) encodes nothing. It is narrower
than the manual in one way: it leaves out the load and store encodings the manual calls CONSTRAINED
UNPREDICTABLE (`LDP` of one register twice, and writeback to a base register that is also
transferred).
-/

namespace NativeRustcArm.Encoding

@[expose] public section

/-- Bits `hi:lo` of the word, as a number. -/
def fld (w : UInt32) (hi lo : Nat) : Nat := w.toNat / 2 ^ lo % 2 ^ (hi - lo + 1)

/-- The general-purpose registers, by register number: `X0` to `X30`. Number 31 is not in the list;
it is the zero register or the stack pointer, by the operand. -/
def gprs : List XReg :=
  [.X0, .X1, .X2, .X3, .X4, .X5, .X6, .X7, .X8, .X9, .X10, .X11, .X12, .X13, .X14, .X15,
   .X16, .X17, .X18, .X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29, .X30]

/-- The register a 5-bit field `n` names where 31 is the zero register. -/
def zr (W : RegWidth) (n : Nat) : RegOrZr W :=
  .low (match gprs[n]? with | some r => .reg r | none => .XZR) W

/-- The register a 5-bit field `n` names where 31 is the stack pointer. -/
def sp (W : RegWidth) (n : Nat) : RegOrSp W :=
  .low (match gprs[n]? with | some r => .reg r | none => .SP) W

/-- The operation width the `sf` bit (bit 31) gives: 64-bit when set, 32-bit when clear. -/
def sfW (w : UInt32) : RegWidth := if fld w 31 31 = 1 then .W64 else .W32

/-- `SignExtend`: the `n`-bit field value `v` as a two's-complement integer. -/
def sext (v n : Nat) : Int := if v < 2 ^ (n - 1) then (v : Int) else (v : Int) - 2 ^ n

/-- The `cond` field of a condition code. -/
def condCode : CondCode → Nat
  | .EQ => 0 | .NE => 1 | .CS => 2 | .CC => 3 | .MI => 4 | .PL => 5 | .VS => 6 | .VC => 7
  | .HI => 8 | .LS => 9 | .GE => 10 | .LT => 11 | .GT => 12 | .LE => 13 | .AL => 14 | .NV => 15

/-- The `shift` field of a shifted-register operand. -/
def shiftCode : ShiftType → Nat
  | .LSL => 0 | .LSR => 1 | .ASR => 2 | .ROR => 3

/-- The `sh` bit of an add/subtract immediate: `LSL #12` when set. -/
def immShiftCode : ImmShift → Nat
  | .S0 => 0 | .S12 => 1

/-- The `hw` field of a move-wide immediate: the shift divided by 16. A 32-bit move has only the
shifts 0 and 16. -/
def movShiftCode {W : RegWidth} : MovShift W → Nat
  | .LSL0 => 0 | .LSL16 => 1 | .LSL32 => 2 | .LSL48 => 3

/-- The `option` field of an extended-register operand (`DecodeRegExtend`). -/
def extendCode : ExtendType → Nat
  | .UXTB => 0 | .UXTH => 1 | .UXTW => 2 | .UXTX => 3
  | .SXTB => 4 | .SXTH => 5 | .SXTW => 6 | .SXTX => 7

/-- The `imm3` field of an extended-register operand: the left shift, 0 to 4. -/
def extAmountCode : ExtendAmount → Nat
  | .E0 => 0 | .E1 => 1 | .E2 => 2 | .E3 => 3 | .E4 => 4

/-- The width of the `Rm` register of an extended-register operand of a `W`-bit operation: `W` for
`UXTX` and `SXTX`, 32 bits for the others. -/
def extRegWidth (W : RegWidth) : ExtendType → RegWidth
  | .UXTX | .SXTX => W
  | _ => .W32

/-- The `option` field of a register-offset address: `UXTW`, `LSL` (written `UXTX`), `SXTW` or
`SXTX`. The other four values are unallocated. -/
def memExtendCode : MemExtendType → Nat
  | .UXTW => 2 | .UXTX => 3 | .SXTW => 6 | .SXTX => 7

/-- The left shift of a register-offset address. -/
def memAmountCode : MemExtendAmount → Nat
  | .E0 => 0 | .E1 => 1 | .E2 => 2 | .E3 => 3

/-- The width of the index register of a register-offset address: 32 bits for `UXTW` and `SXTW`,
64 for `LSL` and `SXTX`. -/
def memIdxWidth : MemExtendType → RegWidth
  | .UXTW | .SXTW => .W32
  | .UXTX | .SXTX => .W64

/-- Bits 24:23 of a load/store pair: post-index, signed offset or pre-index. -/
def pairModeCode : Option Index → Nat
  | some .Post => 1 | none => 2 | some .Pre => 3

/-- The value of a bitmask immediate (`DecodeBitMasks`), bit by bit: an element of `esize` bits has
its low `s + 1` bits set and is rotated right by `r`, so bit `j` of the element is set when
`(j + r) mod esize ≤ s`; the element is repeated over `datasize` bits. -/
def bitmask (datasize esize r s : Nat) : Nat :=
  (List.range datasize).foldl
    (fun acc k => if (k % esize + r) % esize ≤ s then acc + 2 ^ k else acc) 0

/-- The fields `N`, `immr` and `imms` of a logical immediate of a `W`-bit operation encode `imm`
(`DecodeBitMasks`). The element size is 2 to the position of the highest set bit of
`N : NOT(imms)`; it is at least 2 and at most the operation's width, and the element is not all
ones. -/
def LogicalImm (W : RegWidth) (n immr imms : Nat) (imm : Int64) : Prop :=
  2 ≤ 2 ^ Nat.log2 (n * 64 + (63 - imms)) ∧
  2 ^ Nat.log2 (n * 64 + (63 - imms)) ≤ W.bits ∧
  imms % 2 ^ Nat.log2 (n * 64 + (63 - imms)) ≠ 2 ^ Nat.log2 (n * 64 + (63 - imms)) - 1 ∧
  imm = Int64.ofNat (bitmask W.bits (2 ^ Nat.log2 (n * 64 + (63 - imms)))
    (immr % 2 ^ Nat.log2 (n * 64 + (63 - imms))) (imms % 2 ^ Nat.log2 (n * 64 + (63 - imms))))

/-- The word `w`, at address `pc`, is the A64 encoding of the instruction. -/
inductive Encodes (pc : Nat) (w : UInt32) : Instr → Prop
  /-- `NOP`: `1101 0101 0000 0011 0010 0000 0001 1111`. -/
  | nop :
      w.toNat = 0xD503201F →
      Encodes pc w ⟨.W64, .NOP⟩
  /-- `ADR`: `0 immlo 10000 immhi Rd`. The target is the address of the instruction plus
  `SignExtend(immhi:immlo)`. -/
  | adr :
      fld w 31 31 = 0 →
      fld w 28 24 = 0b10000 →
      Encodes pc w ⟨.W64, .ADR (zr .W64 (fld w 4 0))
        (.int64 (Int64.ofNat pc + Int64.ofInt (sext (fld w 23 5 * 4 + fld w 30 29) 21)))⟩
  /-- `ADRP`: `1 immlo 10000 immhi Rd`. The target is the address of the instruction with its low
  12 bits clear, plus `SignExtend(immhi:immlo:Zeros(12))`. -/
  | adrp :
      fld w 31 31 = 1 →
      fld w 28 24 = 0b10000 →
      Encodes pc w ⟨.W64, .ADRP (zr .W64 (fld w 4 0))
        (.int64 (Int64.ofNat (pc / 4096 * 4096) +
          Int64.ofInt (sext (fld w 23 5 * 4 + fld w 30 29) 21 * 4096)))⟩
  /-- `ADD (immediate)`: `sf 0 0 100010 sh imm12 Rn Rd`. -/
  | add_imm (sh : ImmShift) :
      fld w 30 23 = 0b00100010 →
      fld w 22 22 = immShiftCode sh →
      Encodes pc w ⟨sfW w, .ADD_e (sp _ (fld w 4 0)) (sp _ (fld w 9 5))
        (.imm { imm := .int64 (Int64.ofNat (fld w 21 10)), shift := sh })⟩
  /-- `ADDS (immediate)`: `sf 0 1 100010 sh imm12 Rn Rd`. -/
  | adds_imm (sh : ImmShift) :
      fld w 30 23 = 0b01100010 →
      fld w 22 22 = immShiftCode sh →
      Encodes pc w ⟨sfW w, .ADDS_e (zr _ (fld w 4 0)) (sp _ (fld w 9 5))
        (.imm { imm := .int64 (Int64.ofNat (fld w 21 10)), shift := sh })⟩
  /-- `SUB (immediate)`: `sf 1 0 100010 sh imm12 Rn Rd`. -/
  | sub_imm (sh : ImmShift) :
      fld w 30 23 = 0b10100010 →
      fld w 22 22 = immShiftCode sh →
      Encodes pc w ⟨sfW w, .SUB_e (sp _ (fld w 4 0)) (sp _ (fld w 9 5))
        (.imm { imm := .int64 (Int64.ofNat (fld w 21 10)), shift := sh })⟩
  /-- `SUBS (immediate)`: `sf 1 1 100010 sh imm12 Rn Rd`. -/
  | subs_imm (sh : ImmShift) :
      fld w 30 23 = 0b11100010 →
      fld w 22 22 = immShiftCode sh →
      Encodes pc w ⟨sfW w, .SUBS_e (zr _ (fld w 4 0)) (sp _ (fld w 9 5))
        (.imm { imm := .int64 (Int64.ofNat (fld w 21 10)), shift := sh })⟩
  /-- `AND (immediate)`: `sf 00 100100 N immr imms Rn Rd`. -/
  | and_imm (imm : Int64) :
      fld w 30 23 = 0b00100100 →
      LogicalImm (sfW w) (fld w 22 22) (fld w 21 16) (fld w 15 10) imm →
      Encodes pc w ⟨sfW w, .AND_i (sp _ (fld w 4 0)) (zr _ (fld w 9 5)) (.int64 imm)⟩
  /-- `ORR (immediate)`: `sf 01 100100 N immr imms Rn Rd`. -/
  | orr_imm (imm : Int64) :
      fld w 30 23 = 0b01100100 →
      LogicalImm (sfW w) (fld w 22 22) (fld w 21 16) (fld w 15 10) imm →
      Encodes pc w ⟨sfW w, .ORR_i (sp _ (fld w 4 0)) (zr _ (fld w 9 5)) (.int64 imm)⟩
  /-- `EOR (immediate)`: `sf 10 100100 N immr imms Rn Rd`. -/
  | eor_imm (imm : Int64) :
      fld w 30 23 = 0b10100100 →
      LogicalImm (sfW w) (fld w 22 22) (fld w 21 16) (fld w 15 10) imm →
      Encodes pc w ⟨sfW w, .EOR_i (sp _ (fld w 4 0)) (zr _ (fld w 9 5)) (.int64 imm)⟩
  /-- `ANDS (immediate)`: `sf 11 100100 N immr imms Rn Rd`. -/
  | ands_imm (imm : Int64) :
      fld w 30 23 = 0b11100100 →
      LogicalImm (sfW w) (fld w 22 22) (fld w 21 16) (fld w 15 10) imm →
      Encodes pc w ⟨sfW w, .ANDS_i (zr _ (fld w 4 0)) (zr _ (fld w 9 5)) (.int64 imm)⟩
  /-- `MOVN`: `sf 00 100101 hw imm16 Rd`. A 32-bit move has `hw<1> = 0`. -/
  | movn (sh : MovShift (sfW w)) :
      fld w 30 23 = 0b00100101 →
      fld w 22 21 = movShiftCode sh →
      Encodes pc w ⟨sfW w, .MOVN (zr _ (fld w 4 0)) (.int64 (Int64.ofNat (fld w 20 5))) sh⟩
  /-- `MOVZ`: `sf 10 100101 hw imm16 Rd`. A 32-bit move has `hw<1> = 0`. -/
  | movz (sh : MovShift (sfW w)) :
      fld w 30 23 = 0b10100101 →
      fld w 22 21 = movShiftCode sh →
      Encodes pc w ⟨sfW w, .MOVZ (zr _ (fld w 4 0)) (.int64 (Int64.ofNat (fld w 20 5))) sh⟩
  /-- `MOVK`: `sf 11 100101 hw imm16 Rd`. A 32-bit move has `hw<1> = 0`. -/
  | movk (sh : MovShift (sfW w)) :
      fld w 30 23 = 0b11100101 →
      fld w 22 21 = movShiftCode sh →
      Encodes pc w ⟨sfW w, .MOVK (zr _ (fld w 4 0)) (.int64 (Int64.ofNat (fld w 20 5))) sh⟩
  /-- `SBFM`: `sf 00 100110 N immr imms Rn Rd`, with `N = sf`, and `immr<5> = imms<5> = 0` in a
  32-bit operation. -/
  | sbfm :
      fld w 30 23 = 0b00100110 →
      fld w 22 22 = fld w 31 31 →
      (fld w 31 31 = 0 → fld w 21 16 < 32 ∧ fld w 15 10 < 32) →
      Encodes pc w ⟨sfW w, .SBFM (zr _ (fld w 4 0)) (zr _ (fld w 9 5)) (fld w 21 16) (fld w 15 10)⟩
  /-- `BFM`: `sf 01 100110 N immr imms Rn Rd`, with `N = sf`, and `immr<5> = imms<5> = 0` in a
  32-bit operation. -/
  | bfm :
      fld w 30 23 = 0b01100110 →
      fld w 22 22 = fld w 31 31 →
      (fld w 31 31 = 0 → fld w 21 16 < 32 ∧ fld w 15 10 < 32) →
      Encodes pc w ⟨sfW w, .BFM (zr _ (fld w 4 0)) (zr _ (fld w 9 5)) (fld w 21 16) (fld w 15 10)⟩
  /-- `UBFM`: `sf 10 100110 N immr imms Rn Rd`, with `N = sf`, and `immr<5> = imms<5> = 0` in a
  32-bit operation. -/
  | ubfm :
      fld w 30 23 = 0b10100110 →
      fld w 22 22 = fld w 31 31 →
      (fld w 31 31 = 0 → fld w 21 16 < 32 ∧ fld w 15 10 < 32) →
      Encodes pc w ⟨sfW w, .UBFM (zr _ (fld w 4 0)) (zr _ (fld w 9 5)) (fld w 21 16) (fld w 15 10)⟩
  /-- `EXTR`: `sf 00 100111 N 0 Rm imms Rn Rd`, with `N = sf`, and `imms<5> = 0` in a 32-bit
  operation. -/
  | extr :
      fld w 30 23 = 0b00100111 →
      fld w 22 22 = fld w 31 31 →
      fld w 21 21 = 0 →
      (fld w 31 31 = 0 → fld w 15 10 < 32) →
      Encodes pc w ⟨sfW w, .EXTR (zr _ (fld w 4 0)) (zr _ (fld w 9 5)) (zr _ (fld w 20 16))
        (fld w 15 10)⟩
  /-- `B`: `0 00101 imm26`. The target is the address of the instruction plus
  `SignExtend(imm26:'00')`. -/
  | b :
      fld w 31 26 = 0b000101 →
      Encodes pc w ⟨.W64, .B (.int64 (Int64.ofNat pc + Int64.ofInt (sext (fld w 25 0) 26 * 4)))⟩
  /-- `BL`: `1 00101 imm26`. -/
  | bl :
      fld w 31 26 = 0b100101 →
      Encodes pc w ⟨.W64, .BL (.int64 (Int64.ofNat pc + Int64.ofInt (sext (fld w 25 0) 26 * 4)))⟩
  /-- `B.cond`: `0101010 0 imm19 0 cond`. -/
  | b_cond (c : CondCode) :
      fld w 31 24 = 0b01010100 →
      fld w 4 4 = 0 →
      fld w 3 0 = condCode c →
      Encodes pc w ⟨.W64, .B_cond c
        (.int64 (Int64.ofNat pc + Int64.ofInt (sext (fld w 23 5) 19 * 4)))⟩
  /-- `CBZ`: `sf 011010 0 imm19 Rt`. -/
  | cbz :
      fld w 30 24 = 0b0110100 →
      Encodes pc w ⟨sfW w, .CBZ (zr _ (fld w 4 0))
        (.int64 (Int64.ofNat pc + Int64.ofInt (sext (fld w 23 5) 19 * 4)))⟩
  /-- `CBNZ`: `sf 011010 1 imm19 Rt`. -/
  | cbnz :
      fld w 30 24 = 0b0110101 →
      Encodes pc w ⟨sfW w, .CBNZ (zr _ (fld w 4 0))
        (.int64 (Int64.ofNat pc + Int64.ofInt (sext (fld w 23 5) 19 * 4)))⟩
  /-- `TBZ`: `b5 011011 0 b40 imm14 Rt`. The bit tested is `b5:b40`, and the register is 64-bit
  when `b5` is set. -/
  | tbz :
      fld w 30 24 = 0b0110110 →
      Encodes pc w ⟨sfW w, .TBZ (zr _ (fld w 4 0)) (fld w 31 31 * 32 + fld w 23 19)
        (.int64 (Int64.ofNat pc + Int64.ofInt (sext (fld w 18 5) 14 * 4)))⟩
  /-- `TBNZ`: `b5 011011 1 b40 imm14 Rt`. -/
  | tbnz :
      fld w 30 24 = 0b0110111 →
      Encodes pc w ⟨sfW w, .TBNZ (zr _ (fld w 4 0)) (fld w 31 31 * 32 + fld w 23 19)
        (.int64 (Int64.ofNat pc + Int64.ofInt (sext (fld w 18 5) 14 * 4)))⟩
  /-- `BR`: `1101011 0000 11111 000000 Rn 00000`. -/
  | br :
      fld w 31 10 = 0b1101011000011111000000 →
      fld w 4 0 = 0 →
      Encodes pc w ⟨.W64, .BR (zr .W64 (fld w 9 5))⟩
  /-- `BLR`: `1101011 0001 11111 000000 Rn 00000`. -/
  | blr :
      fld w 31 10 = 0b1101011000111111000000 →
      fld w 4 0 = 0 →
      Encodes pc w ⟨.W64, .BLR (zr .W64 (fld w 9 5))⟩
  /-- `RET`: `1101011 0010 11111 000000 Rn 00000`. -/
  | ret :
      fld w 31 10 = 0b1101011001011111000000 →
      fld w 4 0 = 0 →
      Encodes pc w ⟨.W64, .RET (zr .W64 (fld w 9 5))⟩
  /-- `STP`, 32-bit, post-index (`idx = some .Post`), signed offset (`idx = none`) and pre-index
  (`idx = some .Pre`): `00 101 0 0 mode 0 imm7 Rt2 Rn Rt`, with `mode` 01, 10 or 11. The offset is
  `SignExtend(imm7)` times 4. With writeback, the base is the stack pointer or neither transferred
  register. -/
  | stp32 (idx : Option Index) :
      fld w 31 25 = 0b0010100 →
      fld w 22 22 = 0 →
      fld w 24 23 = pairModeCode idx →
      (idx = none ∨ fld w 9 5 = 31 ∨ (fld w 4 0 ≠ fld w 9 5 ∧ fld w 14 10 ≠ fld w 9 5)) →
      Encodes pc w ⟨.W32, .STP (zr .W32 (fld w 4 0)) (zr .W32 (fld w 14 10))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofInt (sext (fld w 21 15) 7 * 4)),
                        index := idx } }⟩
  /-- `LDP`, 32-bit, post-index (`idx = some .Post`), signed offset (`idx = none`) and pre-index
  (`idx = some .Pre`): `00 101 0 0 mode 1 imm7 Rt2 Rn Rt`, with `mode` 01, 10 or 11. The offset is
  `SignExtend(imm7)` times 4. `Rt` and `Rt2` differ. With writeback, the base is the stack pointer
  or neither transferred register. -/
  | ldp32 (idx : Option Index) :
      fld w 31 25 = 0b0010100 →
      fld w 22 22 = 1 →
      fld w 24 23 = pairModeCode idx →
      fld w 4 0 ≠ fld w 14 10 →
      (idx = none ∨ fld w 9 5 = 31 ∨ (fld w 4 0 ≠ fld w 9 5 ∧ fld w 14 10 ≠ fld w 9 5)) →
      Encodes pc w ⟨.W32, .LDP (zr .W32 (fld w 4 0)) (zr .W32 (fld w 14 10))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofInt (sext (fld w 21 15) 7 * 4)),
                        index := idx } }⟩
  /-- `STP`, 64-bit, post-index (`idx = some .Post`), signed offset (`idx = none`) and pre-index
  (`idx = some .Pre`): `10 101 0 0 mode 0 imm7 Rt2 Rn Rt`, with `mode` 01, 10 or 11. The offset is
  `SignExtend(imm7)` times 8. With writeback, the base is the stack pointer or neither transferred
  register. -/
  | stp64 (idx : Option Index) :
      fld w 31 25 = 0b1010100 →
      fld w 22 22 = 0 →
      fld w 24 23 = pairModeCode idx →
      (idx = none ∨ fld w 9 5 = 31 ∨ (fld w 4 0 ≠ fld w 9 5 ∧ fld w 14 10 ≠ fld w 9 5)) →
      Encodes pc w ⟨.W64, .STP (zr .W64 (fld w 4 0)) (zr .W64 (fld w 14 10))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofInt (sext (fld w 21 15) 7 * 8)),
                        index := idx } }⟩
  /-- `LDP`, 64-bit, post-index (`idx = some .Post`), signed offset (`idx = none`) and pre-index
  (`idx = some .Pre`): `10 101 0 0 mode 1 imm7 Rt2 Rn Rt`, with `mode` 01, 10 or 11. The offset is
  `SignExtend(imm7)` times 8. `Rt` and `Rt2` differ. With writeback, the base is the stack pointer
  or neither transferred register. -/
  | ldp64 (idx : Option Index) :
      fld w 31 25 = 0b1010100 →
      fld w 22 22 = 1 →
      fld w 24 23 = pairModeCode idx →
      fld w 4 0 ≠ fld w 14 10 →
      (idx = none ∨ fld w 9 5 = 31 ∨ (fld w 4 0 ≠ fld w 9 5 ∧ fld w 14 10 ≠ fld w 9 5)) →
      Encodes pc w ⟨.W64, .LDP (zr .W64 (fld w 4 0)) (zr .W64 (fld w 14 10))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofInt (sext (fld w 21 15) 7 * 8)),
                        index := idx } }⟩
  /-- `STRB (immediate)`, unsigned offset: `00 111 0 01 00 imm12 Rn Rt`. -/
  | strb_uimm :
      fld w 31 22 = 0b0011100100 →
      Encodes pc w ⟨.W32, .STRB (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofNat (fld w 21 10)), index := none } }⟩
  /-- `LDRB (immediate)`, unsigned offset: `00 111 0 01 01 imm12 Rn Rt`. -/
  | ldrb_uimm :
      fld w 31 22 = 0b0011100101 →
      Encodes pc w ⟨.W32, .LDRB (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofNat (fld w 21 10)), index := none } }⟩
  /-- `STRH (immediate)`, unsigned offset: `01 111 0 01 00 imm12 Rn Rt`. The offset is `imm12`
  times 2. -/
  | strh_uimm :
      fld w 31 22 = 0b0111100100 →
      Encodes pc w ⟨.W32, .STRH (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofNat (fld w 21 10 * 2)), index := none } }⟩
  /-- `LDRH (immediate)`, unsigned offset: `01 111 0 01 01 imm12 Rn Rt`. The offset is `imm12`
  times 2. -/
  | ldrh_uimm :
      fld w 31 22 = 0b0111100101 →
      Encodes pc w ⟨.W32, .LDRH (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofNat (fld w 21 10 * 2)), index := none } }⟩
  /-- `STR (immediate)`, 32-bit, unsigned offset: `10 111 0 01 00 imm12 Rn Rt`. The offset is
  `imm12` times 4. -/
  | str32_uimm :
      fld w 31 22 = 0b1011100100 →
      Encodes pc w ⟨.W32, .STR (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofNat (fld w 21 10 * 4)), index := none } }⟩
  /-- `LDR (immediate)`, 32-bit, unsigned offset: `10 111 0 01 01 imm12 Rn Rt`. The offset is
  `imm12` times 4. -/
  | ldr32_uimm :
      fld w 31 22 = 0b1011100101 →
      Encodes pc w ⟨.W32, .LDR (zr .W32 (fld w 4 0))
        (.addr { base := sp .W64 (fld w 9 5),
                 off := .imm { imm := .int64 (Int64.ofNat (fld w 21 10 * 4)), index := none } })⟩
  /-- `STR (immediate)`, 64-bit, unsigned offset: `11 111 0 01 00 imm12 Rn Rt`. The offset is
  `imm12` times 8. -/
  | str64_uimm :
      fld w 31 22 = 0b1111100100 →
      Encodes pc w ⟨.W64, .STR (zr .W64 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofNat (fld w 21 10 * 8)), index := none } }⟩
  /-- `LDR (immediate)`, 64-bit, unsigned offset: `11 111 0 01 01 imm12 Rn Rt`. The offset is
  `imm12` times 8. -/
  | ldr64_uimm :
      fld w 31 22 = 0b1111100101 →
      Encodes pc w ⟨.W64, .LDR (zr .W64 (fld w 4 0))
        (.addr { base := sp .W64 (fld w 9 5),
                 off := .imm { imm := .int64 (Int64.ofNat (fld w 21 10 * 8)), index := none } })⟩
  /-- `STURB`: `00 111 0 00 00 0 imm9 00 Rn Rt`. -/
  | sturb :
      fld w 31 21 = 0b00111000000 →
      fld w 11 10 = 0b00 →
      Encodes pc w ⟨.W32, .STURB (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5), imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)) }⟩
  /-- `LDURB`: `00 111 0 00 01 0 imm9 00 Rn Rt`. -/
  | ldurb :
      fld w 31 21 = 0b00111000010 →
      fld w 11 10 = 0b00 →
      Encodes pc w ⟨.W32, .LDURB (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5), imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)) }⟩
  /-- `STURH`: `01 111 0 00 00 0 imm9 00 Rn Rt`. -/
  | sturh :
      fld w 31 21 = 0b01111000000 →
      fld w 11 10 = 0b00 →
      Encodes pc w ⟨.W32, .STURH (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5), imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)) }⟩
  /-- `LDURH`: `01 111 0 00 01 0 imm9 00 Rn Rt`. -/
  | ldurh :
      fld w 31 21 = 0b01111000010 →
      fld w 11 10 = 0b00 →
      Encodes pc w ⟨.W32, .LDURH (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5), imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)) }⟩
  /-- `STUR`, 32-bit: `10 111 0 00 00 0 imm9 00 Rn Rt`. -/
  | stur32 :
      fld w 31 21 = 0b10111000000 →
      fld w 11 10 = 0b00 →
      Encodes pc w ⟨.W32, .STUR (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5), imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)) }⟩
  /-- `LDUR`, 32-bit: `10 111 0 00 01 0 imm9 00 Rn Rt`. -/
  | ldur32 :
      fld w 31 21 = 0b10111000010 →
      fld w 11 10 = 0b00 →
      Encodes pc w ⟨.W32, .LDUR (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5), imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)) }⟩
  /-- `STUR`, 64-bit: `11 111 0 00 00 0 imm9 00 Rn Rt`. -/
  | stur64 :
      fld w 31 21 = 0b11111000000 →
      fld w 11 10 = 0b00 →
      Encodes pc w ⟨.W64, .STUR (zr .W64 (fld w 4 0))
        { base := sp .W64 (fld w 9 5), imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)) }⟩
  /-- `LDUR`, 64-bit: `11 111 0 00 01 0 imm9 00 Rn Rt`. -/
  | ldur64 :
      fld w 31 21 = 0b11111000010 →
      fld w 11 10 = 0b00 →
      Encodes pc w ⟨.W64, .LDUR (zr .W64 (fld w 4 0))
        { base := sp .W64 (fld w 9 5), imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)) }⟩
  /-- `STRB (immediate)`, post-index: `00 111 0 00 00 0 imm9 01 Rn Rt`. The base is the stack
  pointer or is not `Rt`. -/
  | strb_post :
      fld w 31 21 = 0b00111000000 →
      fld w 11 10 = 0b01 →
      (fld w 9 5 = 31 ∨ fld w 4 0 ≠ fld w 9 5) →
      Encodes pc w ⟨.W32, .STRB (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)),
                        index := some .Post } }⟩
  /-- `LDRB (immediate)`, post-index: `00 111 0 00 01 0 imm9 01 Rn Rt`. The base is the stack
  pointer or is not `Rt`. -/
  | ldrb_post :
      fld w 31 21 = 0b00111000010 →
      fld w 11 10 = 0b01 →
      (fld w 9 5 = 31 ∨ fld w 4 0 ≠ fld w 9 5) →
      Encodes pc w ⟨.W32, .LDRB (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)),
                        index := some .Post } }⟩
  /-- `STRH (immediate)`, post-index: `01 111 0 00 00 0 imm9 01 Rn Rt`. The base is the stack
  pointer or is not `Rt`. -/
  | strh_post :
      fld w 31 21 = 0b01111000000 →
      fld w 11 10 = 0b01 →
      (fld w 9 5 = 31 ∨ fld w 4 0 ≠ fld w 9 5) →
      Encodes pc w ⟨.W32, .STRH (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)),
                        index := some .Post } }⟩
  /-- `LDRH (immediate)`, post-index: `01 111 0 00 01 0 imm9 01 Rn Rt`. The base is the stack
  pointer or is not `Rt`. -/
  | ldrh_post :
      fld w 31 21 = 0b01111000010 →
      fld w 11 10 = 0b01 →
      (fld w 9 5 = 31 ∨ fld w 4 0 ≠ fld w 9 5) →
      Encodes pc w ⟨.W32, .LDRH (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)),
                        index := some .Post } }⟩
  /-- `STR (immediate)`, 32-bit, post-index: `10 111 0 00 00 0 imm9 01 Rn Rt`. The base is the
  stack pointer or is not `Rt`. -/
  | str32_post :
      fld w 31 21 = 0b10111000000 →
      fld w 11 10 = 0b01 →
      (fld w 9 5 = 31 ∨ fld w 4 0 ≠ fld w 9 5) →
      Encodes pc w ⟨.W32, .STR (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)),
                        index := some .Post } }⟩
  /-- `LDR (immediate)`, 32-bit, post-index: `10 111 0 00 01 0 imm9 01 Rn Rt`. The base is the
  stack pointer or is not `Rt`. -/
  | ldr32_post :
      fld w 31 21 = 0b10111000010 →
      fld w 11 10 = 0b01 →
      (fld w 9 5 = 31 ∨ fld w 4 0 ≠ fld w 9 5) →
      Encodes pc w ⟨.W32, .LDR (zr .W32 (fld w 4 0))
        (.addr { base := sp .W64 (fld w 9 5),
                 off := .imm { imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)),
                               index := some .Post } })⟩
  /-- `STR (immediate)`, 64-bit, post-index: `11 111 0 00 00 0 imm9 01 Rn Rt`. The base is the
  stack pointer or is not `Rt`. -/
  | str64_post :
      fld w 31 21 = 0b11111000000 →
      fld w 11 10 = 0b01 →
      (fld w 9 5 = 31 ∨ fld w 4 0 ≠ fld w 9 5) →
      Encodes pc w ⟨.W64, .STR (zr .W64 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)),
                        index := some .Post } }⟩
  /-- `LDR (immediate)`, 64-bit, post-index: `11 111 0 00 01 0 imm9 01 Rn Rt`. The base is the
  stack pointer or is not `Rt`. -/
  | ldr64_post :
      fld w 31 21 = 0b11111000010 →
      fld w 11 10 = 0b01 →
      (fld w 9 5 = 31 ∨ fld w 4 0 ≠ fld w 9 5) →
      Encodes pc w ⟨.W64, .LDR (zr .W64 (fld w 4 0))
        (.addr { base := sp .W64 (fld w 9 5),
                 off := .imm { imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)),
                               index := some .Post } })⟩
  /-- `STRB (immediate)`, pre-index: `00 111 0 00 00 0 imm9 11 Rn Rt`. The base is the stack
  pointer or is not `Rt`. -/
  | strb_pre :
      fld w 31 21 = 0b00111000000 →
      fld w 11 10 = 0b11 →
      (fld w 9 5 = 31 ∨ fld w 4 0 ≠ fld w 9 5) →
      Encodes pc w ⟨.W32, .STRB (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)),
                        index := some .Pre } }⟩
  /-- `LDRB (immediate)`, pre-index: `00 111 0 00 01 0 imm9 11 Rn Rt`. The base is the stack
  pointer or is not `Rt`. -/
  | ldrb_pre :
      fld w 31 21 = 0b00111000010 →
      fld w 11 10 = 0b11 →
      (fld w 9 5 = 31 ∨ fld w 4 0 ≠ fld w 9 5) →
      Encodes pc w ⟨.W32, .LDRB (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)),
                        index := some .Pre } }⟩
  /-- `STRH (immediate)`, pre-index: `01 111 0 00 00 0 imm9 11 Rn Rt`. The base is the stack
  pointer or is not `Rt`. -/
  | strh_pre :
      fld w 31 21 = 0b01111000000 →
      fld w 11 10 = 0b11 →
      (fld w 9 5 = 31 ∨ fld w 4 0 ≠ fld w 9 5) →
      Encodes pc w ⟨.W32, .STRH (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)),
                        index := some .Pre } }⟩
  /-- `LDRH (immediate)`, pre-index: `01 111 0 00 01 0 imm9 11 Rn Rt`. The base is the stack
  pointer or is not `Rt`. -/
  | ldrh_pre :
      fld w 31 21 = 0b01111000010 →
      fld w 11 10 = 0b11 →
      (fld w 9 5 = 31 ∨ fld w 4 0 ≠ fld w 9 5) →
      Encodes pc w ⟨.W32, .LDRH (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)),
                        index := some .Pre } }⟩
  /-- `STR (immediate)`, 32-bit, pre-index: `10 111 0 00 00 0 imm9 11 Rn Rt`. The base is the
  stack pointer or is not `Rt`. -/
  | str32_pre :
      fld w 31 21 = 0b10111000000 →
      fld w 11 10 = 0b11 →
      (fld w 9 5 = 31 ∨ fld w 4 0 ≠ fld w 9 5) →
      Encodes pc w ⟨.W32, .STR (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)),
                        index := some .Pre } }⟩
  /-- `LDR (immediate)`, 32-bit, pre-index: `10 111 0 00 01 0 imm9 11 Rn Rt`. The base is the
  stack pointer or is not `Rt`. -/
  | ldr32_pre :
      fld w 31 21 = 0b10111000010 →
      fld w 11 10 = 0b11 →
      (fld w 9 5 = 31 ∨ fld w 4 0 ≠ fld w 9 5) →
      Encodes pc w ⟨.W32, .LDR (zr .W32 (fld w 4 0))
        (.addr { base := sp .W64 (fld w 9 5),
                 off := .imm { imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)),
                               index := some .Pre } })⟩
  /-- `STR (immediate)`, 64-bit, pre-index: `11 111 0 00 00 0 imm9 11 Rn Rt`. The base is the
  stack pointer or is not `Rt`. -/
  | str64_pre :
      fld w 31 21 = 0b11111000000 →
      fld w 11 10 = 0b11 →
      (fld w 9 5 = 31 ∨ fld w 4 0 ≠ fld w 9 5) →
      Encodes pc w ⟨.W64, .STR (zr .W64 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .imm { imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)),
                        index := some .Pre } }⟩
  /-- `LDR (immediate)`, 64-bit, pre-index: `11 111 0 00 01 0 imm9 11 Rn Rt`. The base is the
  stack pointer or is not `Rt`. -/
  | ldr64_pre :
      fld w 31 21 = 0b11111000010 →
      fld w 11 10 = 0b11 →
      (fld w 9 5 = 31 ∨ fld w 4 0 ≠ fld w 9 5) →
      Encodes pc w ⟨.W64, .LDR (zr .W64 (fld w 4 0))
        (.addr { base := sp .W64 (fld w 9 5),
                 off := .imm { imm := .int64 (Int64.ofInt (sext (fld w 20 12) 9)),
                               index := some .Pre } })⟩
  /-- `STRB (register)`: `00 111 0 00 00 1 Rm option S 10 Rn Rt`. The index is shifted left by 0
  when `S` is set (no shift). -/
  | strb_reg (ext : MemExtendType) (amt : MemExtendAmount) :
      fld w 31 21 = 0b00111000001 →
      fld w 11 10 = 0b10 →
      fld w 15 13 = memExtendCode ext →
      amt = .E0 →
      Encodes pc w ⟨.W32, .STRB (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .reg { reg := ⟨memIdxWidth ext, zr _ (fld w 20 16)⟩,
                        ext := { type := ext, amount := amt } } }⟩
  /-- `LDRB (register)`: `00 111 0 00 01 1 Rm option S 10 Rn Rt`. The index is shifted left by 0
  when `S` is set (no shift). -/
  | ldrb_reg (ext : MemExtendType) (amt : MemExtendAmount) :
      fld w 31 21 = 0b00111000011 →
      fld w 11 10 = 0b10 →
      fld w 15 13 = memExtendCode ext →
      amt = .E0 →
      Encodes pc w ⟨.W32, .LDRB (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .reg { reg := ⟨memIdxWidth ext, zr _ (fld w 20 16)⟩,
                        ext := { type := ext, amount := amt } } }⟩
  /-- `STRH (register)`: `01 111 0 00 00 1 Rm option S 10 Rn Rt`. The index is shifted left by 1
  when `S` is set. -/
  | strh_reg (ext : MemExtendType) (amt : MemExtendAmount) :
      fld w 31 21 = 0b01111000001 →
      fld w 11 10 = 0b10 →
      fld w 15 13 = memExtendCode ext →
      fld w 12 12 = memAmountCode amt →
      Encodes pc w ⟨.W32, .STRH (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .reg { reg := ⟨memIdxWidth ext, zr _ (fld w 20 16)⟩,
                        ext := { type := ext, amount := amt } } }⟩
  /-- `LDRH (register)`: `01 111 0 00 01 1 Rm option S 10 Rn Rt`. The index is shifted left by 1
  when `S` is set. -/
  | ldrh_reg (ext : MemExtendType) (amt : MemExtendAmount) :
      fld w 31 21 = 0b01111000011 →
      fld w 11 10 = 0b10 →
      fld w 15 13 = memExtendCode ext →
      fld w 12 12 = memAmountCode amt →
      Encodes pc w ⟨.W32, .LDRH (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .reg { reg := ⟨memIdxWidth ext, zr _ (fld w 20 16)⟩,
                        ext := { type := ext, amount := amt } } }⟩
  /-- `STR (register)`, 32-bit: `10 111 0 00 00 1 Rm option S 10 Rn Rt`. The index is shifted left
  by 2 when `S` is set. -/
  | str32_reg (ext : MemExtendType) (amt : MemExtendAmount) :
      fld w 31 21 = 0b10111000001 →
      fld w 11 10 = 0b10 →
      fld w 15 13 = memExtendCode ext →
      fld w 12 12 * 2 = memAmountCode amt →
      Encodes pc w ⟨.W32, .STR (zr .W32 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .reg { reg := ⟨memIdxWidth ext, zr _ (fld w 20 16)⟩,
                        ext := { type := ext, amount := amt } } }⟩
  /-- `LDR (register)`, 32-bit: `10 111 0 00 01 1 Rm option S 10 Rn Rt`. The index is shifted left
  by 2 when `S` is set. -/
  | ldr32_reg (ext : MemExtendType) (amt : MemExtendAmount) :
      fld w 31 21 = 0b10111000011 →
      fld w 11 10 = 0b10 →
      fld w 15 13 = memExtendCode ext →
      fld w 12 12 * 2 = memAmountCode amt →
      Encodes pc w ⟨.W32, .LDR (zr .W32 (fld w 4 0))
        (.addr { base := sp .W64 (fld w 9 5),
                 off := .reg { reg := ⟨memIdxWidth ext, zr _ (fld w 20 16)⟩,
                               ext := { type := ext, amount := amt } } })⟩
  /-- `STR (register)`, 64-bit: `11 111 0 00 00 1 Rm option S 10 Rn Rt`. The index is shifted left
  by 3 when `S` is set. -/
  | str64_reg (ext : MemExtendType) (amt : MemExtendAmount) :
      fld w 31 21 = 0b11111000001 →
      fld w 11 10 = 0b10 →
      fld w 15 13 = memExtendCode ext →
      fld w 12 12 * 3 = memAmountCode amt →
      Encodes pc w ⟨.W64, .STR (zr .W64 (fld w 4 0))
        { base := sp .W64 (fld w 9 5),
          off := .reg { reg := ⟨memIdxWidth ext, zr _ (fld w 20 16)⟩,
                        ext := { type := ext, amount := amt } } }⟩
  /-- `LDR (register)`, 64-bit: `11 111 0 00 01 1 Rm option S 10 Rn Rt`. The index is shifted left
  by 3 when `S` is set. -/
  | ldr64_reg (ext : MemExtendType) (amt : MemExtendAmount) :
      fld w 31 21 = 0b11111000011 →
      fld w 11 10 = 0b10 →
      fld w 15 13 = memExtendCode ext →
      fld w 12 12 * 3 = memAmountCode amt →
      Encodes pc w ⟨.W64, .LDR (zr .W64 (fld w 4 0))
        (.addr { base := sp .W64 (fld w 9 5),
                 off := .reg { reg := ⟨memIdxWidth ext, zr _ (fld w 20 16)⟩,
                               ext := { type := ext, amount := amt } } })⟩
  /-- `AND (shifted register)`: `sf 00 01010 shift 0 Rm imm6 Rn Rd`, with `imm6<5> = 0` in a
  32-bit operation. -/
  | and_s (sh : ShiftType) :
      fld w 30 24 = 0b0001010 →
      fld w 21 21 = 0 →
      fld w 23 22 = shiftCode sh →
      (fld w 31 31 = 0 → fld w 15 10 < 32) →
      Encodes pc w ⟨sfW w, .AND_s (zr _ (fld w 4 0)) (zr _ (fld w 9 5))
        { reg := zr _ (fld w 20 16), amount := Int64.ofNat (fld w 15 10), shift := sh }⟩
  /-- `BIC (shifted register)`: `sf 00 01010 shift 1 Rm imm6 Rn Rd`, with `imm6<5> = 0` in a
  32-bit operation. -/
  | bic_s (sh : ShiftType) :
      fld w 30 24 = 0b0001010 →
      fld w 21 21 = 1 →
      fld w 23 22 = shiftCode sh →
      (fld w 31 31 = 0 → fld w 15 10 < 32) →
      Encodes pc w ⟨sfW w, .BIC_s (zr _ (fld w 4 0)) (zr _ (fld w 9 5))
        { reg := zr _ (fld w 20 16), amount := Int64.ofNat (fld w 15 10), shift := sh }⟩
  /-- `ORR (shifted register)`: `sf 01 01010 shift 0 Rm imm6 Rn Rd`, with `imm6<5> = 0` in a
  32-bit operation. -/
  | orr_s (sh : ShiftType) :
      fld w 30 24 = 0b0101010 →
      fld w 21 21 = 0 →
      fld w 23 22 = shiftCode sh →
      (fld w 31 31 = 0 → fld w 15 10 < 32) →
      Encodes pc w ⟨sfW w, .ORR_s (zr _ (fld w 4 0)) (zr _ (fld w 9 5))
        { reg := zr _ (fld w 20 16), amount := Int64.ofNat (fld w 15 10), shift := sh }⟩
  /-- `ORN (shifted register)`: `sf 01 01010 shift 1 Rm imm6 Rn Rd`, with `imm6<5> = 0` in a
  32-bit operation. -/
  | orn_s (sh : ShiftType) :
      fld w 30 24 = 0b0101010 →
      fld w 21 21 = 1 →
      fld w 23 22 = shiftCode sh →
      (fld w 31 31 = 0 → fld w 15 10 < 32) →
      Encodes pc w ⟨sfW w, .ORN_s (zr _ (fld w 4 0)) (zr _ (fld w 9 5))
        { reg := zr _ (fld w 20 16), amount := Int64.ofNat (fld w 15 10), shift := sh }⟩
  /-- `EOR (shifted register)`: `sf 10 01010 shift 0 Rm imm6 Rn Rd`, with `imm6<5> = 0` in a
  32-bit operation. -/
  | eor_s (sh : ShiftType) :
      fld w 30 24 = 0b1001010 →
      fld w 21 21 = 0 →
      fld w 23 22 = shiftCode sh →
      (fld w 31 31 = 0 → fld w 15 10 < 32) →
      Encodes pc w ⟨sfW w, .EOR_s (zr _ (fld w 4 0)) (zr _ (fld w 9 5))
        { reg := zr _ (fld w 20 16), amount := Int64.ofNat (fld w 15 10), shift := sh }⟩
  /-- `EON (shifted register)`: `sf 10 01010 shift 1 Rm imm6 Rn Rd`, with `imm6<5> = 0` in a
  32-bit operation. -/
  | eon_s (sh : ShiftType) :
      fld w 30 24 = 0b1001010 →
      fld w 21 21 = 1 →
      fld w 23 22 = shiftCode sh →
      (fld w 31 31 = 0 → fld w 15 10 < 32) →
      Encodes pc w ⟨sfW w, .EON_s (zr _ (fld w 4 0)) (zr _ (fld w 9 5))
        { reg := zr _ (fld w 20 16), amount := Int64.ofNat (fld w 15 10), shift := sh }⟩
  /-- `ANDS (shifted register)`: `sf 11 01010 shift 0 Rm imm6 Rn Rd`, with `imm6<5> = 0` in a
  32-bit operation. -/
  | ands_s (sh : ShiftType) :
      fld w 30 24 = 0b1101010 →
      fld w 21 21 = 0 →
      fld w 23 22 = shiftCode sh →
      (fld w 31 31 = 0 → fld w 15 10 < 32) →
      Encodes pc w ⟨sfW w, .ANDS_s (zr _ (fld w 4 0)) (zr _ (fld w 9 5))
        { reg := zr _ (fld w 20 16), amount := Int64.ofNat (fld w 15 10), shift := sh }⟩
  /-- `BICS (shifted register)`: `sf 11 01010 shift 1 Rm imm6 Rn Rd`, with `imm6<5> = 0` in a
  32-bit operation. -/
  | bics_s (sh : ShiftType) :
      fld w 30 24 = 0b1101010 →
      fld w 21 21 = 1 →
      fld w 23 22 = shiftCode sh →
      (fld w 31 31 = 0 → fld w 15 10 < 32) →
      Encodes pc w ⟨sfW w, .BICS_s (zr _ (fld w 4 0)) (zr _ (fld w 9 5))
        { reg := zr _ (fld w 20 16), amount := Int64.ofNat (fld w 15 10), shift := sh }⟩
  /-- `ADD (shifted register)`: `sf 0 0 01011 shift 0 Rm imm6 Rn Rd`, with `shift` not `11`, and
  `imm6<5> = 0` in a 32-bit operation. -/
  | add_s (sh : ShiftType) :
      fld w 30 24 = 0b0001011 →
      fld w 21 21 = 0 →
      fld w 23 22 = shiftCode sh →
      sh ≠ .ROR →
      (fld w 31 31 = 0 → fld w 15 10 < 32) →
      Encodes pc w ⟨sfW w, .ADD_s (zr _ (fld w 4 0)) (zr _ (fld w 9 5))
        { reg := zr _ (fld w 20 16), amount := Int64.ofNat (fld w 15 10), shift := sh }⟩
  /-- `ADDS (shifted register)`: `sf 0 1 01011 shift 0 Rm imm6 Rn Rd`, with `shift` not `11`, and
  `imm6<5> = 0` in a 32-bit operation. -/
  | adds_s (sh : ShiftType) :
      fld w 30 24 = 0b0101011 →
      fld w 21 21 = 0 →
      fld w 23 22 = shiftCode sh →
      sh ≠ .ROR →
      (fld w 31 31 = 0 → fld w 15 10 < 32) →
      Encodes pc w ⟨sfW w, .ADDS_s (zr _ (fld w 4 0)) (zr _ (fld w 9 5))
        { reg := zr _ (fld w 20 16), amount := Int64.ofNat (fld w 15 10), shift := sh }⟩
  /-- `SUB (shifted register)`: `sf 1 0 01011 shift 0 Rm imm6 Rn Rd`, with `shift` not `11`, and
  `imm6<5> = 0` in a 32-bit operation. -/
  | sub_s (sh : ShiftType) :
      fld w 30 24 = 0b1001011 →
      fld w 21 21 = 0 →
      fld w 23 22 = shiftCode sh →
      sh ≠ .ROR →
      (fld w 31 31 = 0 → fld w 15 10 < 32) →
      Encodes pc w ⟨sfW w, .SUB_s (zr _ (fld w 4 0)) (zr _ (fld w 9 5))
        { reg := zr _ (fld w 20 16), amount := Int64.ofNat (fld w 15 10), shift := sh }⟩
  /-- `SUBS (shifted register)`: `sf 1 1 01011 shift 0 Rm imm6 Rn Rd`, with `shift` not `11`, and
  `imm6<5> = 0` in a 32-bit operation. -/
  | subs_s (sh : ShiftType) :
      fld w 30 24 = 0b1101011 →
      fld w 21 21 = 0 →
      fld w 23 22 = shiftCode sh →
      sh ≠ .ROR →
      (fld w 31 31 = 0 → fld w 15 10 < 32) →
      Encodes pc w ⟨sfW w, .SUBS_s (zr _ (fld w 4 0)) (zr _ (fld w 9 5))
        { reg := zr _ (fld w 20 16), amount := Int64.ofNat (fld w 15 10), shift := sh }⟩
  /-- `ADD (extended register)`: `sf 0 0 01011 00 1 Rm option imm3 Rn Rd`, with `imm3` at most 4.
  -/
  | add_ext (ext : ExtendType) (amt : ExtendAmount) :
      fld w 30 24 = 0b0001011 →
      fld w 23 21 = 0b001 →
      fld w 15 13 = extendCode ext →
      fld w 12 10 = extAmountCode amt →
      Encodes pc w ⟨sfW w, .ADD_e (sp _ (fld w 4 0)) (sp _ (fld w 9 5))
        (.ext { reg := ⟨extRegWidth (sfW w) ext, zr _ (fld w 20 16)⟩,
                ext := { type := ext, amount := amt } })⟩
  /-- `ADDS (extended register)`: `sf 0 1 01011 00 1 Rm option imm3 Rn Rd`, with `imm3` at most 4.
  -/
  | adds_ext (ext : ExtendType) (amt : ExtendAmount) :
      fld w 30 24 = 0b0101011 →
      fld w 23 21 = 0b001 →
      fld w 15 13 = extendCode ext →
      fld w 12 10 = extAmountCode amt →
      Encodes pc w ⟨sfW w, .ADDS_e (zr _ (fld w 4 0)) (sp _ (fld w 9 5))
        (.ext { reg := ⟨extRegWidth (sfW w) ext, zr _ (fld w 20 16)⟩,
                ext := { type := ext, amount := amt } })⟩
  /-- `SUB (extended register)`: `sf 1 0 01011 00 1 Rm option imm3 Rn Rd`, with `imm3` at most 4.
  -/
  | sub_ext (ext : ExtendType) (amt : ExtendAmount) :
      fld w 30 24 = 0b1001011 →
      fld w 23 21 = 0b001 →
      fld w 15 13 = extendCode ext →
      fld w 12 10 = extAmountCode amt →
      Encodes pc w ⟨sfW w, .SUB_e (sp _ (fld w 4 0)) (sp _ (fld w 9 5))
        (.ext { reg := ⟨extRegWidth (sfW w) ext, zr _ (fld w 20 16)⟩,
                ext := { type := ext, amount := amt } })⟩
  /-- `SUBS (extended register)`: `sf 1 1 01011 00 1 Rm option imm3 Rn Rd`, with `imm3` at most 4.
  -/
  | subs_ext (ext : ExtendType) (amt : ExtendAmount) :
      fld w 30 24 = 0b1101011 →
      fld w 23 21 = 0b001 →
      fld w 15 13 = extendCode ext →
      fld w 12 10 = extAmountCode amt →
      Encodes pc w ⟨sfW w, .SUBS_e (zr _ (fld w 4 0)) (sp _ (fld w 9 5))
        (.ext { reg := ⟨extRegWidth (sfW w) ext, zr _ (fld w 20 16)⟩,
                ext := { type := ext, amount := amt } })⟩
  /-- `CCMN (immediate)`: `sf 0 1 11010010 imm5 cond 1 0 Rn 0 nzcv`. -/
  | ccmn_imm (c : CondCode) :
      fld w 30 21 = 0b0111010010 →
      fld w 11 10 = 0b10 →
      fld w 4 4 = 0 →
      fld w 15 12 = condCode c →
      Encodes pc w ⟨sfW w, .CCMN_imm (zr _ (fld w 9 5)) (fld w 20 16) (fld w 3 0) c⟩
  /-- `CCMP (immediate)`: `sf 1 1 11010010 imm5 cond 1 0 Rn 0 nzcv`. -/
  | ccmp_imm (c : CondCode) :
      fld w 30 21 = 0b1111010010 →
      fld w 11 10 = 0b10 →
      fld w 4 4 = 0 →
      fld w 15 12 = condCode c →
      Encodes pc w ⟨sfW w, .CCMP_imm (zr _ (fld w 9 5)) (fld w 20 16) (fld w 3 0) c⟩
  /-- `CCMN (register)`: `sf 0 1 11010010 Rm cond 0 0 Rn 0 nzcv`. -/
  | ccmn_reg (c : CondCode) :
      fld w 30 21 = 0b0111010010 →
      fld w 11 10 = 0b00 →
      fld w 4 4 = 0 →
      fld w 15 12 = condCode c →
      Encodes pc w ⟨sfW w, .CCMN_reg (zr _ (fld w 9 5)) (zr _ (fld w 20 16)) (fld w 3 0) c⟩
  /-- `CCMP (register)`: `sf 1 1 11010010 Rm cond 0 0 Rn 0 nzcv`. -/
  | ccmp_reg (c : CondCode) :
      fld w 30 21 = 0b1111010010 →
      fld w 11 10 = 0b00 →
      fld w 4 4 = 0 →
      fld w 15 12 = condCode c →
      Encodes pc w ⟨sfW w, .CCMP_reg (zr _ (fld w 9 5)) (zr _ (fld w 20 16)) (fld w 3 0) c⟩
  /-- `CSEL`: `sf 0 0 11010100 Rm cond 0 0 Rn Rd`. -/
  | csel (c : CondCode) :
      fld w 30 21 = 0b0011010100 →
      fld w 11 10 = 0b00 →
      fld w 15 12 = condCode c →
      Encodes pc w ⟨sfW w, .CSEL (zr _ (fld w 4 0)) (zr _ (fld w 9 5)) (zr _ (fld w 20 16)) c⟩
  /-- `CSINC`: `sf 0 0 11010100 Rm cond 0 1 Rn Rd`. -/
  | csinc (c : CondCode) :
      fld w 30 21 = 0b0011010100 →
      fld w 11 10 = 0b01 →
      fld w 15 12 = condCode c →
      Encodes pc w ⟨sfW w, .CSINC (zr _ (fld w 4 0)) (zr _ (fld w 9 5)) (zr _ (fld w 20 16)) c⟩
  /-- `CSINV`: `sf 1 0 11010100 Rm cond 0 0 Rn Rd`. -/
  | csinv (c : CondCode) :
      fld w 30 21 = 0b1011010100 →
      fld w 11 10 = 0b00 →
      fld w 15 12 = condCode c →
      Encodes pc w ⟨sfW w, .CSINV (zr _ (fld w 4 0)) (zr _ (fld w 9 5)) (zr _ (fld w 20 16)) c⟩
  /-- `CSNEG`: `sf 1 0 11010100 Rm cond 0 1 Rn Rd`. -/
  | csneg (c : CondCode) :
      fld w 30 21 = 0b1011010100 →
      fld w 11 10 = 0b01 →
      fld w 15 12 = condCode c →
      Encodes pc w ⟨sfW w, .CSNEG (zr _ (fld w 4 0)) (zr _ (fld w 9 5)) (zr _ (fld w 20 16)) c⟩
  /-- `UDIV`: `sf 0 0 11010110 Rm 000010 Rn Rd`. -/
  | udiv :
      fld w 30 21 = 0b0011010110 →
      fld w 15 10 = 0b000010 →
      Encodes pc w ⟨sfW w, .UDIV (zr _ (fld w 4 0)) (zr _ (fld w 9 5)) (zr _ (fld w 20 16))⟩
  /-- `SDIV`: `sf 0 0 11010110 Rm 000011 Rn Rd`. -/
  | sdiv :
      fld w 30 21 = 0b0011010110 →
      fld w 15 10 = 0b000011 →
      Encodes pc w ⟨sfW w, .SDIV (zr _ (fld w 4 0)) (zr _ (fld w 9 5)) (zr _ (fld w 20 16))⟩
  /-- `LSLV`: `sf 0 0 11010110 Rm 001000 Rn Rd`. -/
  | lslv :
      fld w 30 21 = 0b0011010110 →
      fld w 15 10 = 0b001000 →
      Encodes pc w ⟨sfW w, .LSLV (zr _ (fld w 4 0)) (zr _ (fld w 9 5)) (zr _ (fld w 20 16))⟩
  /-- `LSRV`: `sf 0 0 11010110 Rm 001001 Rn Rd`. -/
  | lsrv :
      fld w 30 21 = 0b0011010110 →
      fld w 15 10 = 0b001001 →
      Encodes pc w ⟨sfW w, .LSRV (zr _ (fld w 4 0)) (zr _ (fld w 9 5)) (zr _ (fld w 20 16))⟩
  /-- `ASRV`: `sf 0 0 11010110 Rm 001010 Rn Rd`. -/
  | asrv :
      fld w 30 21 = 0b0011010110 →
      fld w 15 10 = 0b001010 →
      Encodes pc w ⟨sfW w, .ASRV (zr _ (fld w 4 0)) (zr _ (fld w 9 5)) (zr _ (fld w 20 16))⟩
  /-- `RORV`: `sf 0 0 11010110 Rm 001011 Rn Rd`. -/
  | rorv :
      fld w 30 21 = 0b0011010110 →
      fld w 15 10 = 0b001011 →
      Encodes pc w ⟨sfW w, .RORV (zr _ (fld w 4 0)) (zr _ (fld w 9 5)) (zr _ (fld w 20 16))⟩
  /-- `RBIT`: `sf 1 0 11010110 00000 000000 Rn Rd`. -/
  | rbit :
      fld w 30 16 = 0b101101011000000 →
      fld w 15 10 = 0b000000 →
      Encodes pc w ⟨sfW w, .RBIT (zr _ (fld w 4 0)) (zr _ (fld w 9 5))⟩
  /-- `REV16`: `sf 1 0 11010110 00000 000001 Rn Rd`. -/
  | rev16 :
      fld w 30 16 = 0b101101011000000 →
      fld w 15 10 = 0b000001 →
      Encodes pc w ⟨sfW w, .REV16 (zr _ (fld w 4 0)) (zr _ (fld w 9 5))⟩
  /-- `CLZ`: `sf 1 0 11010110 00000 000100 Rn Rd`. -/
  | clz :
      fld w 30 16 = 0b101101011000000 →
      fld w 15 10 = 0b000100 →
      Encodes pc w ⟨sfW w, .CLZ (zr _ (fld w 4 0)) (zr _ (fld w 9 5))⟩
  /-- `CLS`: `sf 1 0 11010110 00000 000101 Rn Rd`. -/
  | cls :
      fld w 30 16 = 0b101101011000000 →
      fld w 15 10 = 0b000101 →
      Encodes pc w ⟨sfW w, .CLS (zr _ (fld w 4 0)) (zr _ (fld w 9 5))⟩
  /-- `REV`, 32-bit: `0 1 0 11010110 00000 000010 Rn Rd`. -/
  | rev_w :
      fld w 31 10 = 0b0101101011000000000010 →
      Encodes pc w ⟨.W32, .REV (zr .W32 (fld w 4 0)) (zr .W32 (fld w 9 5))⟩
  /-- `REV32`: `1 1 0 11010110 00000 000010 Rn Rd`. -/
  | rev32 :
      fld w 31 10 = 0b1101101011000000000010 →
      Encodes pc w ⟨.W64, .REV32 (zr .W64 (fld w 4 0)) (zr .W64 (fld w 9 5))⟩
  /-- `REV`, 64-bit: `1 1 0 11010110 00000 000011 Rn Rd`. -/
  | rev_x :
      fld w 31 10 = 0b1101101011000000000011 →
      Encodes pc w ⟨.W64, .REV (zr .W64 (fld w 4 0)) (zr .W64 (fld w 9 5))⟩
  /-- `MADD`: `sf 00 11011 000 Rm 0 Ra Rn Rd`. -/
  | madd :
      fld w 30 21 = 0b0011011000 →
      fld w 15 15 = 0 →
      Encodes pc w ⟨sfW w, .MADD (zr _ (fld w 4 0)) (zr _ (fld w 9 5)) (zr _ (fld w 20 16))
        (zr _ (fld w 14 10))⟩
  /-- `MSUB`: `sf 00 11011 000 Rm 1 Ra Rn Rd`. -/
  | msub :
      fld w 30 21 = 0b0011011000 →
      fld w 15 15 = 1 →
      Encodes pc w ⟨sfW w, .MSUB (zr _ (fld w 4 0)) (zr _ (fld w 9 5)) (zr _ (fld w 20 16))
        (zr _ (fld w 14 10))⟩

end

end NativeRustcArm.Encoding

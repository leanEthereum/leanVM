module

public import Kraken.AArch64.Syntax
public import Bridge.Elf.Binary.Elf64

/-!
# Pure, total AArch64 32-bit machine-word decoder for Kraken

Decodes little-endian 32-bit AArch64 instruction words directly into Kraken's `Instr` AST
(`Kraken.AArch64.Syntax`) without `clang`, `objdump`, or `.s` text parsing:

- Covers every scalar integer instruction used across `sphincs_verify`, `sphincs_verify_bool`,
  `sphincs_verify_checked`, `memcpy`, `memset`, `keccak_f`, `Hasher::update`, and `Hasher::finalize`.
- Explicitly rejects all FP/NEON/SVE/system/unknown encodings (returning `Except.error`).
- Provides `armInstrMatches` and `matchArmProgram` to check a decoded byte slice against a proved
  Kraken `Program` at its linked virtual address, resolving PC-relative branch targets and
  `ADRP` / `:lo12:` page+offset pairs against the ELF label table.
-/

namespace NativeRustc.Binary.Arm

open NativeRustc.Binary.Elf64

@[expose] public section

/-- Extract bits `[hi:lo]` (inclusive) of a 32-bit instruction word as a `Nat`. -/
def bits (w : UInt32) (hi lo : Nat) : Nat :=
  let width := hi - lo + 1
  ((w.toNat >>> lo) &&& ((1 <<< width) - 1))

/-- Test bit `idx` of a 32-bit instruction word. -/
def bit (w : UInt32) (idx : Nat) : Bool :=
  ((w.toNat >>> idx) &&& 1) == 1

/-- Sign-extend a `width`-bit unsigned value `v` to `Int64`. -/
def signExtend (v width : Nat) : Int64 :=
  let half := 1 <<< (width - 1)
  let mask := (1 <<< width) - 1
  let masked := v &&& mask
  if masked >= half then
    Int64.ofInt ((masked : Int) - ((1 <<< width : Nat) : Int))
  else
    Int64.ofNat masked

/-- Decode a 5-bit register number (`0..30`) to `XReg`. -/
def decodeXReg (n : Nat) : Option XReg :=
  match n with
  | 0 => some .X0 | 1 => some .X1 | 2 => some .X2 | 3 => some .X3
  | 4 => some .X4 | 5 => some .X5 | 6 => some .X6 | 7 => some .X7
  | 8 => some .X8 | 9 => some .X9 | 10 => some .X10 | 11 => some .X11
  | 12 => some .X12 | 13 => some .X13 | 14 => some .X14 | 15 => some .X15
  | 16 => some .X16 | 17 => some .X17 | 18 => some .X18 | 19 => some .X19
  | 20 => some .X20 | 21 => some .X21 | 22 => some .X22 | 23 => some .X23
  | 24 => some .X24 | 25 => some .X25 | 26 => some .X26 | 27 => some .X27
  | 28 => some .X28 | 29 => some .X29 | 30 => some .X30
  | _ => none

/-- Decode a 5-bit register field where `31` means `SP`/`WSP`. -/
def decodeRegOrSp (w : RegWidth) (n : Nat) : RegOrSp w :=
  match decodeXReg n with
  | some r => .low (.reg r) w
  | none => .low .SP w

/-- Decode a 5-bit register field where `31` means `XZR`/`WZR`. -/
def decodeRegOrZr (w : RegWidth) (n : Nat) : RegOrZr w :=
  match decodeXReg n with
  | some r => .low (.reg r) w
  | none => .low .XZR w

/-- Decode a 4-bit AArch64 condition code. -/
def decodeCond (n : Nat) : Option CondCode :=
  match n with
  | 0x0 => some .EQ | 0x1 => some .NE | 0x2 => some .CS | 0x3 => some .CC
  | 0x4 => some .MI | 0x5 => some .PL | 0x6 => some .VS | 0x7 => some .VC
  | 0x8 => some .HI | 0x9 => some .LS | 0xA => some .GE | 0xB => some .LT
  | 0xC => some .GT | 0xD => some .LE | 0xE => some .AL | 0xF => some .NV
  | _ => none

/-- Decode a 2-bit shift type (`00=LSL, 01=LSR, 10=ASR, 11=ROR`). -/
def decodeShift (n : Nat) : Option ShiftType :=
  match n with
  | 0 => some .LSL | 1 => some .LSR | 2 => some .ASR | 3 => some .ROR
  | _ => none

/-- Decode a 3-bit arithmetic extend option. -/
def decodeExtendType (n : Nat) : Option ExtendType :=
  match n with
  | 0 => some .UXTB | 1 => some .UXTH | 2 => some .UXTW | 3 => some .UXTX
  | 4 => some .SXTB | 5 => some .SXTH | 6 => some .SXTW | 7 => some .SXTX
  | _ => none

/-- Decode a 3-bit arithmetic extend shift amount (`0..4`). -/
def decodeExtendAmount (n : Nat) : Option ExtendAmount :=
  match n with
  | 0 => some .E0 | 1 => some .E1 | 2 => some .E2 | 3 => some .E3 | 4 => some .E4
  | _ => none

/-- Decode a 3-bit memory index extend option (`010=UXTW, 011=UXTX/LSL, 110=SXTW, 111=SXTX`). -/
def decodeMemExtendType (n : Nat) : Option MemExtendType :=
  match n with
  | 2 => some .UXTW | 3 => some .UXTX | 6 => some .SXTW | 7 => some .SXTX
  | _ => none

/-- Decode a 2-bit `MOVZ`/`MOVK`/`MOVN` shift amount (`hw`). -/
def decodeMovShift (w : RegWidth) (hw : Nat) : Option (MovShift w) :=
  match w, hw with
  | .W32, 0 => some .LSL0
  | .W32, 1 => some .LSL16
  | .W64, 0 => some .LSL0
  | .W64, 1 => some .LSL16
  | .W64, 2 => some .LSL32
  | .W64, 3 => some .LSL48
  | _, _ => none

/-- Highest set bit index of a positive natural number bounded by `7` bits (`len` in `DecodeBitMasks`). -/
def highestSetBit7 (x : Nat) : Option Nat :=
  if (x &&& 64) != 0 then some 6
  else if (x &&& 32) != 0 then some 5
  else if (x &&& 16) != 0 then some 4
  else if (x &&& 8) != 0 then some 3
  else if (x &&& 4) != 0 then some 2
  else if (x &&& 2) != 0 then some 1
  else if (x &&& 1) != 0 then some 0
  else none

/-- Replicate an `esize`-bit pattern `elem` to fill `totalBits` bits. -/
def replicateElem (elem esize totalBits : Nat) : Nat :=
  let rec go (shift acc : Nat) : Nat → Nat
    | 0 => acc
    | fuel + 1 =>
      if shift ≥ totalBits then acc
      else go (shift + esize) (acc ||| (elem <<< shift)) fuel
  go 0 0 64

/-- ARMv8-A `DecodeBitMasks(immN, imms, immr)` for logical immediate instructions. -/
def decodeLogicalImm (w : RegWidth) (immN : Bool) (immr imms : Nat) : Option Int64 := do
  if w == .W32 && immN then none
  let nBit := if immN then 1 else 0
  let comb := (nBit <<< 6) ||| (0x3F - (imms &&& 0x3F))
  let len ← highestSetBit7 comb
  if len < 1 then none
  let esize := 1 <<< len
  let levels := esize - 1
  let s := imms &&& levels
  if s == levels then none
  let r := immr &&& levels
  let welem := (1 <<< (s + 1)) - 1
  let elemMask := (1 <<< esize) - 1
  -- Rotate `welem` right by `r` within `esize` bits
  let rot :=
    if r == 0 then welem
    else ((welem >>> r) ||| ((welem <<< (esize - r)) &&& elemMask))
  let totalBits := w.bits
  let full := replicateElem rot esize totalBits
  let masked := full &&& ((1 <<< totalBits) - 1)
  some (Int64.ofNat masked)

/-- Decode a single 32-bit AArch64 scalar instruction word at virtual address `pc`.
Rejects all FP, NEON/ASIMD, SVE, system, and unknown encodings. -/
def decodeArmWord (pc : Nat) (word : UInt32) : Except String Instr := do
  let err {α : Type} (msg : String) : Except String α :=
    throw s!"AArch64 decode error at {hexNat pc} (word {hexNat word.toNat}): {msg}"
  -- NOP (0xD503201F)
  if word == 0xD503201F then
    return ⟨.W64, .NOP⟩

  let op0 := bits word 28 25

  -- 1. Data Processing -- Immediate: op0 = 100x (8 or 9)
  if op0 == 0b1000 || op0 == 0b1001 then
    let op_hi := bits word 25 23
    -- PC-rel addressing (ADR / ADRP): op_hi = 00x (0 or 1)
    if op_hi == 0 || op_hi == 1 then
      let isAdrp := bit word 31
      let rd := decodeRegOrZr .W64 (bits word 4 0)
      let immlo := bits word 30 29
      let immhi := bits word 23 5
      let imm21 := (immhi <<< 2) ||| immlo
      let signedOff := signExtend imm21 21
      if isAdrp then
        let pcPage : Int64 := Int64.ofNat ((pc >>> 12) <<< 12)
        let pageOff : Int64 := Int64.ofBitVec (signedOff.toBitVec <<< 12)
        return ⟨.W64, .ADRP rd (.int64 (pcPage + pageOff))⟩
      else
        let target : Int64 := Int64.ofNat pc + signedOff
        return ⟨.W64, .ADR rd (.int64 target)⟩

    let sf := bit word 31
    let w : RegWidth := if sf then .W64 else .W32

    -- Add/subtract immediate: op_hi = 010 (bits[28:23] = 100010; bit 23 = 1 is ADDG/SUBG/unallocated)
    if op_hi == 0b010 then
      let isSub := bit word 30
      let setFlags := bit word 29
      let shBit := bit word 22
      let imm12 := bits word 21 10
      let rn := bits word 9 5
      let rd := bits word 4 0
      let shift : ImmShift := if shBit then .S12 else .S0
      let immExpr : ExtOrImmReg := .imm { imm := .int64 (Int64.ofNat imm12), shift }
      let src1 := decodeRegOrSp w rn
      match isSub, setFlags with
      | false, false => return ⟨w, .ADD_e (decodeRegOrSp w rd) src1 immExpr⟩
      | false, true  => return ⟨w, .ADDS_e (decodeRegOrZr w rd) src1 immExpr⟩
      | true,  false => return ⟨w, .SUB_e (decodeRegOrSp w rd) src1 immExpr⟩
      | true,  true  => return ⟨w, .SUBS_e (decodeRegOrZr w rd) src1 immExpr⟩

    -- Logical immediate: op_hi = 100 (bits[28:23] = 100100)
    if op_hi == 0b100 then
      let opc := bits word 30 29
      let immN := bit word 22
      let immr := bits word 21 16
      let imms := bits word 15 10
      let rn := decodeRegOrZr w (bits word 9 5)
      let rd := bits word 4 0
      let some immVal := decodeLogicalImm w immN immr imms
        | err "invalid logical immediate encoding"
      match opc with
      | 0 => return ⟨w, .AND_i (decodeRegOrSp w rd) rn (.int64 immVal)⟩
      | 1 => return ⟨w, .ORR_i (decodeRegOrSp w rd) rn (.int64 immVal)⟩
      | 2 => return ⟨w, .EOR_i (decodeRegOrSp w rd) rn (.int64 immVal)⟩
      | 3 => return ⟨w, .ANDS_i (decodeRegOrZr w rd) rn (.int64 immVal)⟩
      | _ => err "unreachable logical imm opc"

    -- Move wide immediate: op_hi = 101 (bits[28:23] = 100101)
    if op_hi == 0b101 then
      let opc := bits word 30 29
      let hw := bits word 22 21
      let imm16 := bits word 20 5
      let rd := decodeRegOrZr w (bits word 4 0)
      let some msh := decodeMovShift w hw
        | err s!"invalid move-wide shift hw={hw}"
      match opc with
      | 0 => return ⟨w, .MOVN rd (.int64 (Int64.ofNat imm16)) msh⟩
      | 2 => return ⟨w, .MOVZ rd (.int64 (Int64.ofNat imm16)) msh⟩
      | 3 => return ⟨w, .MOVK rd (.int64 (Int64.ofNat imm16)) msh⟩
      | _ => err s!"invalid move-wide opc={opc}"

    -- Bitfield (SBFM / BFM / UBFM): op_hi = 110 (bits[28:23] = 100110)
    if op_hi == 0b110 then
      let opc := bits word 30 29
      let immN := bit word 22
      if immN != sf then err "bitfield N != sf"
      let immr := bits word 21 16
      let imms := bits word 15 10
      if !sf && (immr >= 32 || imms >= 32) then err "32-bit bitfield immr/imms >= 32"
      let rn := decodeRegOrZr w (bits word 9 5)
      let rd := decodeRegOrZr w (bits word 4 0)
      match opc with
      | 0 => return ⟨w, .SBFM rd rn immr imms⟩
      | 1 => return ⟨w, .BFM rd rn immr imms⟩
      | 2 => return ⟨w, .UBFM rd rn immr imms⟩
      | _ => err s!"invalid bitfield opc={opc}"

    -- Extract (EXTR): op_hi = 111 (bits[28:23] = 100111)
    if op_hi == 0b111 then
      if bits word 30 29 != 0 || bit word 22 != sf || bit word 21 then
        err "invalid EXTR bits"
      let rm := decodeRegOrZr w (bits word 20 16)
      let imms := bits word 15 10
      if !sf && imms >= 32 then err "32-bit EXTR imms >= 32"
      let rn := decodeRegOrZr w (bits word 9 5)
      let rd := decodeRegOrZr w (bits word 4 0)
      return ⟨w, .EXTR rd rn rm imms⟩

    err "unrecognized Data Processing Immediate"

  -- 2. Branches: op0 = 101x (10 or 11)
  if op0 == 0b1010 || op0 == 0b1011 then
    -- Unconditional branch immediate (B / BL): bits[30:26] = 00101
    if bits word 30 26 == 0b00101 then
      let isLink := bit word 31
      let imm26 := bits word 25 0
      let offBytes := Int64.ofBitVec ((signExtend imm26 26).toBitVec <<< 2)
      let target := Int64.ofNat pc + offBytes
      if isLink then return ⟨.W64, .BL (.int64 target)⟩
      else return ⟨.W64, .B (.int64 target)⟩

    -- Conditional branch immediate (B.cond): bits[31:24] = 01010100, bit4 = 0
    if bits word 31 24 == 0b01010100 && !bit word 4 then
      let imm19 := bits word 23 5
      let some cc := decodeCond (bits word 3 0) | err "invalid B.cond condition"
      let offBytes := Int64.ofBitVec ((signExtend imm19 19).toBitVec <<< 2)
      let target := Int64.ofNat pc + offBytes
      return ⟨.W64, .B_cond cc (.int64 target)⟩

    -- Compare and branch (CBZ / CBNZ): bits[30:25] = 011010
    if bits word 30 25 == 0b011010 then
      let w : RegWidth := if bit word 31 then .W64 else .W32
      let isNz := bit word 24
      let imm19 := bits word 23 5
      let rt := decodeRegOrZr w (bits word 4 0)
      let offBytes := Int64.ofBitVec ((signExtend imm19 19).toBitVec <<< 2)
      let target := Int64.ofNat pc + offBytes
      if isNz then return ⟨w, .CBNZ rt (.int64 target)⟩
      else return ⟨w, .CBZ rt (.int64 target)⟩

    -- Test and branch (TBZ / TBNZ): bits[30:25] = 011011
    if bits word 30 25 == 0b011011 then
      let b5 := if bit word 31 then 1 else 0
      let w : RegWidth := if bit word 31 then .W64 else .W32
      let isNz := bit word 24
      let b40 := bits word 23 19
      let bitPos := (b5 <<< 5) ||| b40
      let imm14 := bits word 18 5
      let rt := decodeRegOrZr w (bits word 4 0)
      let offBytes := Int64.ofBitVec ((signExtend imm14 14).toBitVec <<< 2)
      let target := Int64.ofNat pc + offBytes
      if isNz then return ⟨w, .TBNZ rt bitPos (.int64 target)⟩
      else return ⟨w, .TBZ rt bitPos (.int64 target)⟩

    -- Unconditional branch register (BR / BLR / RET): bits[31:25] = 1101011
    if bits word 31 25 == 0b1101011 then
      let opc := bits word 24 21
      let op2 := bits word 20 16
      let op3 := bits word 15 10
      let rn := decodeRegOrZr .W64 (bits word 9 5)
      let op4 := bits word 4 0
      if op2 == 0b11111 && op3 == 0 && op4 == 0 then
        match opc with
        | 0 => return ⟨.W64, .BR rn⟩
        | 1 => return ⟨.W64, .BLR rn⟩
        | 2 => return ⟨.W64, .RET rn⟩
        | _ => err s!"unsupported branch register opc={opc}"
      else
        err "unsupported branch register / PAC encoding"

    err "unsupported branch / exception / system instruction"

  -- 3. Loads and Stores: bits[27]=1, bit[25]=0 (op0 = x1x0: 4, 6, 12, 14)
  if (op0 &&& 0b0101) == 0b0100 then
    -- Reject all SIMD/FP loads & stores (`bit 26 == 1` is V=1 for FP/SIMD!)
    if bit word 26 then
      err "FP/SIMD load/store rejected"

    let op1 := bits word 31 28
    let op2 := bits word 25 23

    -- Load/Store Pair (STP / LDP): bits[29:25] = 10100 (and V=0 checked above)
    if bits word 29 25 == 0b10100 then
      let opc := bits word 31 30
      let mode := bits word 24 23
      let isLoad := bit word 22
      let imm7 := bits word 21 15
      let rt2 := bits word 14 10
      let rnIdx := bits word 9 5
      let rn := decodeRegOrSp .W64 rnIdx
      let rt1 := bits word 4 0
      let idxOpt : Option Index ← match mode with
        | 0b01 => pure (some .Post)
        | 0b10 => pure none
        | 0b11 => pure (some .Pre)
        | _ => err s!"unsupported load/store pair mode={mode}"
      if isLoad && rt1 == rt2 then
        err "unpredictable LDP with Rt == Rt2"
      if idxOpt.isSome && rnIdx != 31 && (rt1 == rnIdx || rt2 == rnIdx) then
        err "unpredictable LDP/STP writeback with transfer register == base"
      match opc with
      | 0b00 =>
        let scale := 4
        let byteOff := Int64.ofInt ((signExtend imm7 7).toInt * scale)
        let addr : AddrExpr := { base := rn, off := .imm { imm := .int64 byteOff, index := idxOpt } }
        if isLoad then return ⟨.W32, .LDP (decodeRegOrZr .W32 rt1) (decodeRegOrZr .W32 rt2) addr⟩
        else return ⟨.W32, .STP (decodeRegOrZr .W32 rt1) (decodeRegOrZr .W32 rt2) addr⟩
      | 0b10 =>
        let scale := 8
        let byteOff := Int64.ofInt ((signExtend imm7 7).toInt * scale)
        let addr : AddrExpr := { base := rn, off := .imm { imm := .int64 byteOff, index := idxOpt } }
        if isLoad then return ⟨.W64, .LDP (decodeRegOrZr .W64 rt1) (decodeRegOrZr .W64 rt2) addr⟩
        else return ⟨.W64, .STP (decodeRegOrZr .W64 rt1) (decodeRegOrZr .W64 rt2) addr⟩
      | _ => err s!"unsupported load/store pair opc={opc}"

    -- Load/Store Single Register (unsigned imm, unscaled, pre/post-index, reg offset):
    -- bits[29:27] = 111, bit26 = 0
    if bits word 29 27 == 0b111 then
      let size := bits word 31 30
      let opc := bits word 23 22
      let rnIdx := bits word 9 5
      let rn := decodeRegOrSp .W64 rnIdx
      let rt := bits word 4 0
      -- Unsigned scaled offset: bits[25:24] = 01
      if bits word 25 24 == 0b01 then
        let imm12 := bits word 21 10
        let scale := 1 <<< size
        let addr : AddrExpr := { base := rn, off := .imm { imm := .int64 (Int64.ofNat (imm12 * scale)), index := none } }
        match size, opc with
        | 0b00, 0b00 => return ⟨.W32, .STRB (decodeRegOrZr .W32 rt) addr⟩
        | 0b00, 0b01 => return ⟨.W32, .LDRB (decodeRegOrZr .W32 rt) addr⟩
        | 0b01, 0b00 => return ⟨.W32, .STRH (decodeRegOrZr .W32 rt) addr⟩
        | 0b01, 0b01 => return ⟨.W32, .LDRH (decodeRegOrZr .W32 rt) addr⟩
        | 0b10, 0b00 => return ⟨.W32, .STR (decodeRegOrZr .W32 rt) addr⟩
        | 0b10, 0b01 => return ⟨.W32, .LDR (decodeRegOrZr .W32 rt) (.addr addr)⟩
        | 0b11, 0b00 => return ⟨.W64, .STR (decodeRegOrZr .W64 rt) addr⟩
        | 0b11, 0b01 => return ⟨.W64, .LDR (decodeRegOrZr .W64 rt) (.addr addr)⟩
        | _, _ => err s!"unsupported unsigned-offset load/store size={size} opc={opc}"
      -- Unscaled / Pre-index / Post-index / Register-offset: bits[25:24] = 00
      if bits word 25 24 == 0b00 then
        if !bit word 21 then
          let imm9 := signExtend (bits word 20 12) 9
          let mode := bits word 11 10
          match mode with
          | 0b00 => -- Unscaled (STUR / LDUR / STURB / LDURB / STURH / LDURH)
            let uaddr : UnscaledAddrExpr := { base := rn, imm := .int64 imm9 }
            match size, opc with
            | 0b00, 0b00 => return ⟨.W32, .STURB (decodeRegOrZr .W32 rt) uaddr⟩
            | 0b00, 0b01 => return ⟨.W32, .LDURB (decodeRegOrZr .W32 rt) uaddr⟩
            | 0b01, 0b00 => return ⟨.W32, .STURH (decodeRegOrZr .W32 rt) uaddr⟩
            | 0b01, 0b01 => return ⟨.W32, .LDURH (decodeRegOrZr .W32 rt) uaddr⟩
            | 0b10, 0b00 => return ⟨.W32, .STUR (decodeRegOrZr .W32 rt) uaddr⟩
            | 0b10, 0b01 => return ⟨.W32, .LDUR (decodeRegOrZr .W32 rt) uaddr⟩
            | 0b11, 0b00 => return ⟨.W64, .STUR (decodeRegOrZr .W64 rt) uaddr⟩
            | 0b11, 0b01 => return ⟨.W64, .LDUR (decodeRegOrZr .W64 rt) uaddr⟩
            | _, _ => err s!"unsupported unscaled load/store size={size} opc={opc}"
          | 0b01 | 0b11 => -- Post-index / Pre-index
            if rnIdx != 31 && rt == rnIdx then
              err "unpredictable indexed load/store with Rt == Rn"
            let idx : Index := if mode == 0b01 then .Post else .Pre
            let addr : AddrExpr := { base := rn, off := .imm { imm := .int64 imm9, index := some idx } }
            match size, opc with
            | 0b00, 0b00 => return ⟨.W32, .STRB (decodeRegOrZr .W32 rt) addr⟩
            | 0b00, 0b01 => return ⟨.W32, .LDRB (decodeRegOrZr .W32 rt) addr⟩
            | 0b01, 0b00 => return ⟨.W32, .STRH (decodeRegOrZr .W32 rt) addr⟩
            | 0b01, 0b01 => return ⟨.W32, .LDRH (decodeRegOrZr .W32 rt) addr⟩
            | 0b10, 0b00 => return ⟨.W32, .STR (decodeRegOrZr .W32 rt) addr⟩
            | 0b10, 0b01 => return ⟨.W32, .LDR (decodeRegOrZr .W32 rt) (.addr addr)⟩
            | 0b11, 0b00 => return ⟨.W64, .STR (decodeRegOrZr .W64 rt) addr⟩
            | 0b11, 0b01 => return ⟨.W64, .LDR (decodeRegOrZr .W64 rt) (.addr addr)⟩
            | _, _ => err s!"unsupported indexed load/store size={size} opc={opc}"
          | _ => err s!"unsupported load/store mode={mode}"
        else if bits word 11 10 == 0b10 then
          -- Register offset: [Xn, Xm/Wm, ext #shift]
          let rmIdx := bits word 20 16
          let opt := bits word 15 13
          let sFlag := bit word 12
          let some extTy := decodeMemExtendType opt
            | err s!"invalid register-offset option={opt}"
          let idxW : RegWidth := match extTy with
            | .UXTW | .SXTW => .W32
            | .UXTX | .SXTX => .W64
          let amt : MemExtendAmount ←
            if !sFlag then pure .E0
            else match size with
              | 0 => pure .E0
              | 1 => pure .E1
              | 2 => pure .E2
              | 3 => pure .E3
              | _ => err "invalid register-offset shift size"
          let addr : AddrExpr := {
            base := rn,
            off := .reg { reg := ⟨idxW, decodeRegOrZr idxW rmIdx⟩, ext := { type := extTy, amount := amt } }
          }
          match size, opc with
          | 0b00, 0b00 => return ⟨.W32, .STRB (decodeRegOrZr .W32 rt) addr⟩
          | 0b00, 0b01 => return ⟨.W32, .LDRB (decodeRegOrZr .W32 rt) addr⟩
          | 0b01, 0b00 => return ⟨.W32, .STRH (decodeRegOrZr .W32 rt) addr⟩
          | 0b01, 0b01 => return ⟨.W32, .LDRH (decodeRegOrZr .W32 rt) addr⟩
          | 0b10, 0b00 => return ⟨.W32, .STR (decodeRegOrZr .W32 rt) addr⟩
          | 0b10, 0b01 => return ⟨.W32, .LDR (decodeRegOrZr .W32 rt) (.addr addr)⟩
          | 0b11, 0b00 => return ⟨.W64, .STR (decodeRegOrZr .W64 rt) addr⟩
          | 0b11, 0b01 => return ⟨.W64, .LDR (decodeRegOrZr .W64 rt) (.addr addr)⟩
          | _, _ => err s!"unsupported reg-offset load/store size={size} opc={opc}"

    let _ := (op1, op2)
    err "unsupported load/store instruction"

  -- 4. Data Processing -- Register: bits[27:25] = 101 (op0 = x101: 5 or 13)
  if (op0 &&& 0b0111) == 0b0101 then
    let sf := bit word 31
    let w : RegWidth := if sf then .W64 else .W32

    -- Logical shifted register: bit28=0, bit24=0
    if !bit word 28 && !bit word 24 then
      let opc := bits word 30 29
      let some sh := decodeShift (bits word 23 22) | err "invalid logical shift"
      let neg := bit word 21
      let rm := decodeRegOrZr w (bits word 20 16)
      let imm6 := bits word 15 10
      if !sf && imm6 >= 32 then err "32-bit logical shift >= 32"
      let rn := decodeRegOrZr w (bits word 9 5)
      let rd := decodeRegOrZr w (bits word 4 0)
      let sr : ShiftRegExpr w := { reg := rm, amount := Int64.ofNat imm6, shift := sh }
      match opc, neg with
      | 0, false => return ⟨w, .AND_s rd rn sr⟩
      | 0, true  => return ⟨w, .BIC_s rd rn sr⟩
      | 1, false => return ⟨w, .ORR_s rd rn sr⟩
      | 1, true  => return ⟨w, .ORN_s rd rn sr⟩
      | 2, false => return ⟨w, .EOR_s rd rn sr⟩
      | 2, true  => return ⟨w, .EON_s rd rn sr⟩
      | 3, false => return ⟨w, .ANDS_s rd rn sr⟩
      | 3, true  => return ⟨w, .BICS_s rd rn sr⟩
      | _, _ => err "unreachable logical reg"

    -- Add/subtract shifted register: bit28=0, bit24=1, bit21=0
    if !bit word 28 && bit word 24 && !bit word 21 then
      let isSub := bit word 30
      let setFlags := bit word 29
      let shBits := bits word 23 22
      if shBits == 3 then err "ROR invalid in add/sub shifted register"
      let some sh := decodeShift shBits | err "invalid arith shift"
      let rm := decodeRegOrZr w (bits word 20 16)
      let imm6 := bits word 15 10
      if !sf && imm6 >= 32 then err "32-bit arith shift >= 32"
      let rn := decodeRegOrZr w (bits word 9 5)
      let rd := decodeRegOrZr w (bits word 4 0)
      let sr : ShiftRegExpr w := { reg := rm, amount := Int64.ofNat imm6, shift := sh }
      match isSub, setFlags with
      | false, false => return ⟨w, .ADD_s rd rn sr⟩
      | false, true  => return ⟨w, .ADDS_s rd rn sr⟩
      | true,  false => return ⟨w, .SUB_s rd rn sr⟩
      | true,  true  => return ⟨w, .SUBS_s rd rn sr⟩

    -- Add/subtract extended register: bit28=0, bit24=1, bit21=1
    if !bit word 28 && bit word 24 && bit word 21 then
      if bits word 23 22 != 0 then err "invalid add/sub extended opt2"
      let isSub := bit word 30
      let setFlags := bit word 29
      let rmIdx := bits word 20 16
      let some extTy := decodeExtendType (bits word 15 13) | err "invalid extend type"
      let some extAmt := decodeExtendAmount (bits word 12 10) | err "invalid extend amount"
      let rn := decodeRegOrSp w (bits word 9 5)
      let rd := bits word 4 0
      let rmW : RegWidth := match extTy with
        | .UXTX | .SXTX => w
        | _ => .W32
      let extOp : ExtOrImmReg := .ext { reg := ⟨rmW, decodeRegOrZr rmW rmIdx⟩, ext := { type := extTy, amount := extAmt } }
      match isSub, setFlags with
      | false, false => return ⟨w, .ADD_e (decodeRegOrSp w rd) rn extOp⟩
      | false, true  => return ⟨w, .ADDS_e (decodeRegOrZr w rd) rn extOp⟩
      | true,  false => return ⟨w, .SUB_e (decodeRegOrSp w rd) rn extOp⟩
      | true,  true  => return ⟨w, .SUBS_e (decodeRegOrZr w rd) rn extOp⟩

    -- Conditional compare (CCMP / CCMN): bit28=1, bits[24:21]=0010, bit29=1
    if bit word 28 && bits word 24 21 == 0b0010 && bit word 29 && !bit word 10 && !bit word 4 then
      let isCcmp := bit word 30
      let isImm := bit word 11
      let some cc := decodeCond (bits word 15 12) | err "invalid ccmp cond"
      let rn := decodeRegOrZr w (bits word 9 5)
      let nzcv := bits word 3 0
      if isImm then
        let imm5 := bits word 20 16
        if isCcmp then return ⟨w, .CCMP_imm rn imm5 nzcv cc⟩
        else return ⟨w, .CCMN_imm rn imm5 nzcv cc⟩
      else
        let rm := decodeRegOrZr w (bits word 20 16)
        if isCcmp then return ⟨w, .CCMP_reg rn rm nzcv cc⟩
        else return ⟨w, .CCMN_reg rn rm nzcv cc⟩

    -- Conditional select (CSEL / CSINC / CSINV / CSNEG): bit28=1, bits[24:21]=0100, bit29=0
    if bit word 28 && bits word 24 21 == 0b0100 && !bit word 29 then
      let isInv := bit word 30
      let op2 := bits word 11 10
      let some cc := decodeCond (bits word 15 12) | err "invalid csel cond"
      let rm := decodeRegOrZr w (bits word 20 16)
      let rn := decodeRegOrZr w (bits word 9 5)
      let rd := decodeRegOrZr w (bits word 4 0)
      match isInv, op2 with
      | false, 0 => return ⟨w, .CSEL rd rn rm cc⟩
      | false, 1 => return ⟨w, .CSINC rd rn rm cc⟩
      | true,  0 => return ⟨w, .CSINV rd rn rm cc⟩
      | true,  1 => return ⟨w, .CSNEG rd rn rm cc⟩
      | _, _ => err s!"unsupported conditional select op2={op2}"

    -- Data processing 2-source (LSLV / LSRV / ASRV / RORV / UDIV / SDIV): bit28=1, bit30=0, bit29=0, bits[24:21]=0110
    if bit word 28 && !bit word 30 && !bit word 29 && bits word 24 21 == 0b0110 then
      let opcode := bits word 15 10
      let rm := decodeRegOrZr w (bits word 20 16)
      let rn := decodeRegOrZr w (bits word 9 5)
      let rd := decodeRegOrZr w (bits word 4 0)
      match opcode with
      | 0b000010 => return ⟨w, .UDIV rd rn rm⟩
      | 0b000011 => return ⟨w, .SDIV rd rn rm⟩
      | 0b001000 => return ⟨w, .LSLV rd rn rm⟩
      | 0b001001 => return ⟨w, .LSRV rd rn rm⟩
      | 0b001010 => return ⟨w, .ASRV rd rn rm⟩
      | 0b001011 => return ⟨w, .RORV rd rn rm⟩
      | _ => err s!"unsupported DP-2src opcode={opcode}"

    -- Data processing 1-source (RBIT / REV16 / REV32 / REV / CLZ / CLS): bit28=1, bit30=1, bit29=0, bits[24:21]=0110
    if bit word 28 && bit word 30 && !bit word 29 && bits word 24 21 == 0b0110 && bits word 20 16 == 0 then
      let opcode := bits word 15 10
      let rn := decodeRegOrZr w (bits word 9 5)
      let rd := decodeRegOrZr w (bits word 4 0)
      match opcode, sf with
      | 0b000000, _     => return ⟨w, .RBIT rd rn⟩
      | 0b000001, _     => return ⟨w, .REV16 rd rn⟩
      | 0b000010, false => return ⟨.W32, .REV (decodeRegOrZr .W32 (bits word 4 0)) (decodeRegOrZr .W32 (bits word 9 5))⟩
      | 0b000010, true  => return ⟨.W64, .REV32 (decodeRegOrZr .W64 (bits word 4 0)) (decodeRegOrZr .W64 (bits word 9 5))⟩
      | 0b000011, true  => return ⟨.W64, .REV (decodeRegOrZr .W64 (bits word 4 0)) (decodeRegOrZr .W64 (bits word 9 5))⟩
      | 0b000100, _     => return ⟨w, .CLZ rd rn⟩
      | 0b000101, _     => return ⟨w, .CLS rd rn⟩
      | _, _ => err s!"unsupported DP-1src opcode={opcode}"

    -- Data processing 3-source (MADD / MSUB): bit28=1, bits[24:21]=1000, bits[30:29]=00
    if bit word 28 && bits word 30 29 == 0 && bits word 24 21 == 0b1000 then
      let isSub := bit word 15
      let rm := decodeRegOrZr w (bits word 20 16)
      let ra := decodeRegOrZr w (bits word 14 10)
      let rn := decodeRegOrZr w (bits word 9 5)
      let rd := decodeRegOrZr w (bits word 4 0)
      if isSub then return ⟨w, .MSUB rd rn rm ra⟩
      else return ⟨w, .MADD rd rn rm ra⟩

    -- UMADDL (including UMULL when Ra=31): sf=1, bits[30:29]=00, bits[24:21]=1101, bit15=0.
    if sf && bit word 28 && bits word 30 29 == 0 && bits word 24 21 == 0b1101 && !bit word 15 then
      let rm := decodeRegOrZr .W32 (bits word 20 16)
      let ra := decodeRegOrZr .W64 (bits word 14 10)
      let rn := decodeRegOrZr .W32 (bits word 9 5)
      let rd := decodeRegOrZr .W64 (bits word 4 0)
      return ⟨.W64, .UMADDL rd rn rm ra⟩

    -- UMULH: sf=1, bits[30:29]=00, bits[24:21]=1110, bit15=0, Ra=31.
    if sf && bit word 28 && bits word 30 29 == 0 && bits word 24 21 == 0b1110 &&
        bits word 15 10 == 0b011111 then
      let rm := decodeRegOrZr .W64 (bits word 20 16)
      let rn := decodeRegOrZr .W64 (bits word 9 5)
      let rd := decodeRegOrZr .W64 (bits word 4 0)
      return ⟨.W64, .UMULH rd rn rm⟩

    err "unsupported Data Processing Register instruction"

  -- All other encodings (including FP/SIMD `op0 = x111` and SVE `op0 = 0010`) are rejected!
  err s!"unsupported or non-scalar AArch64 encoding (op0={op0})"

/-- Evaluate a Kraken AArch64 `ConstExpr` to a concrete 64-bit value using `lookup` and `pc`. -/
def evalArmConst (pc : Nat) (lookup : Label → Option Nat) : ConstExpr → Option Int64
  | .label l => (lookup l).map Int64.ofNat
  | .int64 i => some i
  | .after_current_instruction => some (Int64.ofNat (pc + 4))
  | .add a b => do pure ((← evalArmConst pc lookup a) + (← evalArmConst pc lookup b))
  | .sub a b => do pure ((← evalArmConst pc lookup a) - (← evalArmConst pc lookup b))
  | .pg_hi21 e => do
    let v ← evalArmConst pc lookup e
    pure (Int64.ofBitVec (v.toBitVec &&& ~~~0xFFF#64))
  | .lo12 e => do
    let v ← evalArmConst pc lookup e
    pure (Int64.ofNat (v.toBitVec.toNat % 4096))

/-- True iff every `.label l` inside `e` satisfies `allowExt l` (used strictly for dead panic stubs
and panic-location strings that proofs show are unreachable). -/
def armConstIsExternal (allowExt : Label → Bool) : ConstExpr → Bool
  | .label l => allowExt l
  | .int64 _ | .after_current_instruction => true
  | .add a b | .sub a b => armConstIsExternal allowExt a && armConstIsExternal allowExt b
  | .pg_hi21 e | .lo12 e => armConstIsExternal allowExt e

/-- Check that a decoded AArch64 `Instr` (with resolved numeric targets/immediates) matches
an expected Kraken `Instr` from a proved `Program` at virtual address `pc`. -/
def armInstrMatches (expected decoded : Instr) (pc : Nat) (lookup : Label → Option Nat)
    (allowExt : Label → Bool := fun _ => false) : Bool :=
  let checkExpr (e : ConstExpr) (v : Int64) : Bool :=
    match evalArmConst pc lookup e with
    | some v1 => v1 == v
    | none => armConstIsExternal allowExt e
  if expected == decoded then true
  else
    match expected, decoded with
    | ⟨.W64, .ADRP d1 e1⟩, ⟨.W64, .ADRP d2 (.int64 page2)⟩ =>
      d1 == d2 && checkExpr (.pg_hi21 e1) page2
    | ⟨.W64, .ADR d1 e1⟩, ⟨.W64, .ADR d2 (.int64 v2)⟩ =>
      d1 == d2 && checkExpr e1 v2
    | ⟨.W64, .B e1⟩, ⟨.W64, .B (.int64 t2)⟩ =>
      checkExpr e1 t2
    | ⟨.W64, .BL e1⟩, ⟨.W64, .BL (.int64 t2)⟩ =>
      checkExpr e1 t2
    | ⟨.W64, .B_cond c1 e1⟩, ⟨.W64, .B_cond c2 (.int64 t2)⟩ =>
      c1 == c2 && checkExpr e1 t2
    | ⟨w1, .CBZ r1 e1⟩, ⟨w2, .CBZ r2 (.int64 t2)⟩ =>
      if h : w1 = w2 then
        h ▸ r1 == r2 && checkExpr e1 t2
      else false
    | ⟨w1, .CBNZ r1 e1⟩, ⟨w2, .CBNZ r2 (.int64 t2)⟩ =>
      if h : w1 = w2 then
        h ▸ r1 == r2 && checkExpr e1 t2
      else false
    | ⟨w1, .TBZ r1 b1 e1⟩, ⟨w2, .TBZ r2 b2 (.int64 t2)⟩ =>
      if h : w1 = w2 then
        h ▸ r1 == r2 && b1 == b2 && checkExpr e1 t2
      else false
    | ⟨w1, .TBNZ r1 b1 e1⟩, ⟨w2, .TBNZ r2 b2 (.int64 t2)⟩ =>
      if h : w1 = w2 then
        h ▸ r1 == r2 && b1 == b2 && checkExpr e1 t2
      else false
    | ⟨w1, .ADD_e d1 s1 (.imm ⟨e1, sh1⟩)⟩, ⟨w2, .ADD_e d2 s2 (.imm ⟨.int64 v2, sh2⟩)⟩ =>
      if h : w1 = w2 then
        h ▸ d1 == d2 && h ▸ s1 == s2 && sh1 == sh2 && checkExpr e1 v2
      else false
    | ⟨w1, .LDR d1 (.addr ⟨b1, .imm ⟨e1, idx1⟩⟩)⟩, ⟨w2, .LDR d2 (.addr ⟨b2, .imm ⟨.int64 v2, idx2⟩⟩)⟩ =>
      if h : w1 = w2 then
        h ▸ d1 == d2 && b1 == b2 && idx1 == idx2 && checkExpr e1 v2
      else false
    | ⟨.W32, .LDRB d1 ⟨b1, .imm ⟨e1, idx1⟩⟩⟩, ⟨.W32, .LDRB d2 ⟨b2, .imm ⟨.int64 v2, idx2⟩⟩⟩ =>
      d1 == d2 && b1 == b2 && idx1 == idx2 && checkExpr e1 v2
    | _, _ => false

/-- Count the number of `.instr` directives in an AArch64 `Program`. -/
def countArmInstrs (prog : Program) : Nat :=
  prog.foldl (fun n d => match d with | .instr _ => n + 1 | _ => n) 0

/-- Compute the label address table `(label, vaddr)` for an AArch64 `Program` placed at `base`. -/
def armProgramLabels (base : Nat) (prog : Program) : List (Label × Nat) :=
  let rec go (pc : Nat) (acc : List (Label × Nat)) : Program → List (Label × Nat)
    | [] => acc.reverse
    | .label l :: ds => go pc ((l, pc) :: acc) ds
    | .instr _ :: ds => go (pc + 4) acc ds
    | .byteArray bs :: ds => go (pc + bs.size) acc ds
    | .word n _ :: ds => go (pc + n) acc ds
    | .align _ _ :: ds => go pc acc ds
    | .nop _ :: ds => go (pc + 4) acc ds
    | .nops n :: ds => go (pc + n) acc ds
  go base [] prog

/-- Decode every 32-bit word of `bytes` at `vaddr` and verify exact 1-to-1 correspondence with
every `.instr` directive in `prog` under label table `lookup`. When `allowAdrpRelax` is `true`,
also accepts adjacent `ADRP xD, sym; ADD xD, xD, :lo12:sym` pairs relaxed by `lld` to
`NOP; ADR xD, sym` with exact matching register and resolved target address. -/
def matchArmProgram (bytes : ByteArray) (vaddr : Nat) (prog : Program)
    (lookup : Label → Option Nat) (allowExt : Label → Bool := fun _ => false)
    (allowAdrpRelax : Bool := false) : Except String Unit := do
  let expectedBytes := countArmInstrs prog * 4
  if bytes.size != expectedBytes then
    throw s!"AArch64 byte length mismatch at {hexNat vaddr}: got {bytes.size}, expected {expectedBytes}"
  let rec go (off : Nat) (idx : Nat) : Program → Except String Unit
    | [] =>
      if off == bytes.size then pure ()
      else throw s!"trailing bytes at {hexNat (vaddr + off)}"
    | .label _ :: ds => go off (idx + 1) ds
    | .instr expected1 :: .instr expected2 :: ds => do
      let some w1 := readU32LE bytes off
        | throw s!"truncated 32-bit word at {hexNat (vaddr + off)}"
      let dec1 ← decodeArmWord (vaddr + off) w1
      if armInstrMatches expected1 dec1 (vaddr + off) lookup allowExt then
        go (off + 4) (idx + 1) (.instr expected2 :: ds)
      else if allowAdrpRelax then
        match expected1, expected2 with
        | ⟨.W64, .ADRP (.low (.reg rd1) .W64) e1⟩,
          ⟨.W64, .ADD_e (.low (.reg rd2) .W64) (.low (.reg rn2) .W64) (.imm ⟨.lo12 e2, .S0⟩)⟩ =>
          if rd1 == rd2 && rd1 == rn2 && e1 == e2 then
            let some w2 := readU32LE bytes (off + 4)
              | throw s!"truncated 32-bit word at {hexNat (vaddr + off + 4)}"
            let dec2 ← decodeArmWord (vaddr + off + 4) w2
            match dec1, dec2 with
            | ⟨.W64, .NOP⟩, ⟨.W64, .ADR (.low (.reg rd3) .W64) (.int64 targetAddr)⟩ =>
              let targetOk :=
                match evalArmConst (vaddr + off + 4) lookup e1 with
                | some v1 => v1 == targetAddr
                | none => armConstIsExternal allowExt e1
              if rd3 == rd1 && targetOk then
                go (off + 8) (idx + 2) ds
              else
                throw s!"AArch64 relaxed NOP+ADR target/register mismatch at {hexNat (vaddr + off)} (directive #{idx})"
            | _, _ =>
              throw s!"AArch64 instruction mismatch at {hexNat (vaddr + off)} (directive #{idx}, word {hexNat w1.toNat})"
          else
            throw s!"AArch64 instruction mismatch at {hexNat (vaddr + off)} (directive #{idx}, word {hexNat w1.toNat})"
        | _, _ =>
          throw s!"AArch64 instruction mismatch at {hexNat (vaddr + off)} (directive #{idx}, word {hexNat w1.toNat})"
      else
        throw s!"AArch64 instruction mismatch at {hexNat (vaddr + off)} (directive #{idx}, word {hexNat w1.toNat})"
    | .instr expected :: ds => do
      let some w32 := readU32LE bytes off
        | throw s!"truncated 32-bit word at {hexNat (vaddr + off)}"
      let decoded ← decodeArmWord (vaddr + off) w32
      if !armInstrMatches expected decoded (vaddr + off) lookup allowExt then
        throw s!"AArch64 instruction mismatch at {hexNat (vaddr + off)} (directive #{idx}, word {hexNat w32.toNat})"
      go (off + 4) (idx + 1) ds
    | _ :: _ => throw s!"unexpected data directive in AArch64 code section at {hexNat (vaddr + off)}"
  go 0 0 prog

end

end NativeRustc.Binary.Arm

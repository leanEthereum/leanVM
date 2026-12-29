module

public import Kraken.X64.Syntax
public import Bridge.Elf.Binary.Elf64

open Kraken.X64 (Operation)

/-!
# Pure, total x86-64 variable-length instruction decoder for Kraken

Decodes raw linked x86-64 machine-code bytes directly into Kraken's `Instr` AST
(`Kraken.X64.Syntax`) without `clang`, `objdump`, or `.s` text parsing:

- Covers every scalar general-purpose instruction used across `sphincs_verify`,
  `sphincs_verify_bool`, `sphincs_verify_checked`, `memcpy`, `memset`, `keccak_f`,
  `Hasher::update`, and `Hasher::finalize`, plus multi-byte alignment NOPs (`0x90`,
  `0x66 0x90`, `0x0F 0x1F`, `0x66 [0x2E] 0x0F 0x1F`).
- Decodes further scalar forms: `lock`, `xchg` with memory, `div`, `ud2`, `pause`, `sfence`, `tzcnt`,
  `lzcnt`, `popcnt`, `bsr`, `bt` with an immediate, `movslq` and 16-bit forms.
- Decodes the VEX-encoded BMI1, BMI2, AVX, AVX2 and VPCLMULQDQ forms that `decodeVexBmi` and
  `decodeVexAvx` list.
- Explicitly rejects every other VEX form, EVEX, legacy SSE, x87, address-size-override (`0x67`)
  and unknown encodings.
  Rejecting `0x67` and requiring exact RIP-relative memory forms for `@GOTPCREL` operands
  automatically rejects linker `GOTPCRELX` relaxations (`movq@GOTPCREL -> leaq`,
  `callq *@GOTPCREL -> addr32 call`).
- Provides `matchX64Program` to decode a linked ELF function slice and produce its exact
  per-instruction byte-size list (`List Nat`) verified 1-to-1 against a proved Kraken `Program`.
-/

namespace NativeRustc.Binary.X64

open NativeRustc.Binary.Elf64

@[expose] public section

/-- Decode a 4-bit register index (`0..15`) to `Reg64`. -/
def decodeReg64 (n : Nat) : Option Reg64 :=
  match n with
  | 0  => some .rax | 1  => some .rcx | 2  => some .rdx | 3  => some .rbx
  | 4  => some .rsp | 5  => some .rbp | 6  => some .rsi | 7  => some .rdi
  | 8  => some .r8  | 9  => some .r9  | 10 => some .r10 | 11 => some .r11
  | 12 => some .r12 | 13 => some .r13 | 14 => some .r14 | 15 => some .r15
  | _  => none

/-- Decode an 8-bit register index (`0..15`), accounting for presence of a REX prefix
(without REX, indices `4..7` name `ah, ch, dh, bh`; with REX, they name `spl, bpl, sil, dil`). -/
def decodeReg8 (hasRex : Bool) (n : Nat) : Option (Reg .W8) :=
  if !hasRex then
    match n with
    | 0 => some (.low .rax .W8) | 1 => some (.low .rcx .W8)
    | 2 => some (.low .rdx .W8) | 3 => some (.low .rbx .W8)
    | 4 => some .ah | 5 => some .ch | 6 => some .dh | 7 => some .bh
    | _ => none
  else
    (decodeReg64 n).map (fun r => .low r .W8)

/-- Decode a register of width `w` from a 4-bit register index (`0..15`). -/
def decodeReg (w : Width) (hasRex : Bool) (n : Nat) : Option (Reg w) :=
  match w with
  | .W8  => decodeReg8 hasRex n
  | .W16 => (decodeReg64 n).map (fun r => .low r .W16)
  | .W32 => (decodeReg64 n).map (fun r => .low r .W32)
  | .W64 => (decodeReg64 n).map (fun r => .low r .W64)

/-- Decode a 4-bit x86-64 condition code (`0x0..0xF`). -/
def decodeCond (n : Nat) : Option CondCode :=
  match n with
  | 0x0 => some .o  | 0x1 => some .no | 0x2 => some .c  | 0x3 => some .nc
  | 0x4 => some .z  | 0x5 => some .nz | 0x6 => some .be | 0x7 => some .a
  | 0x8 => some .s  | 0x9 => some .ns | 0xA => some .p  | 0xB => some .np
  | 0xC => some .l  | 0xD => some .ge | 0xE => some .le | 0xF => some .g
  | _   => none

/-- Decode a 2-bit SIB scale to `Width` (`0->1, 1->2, 2->4, 3->8`). -/
def decodeScale (s : Nat) : Width :=
  match s with
  | 0 => .W8
  | 1 => .W16
  | 2 => .W32
  | _ => .W64

/-- Sign-extend an 8-bit unsigned byte to `Int64`. -/
def sext8 (b : UInt8) : Int64 :=
  let n := b.toNat
  if n >= 128 then Int64.ofInt ((n : Int) - 256) else Int64.ofNat n

/-- Sign-extend a 32-bit unsigned word to `Int64`. -/
def sext32 (u : UInt32) : Int64 :=
  let n := u.toNat
  if n >= 0x80000000 then Int64.ofInt ((n : Int) - 0x100000000) else Int64.ofNat n

/-- Read a signed 8-bit immediate at `off`, returning `(val, off + 1)`. -/
def readS8 (bs : ByteArray) (off : Nat) : Except String (Int64 × Nat) := do
  let some b := readU8 bs off | throw s!"truncated imm8/disp8 at offset {off}"
  pure (sext8 b, off + 1)

/-- Read an unsigned 8-bit immediate at `off`, returning `(val, off + 1)`. -/
def readImmU8 (bs : ByteArray) (off : Nat) : Except String (Int64 × Nat) := do
  let some b := readU8 bs off | throw s!"truncated uimm8 at offset {off}"
  pure (Int64.ofNat b.toNat, off + 1)

/-- Read a signed 32-bit immediate/displacement at `off`, returning `(val, off + 4)`. -/
def readS32 (bs : ByteArray) (off : Nat) : Except String (Int64 × Nat) := do
  let some u := readU32LE bs off | throw s!"truncated imm32/disp32 at offset {off}"
  pure (sext32 u, off + 4)

/-- Read a 64-bit immediate at `off`, returning `(val, off + 8)`. -/
def readS64 (bs : ByteArray) (off : Nat) : Except String (Int64 × Nat) := do
  let some i := readI64LE bs off | throw s!"truncated imm64 at offset {off}"
  pure (i, off + 8)

/-- Decoded REX prefix flags. -/
structure Rex where
  present : Bool := false
  w       : Bool := false
  r       : Bool := false
  x       : Bool := false
  b       : Bool := false
  deriving Repr, BEq

/-- Parse an optional REX prefix byte (`0x40..0x4F`). -/
def parseRex (bs : ByteArray) (off : Nat) : Rex × Nat :=
  match readU8 bs off with
  | some byte =>
    let n := byte.toNat
    if 0x40 ≤ n && n ≤ 0x4F then
      ({ present := true,
         w := (n &&& 8) != 0,
         r := (n &&& 4) != 0,
         x := (n &&& 2) != 0,
         b := (n &&& 1) != 0 }, off + 1)
    else ({}, off)
  | none => ({}, off)

/-- Decoded ModRM (+ optional SIB + displacement) operand. -/
structure DecodedModRM (w : Width) where
  regField : Nat
  rm       : RegOrMem w
  nextOff  : Nat

/-- Decode a ModRM byte (plus optional SIB and displacement) starting at `off` in 64-bit address mode. -/
def decodeModRM (w : Width) (rex : Rex) (bs : ByteArray) (off : Nat) : Except String (DecodedModRM w) := do
  let some modrm := readU8 bs off | throw s!"truncated ModRM byte at offset {off}"
  let m := modrm.toNat
  let modBits := (m >>> 6) &&& 3
  let reg3 := (m >>> 3) &&& 7
  let rm3 := m &&& 7
  let regFull := (if rex.r then 8 else 0) + reg3
  let rmFull := (if rex.b then 8 else 0) + rm3
  let pos := off + 1
  if modBits == 3 then
    let some r := decodeReg w rex.present rmFull
      | throw s!"invalid ModRM register index {rmFull}"
    return { regField := regFull, rm := .reg r, nextOff := pos }
  -- Memory operand
  if rm3 == 4 then
    -- SIB byte follows
    let some sibByte := readU8 bs pos | throw s!"truncated SIB byte at offset {pos}"
    let s := sibByte.toNat
    let scale := decodeScale ((s >>> 6) &&& 3)
    let idx3 := (s >>> 3) &&& 7
    let base3 := s &&& 7
    let idxFull := (if rex.x then 8 else 0) + idx3
    let baseFull := (if rex.b then 8 else 0) + base3
    let pos2 := pos + 1
    let idxOpt : Option AddrIndex ←
      if idxFull == 4 then pure none -- RSP cannot be an index (encoding for "no index")
      else
        let some ir := decodeReg64 idxFull | throw s!"invalid SIB index reg {idxFull}"
        pure (some { reg := ir, scale })
    if modBits == 0 && base3 == 5 then
      -- [idx*scale + disp32], no base register
      let (disp, pos3) ← readS32 bs pos2
      return { regField := regFull, rm := .mem { base := none, idx := idxOpt, disp := .int64 disp }, nextOff := pos3 }
    else
      let some br := decodeReg64 baseFull | throw s!"invalid SIB base reg {baseFull}"
      let (disp, pos3) ← match modBits with
        | 0 => pure (0, pos2)
        | 1 => readS8 bs pos2
        | _ => readS32 bs pos2
      return { regField := regFull, rm := .mem { base := some (.reg br), idx := idxOpt, disp := .int64 disp }, nextOff := pos3 }
  else if modBits == 0 && rm3 == 5 then
    -- RIP-relative: disp32(%rip)
    let (disp, pos2) ← readS32 bs pos
    return { regField := regFull, rm := .mem { base := some .rip, idx := none, disp := .int64 disp }, nextOff := pos2 }
  else
    let some br := decodeReg64 rmFull | throw s!"invalid ModRM base reg {rmFull}"
    let (disp, pos2) ← match modBits with
      | 0 => pure (0, pos)
      | 1 => readS8 bs pos
      | _ => readS32 bs pos
    return { regField := regFull, rm := .mem { base := some (.reg br), idx := none, disp := .int64 disp }, nextOff := pos2 }

/-- A decoded VEX prefix (`0xC5` with one byte, `0xC4` with two): the ModRM extensions `r`, `x`, `b`,
the opcode map (`1`: `0x0F`, `2`: `0x0F 0x38`, `3`: `0x0F 0x3A`), `W`, the register `vvvv` names
(uncomplemented), `L` (256 bits) and `pp` (`0`: none, `1`: `0x66`, `2`: `0xF3`, `3`: `0xF2`). -/
structure Vex where
  r    : Bool
  x    : Bool
  b    : Bool
  map  : Nat
  w    : Bool
  vvvv : Nat
  l    : Bool
  pp   : Nat

/-- Parse a VEX prefix at `off`, returning it and the offset of its opcode byte. -/
def parseVex (bs : ByteArray) (off : Nat) : Option (Vex × Nat) :=
  match readU8 bs off, readU8 bs (off + 1), readU8 bs (off + 2) with
  | some 0xC5, some b1, _ =>
    let n := b1.toNat
    some ({ r := (n &&& 0x80) == 0, x := false, b := false, map := 1, w := false,
            vvvv := 15 - ((n >>> 3) &&& 15), l := (n &&& 4) != 0, pp := n &&& 3 }, off + 2)
  | some 0xC4, some b1, some b2 =>
    let n1 := b1.toNat
    let n2 := b2.toNat
    some ({ r := (n1 &&& 0x80) == 0, x := (n1 &&& 0x40) == 0, b := (n1 &&& 0x20) == 0,
            map := n1 &&& 0x1F, w := (n2 &&& 0x80) != 0, vvvv := 15 - ((n2 >>> 3) &&& 15),
            l := (n2 &&& 4) != 0, pp := n2 &&& 3 }, off + 3)
  | _, _, _ => none

/-- The ModRM operand of a VEX instruction: the `reg` field, the `r/m` field's register index
(`.inl`) or memory address (`.inr`), and the offset after it. -/
structure VexModRM where
  reg     : Nat
  rm      : Nat ⊕ AddrExpr
  nextOff : Nat

/-- Decode the ModRM byte (with SIB and displacement) of a VEX instruction at `off`. -/
def decodeVexModRM (v : Vex) (bs : ByteArray) (off : Nat) : Except String VexModRM := do
  let m ← decodeModRM .W64 { present := true, w := v.w, r := v.r, x := v.x, b := v.b } bs off
  match m.rm with
  | .mem a => pure { reg := m.regField, rm := .inr a, nextOff := m.nextOff }
  | .reg _ =>
    let some byte := readU8 bs off | throw s!"truncated ModRM byte at offset {off}"
    pure { reg := m.regField, rm := .inl ((if v.b then 8 else 0) + (byte.toNat &&& 7)),
           nextOff := m.nextOff }

/-- A general-purpose register operand of a VEX instruction, of width `w`, by its index (`0..15`). -/
def vexGpReg (w : Width) (n : Nat) : Except String (Reg w) :=
  match decodeReg w true n with
  | some r => pure r
  | none => throw s!"invalid register index {n}"

/-- The `r/m` operand of a VEX instruction as a general-purpose register or memory of width `w`. -/
def vexGpRm (w : Width) (m : VexModRM) : Except String (RegOrMem w) :=
  match m.rm with
  | .inl n => return .reg (← vexGpReg w n)
  | .inr a => pure (.mem a)

/-- Decode a VEX-encoded BMI1 or BMI2 instruction (`andn`, `blsr`, `bzhi`, `shlx`, `shrx`, `mulx`,
`pdep`, `rorx`) whose opcode byte is at `pos`, at `off`; `none` if `v` and the opcode name none of
them. Each takes `L = 0`; `W` selects 64 bits. -/
def decodeVexBmi (v : Vex) (bs : ByteArray) (off pos : Nat) : Except String (Option (Instr × Nat)) := do
  let some opByte := readU8 bs pos | throw "truncated VEX opcode"
  let op := opByte.toNat
  let isBmi :=
    (v.map == 2 && ((v.pp == 0 && (op == 0xF2 || op == 0xF3 || op == 0xF5)) ||
      (op == 0xF7 && (v.pp == 1 || v.pp == 3)) || (v.pp == 3 && (op == 0xF6 || op == 0xF5)))) ||
    (v.map == 3 && v.pp == 3 && op == 0xF0)
  if !isBmi then return none
  if v.l then throw "VEX.L = 1 in a BMI instruction"
  let w : Width := if v.w then .W64 else .W32
  let m ← decodeVexModRM v bs (pos + 1)
  let rm ← vexGpRm w m
  let d ← vexGpReg w m.reg
  let s ← vexGpReg w v.vvvv
  let done (o : Operation w) := some (Instr.regular .W64 w o, m.nextOff - off)
  if v.map == 3 then
    if v.vvvv != 0 then throw "VEX.vvvv in rorx"
    let (imm, next) ← readImmU8 bs m.nextOff
    return some (.regular .W64 w (.rorx d rm (.int64 imm)), next - off)
  match v.pp, op with
  | 0, 0xF2 => return done (.andn d s rm)
  | 0, 0xF3 =>
    if (m.reg &&& 7) != 1 then throw s!"unsupported VEX 0F38 F3 /{m.reg &&& 7}"
    return done (.blsr s rm)
  | 0, 0xF5 => return done (.bzhi d rm s)
  | 1, 0xF7 => return done (.shlx d rm s)
  | 3, 0xF7 => return done (.shrx d rm s)
  | 3, 0xF6 => return done (.mulx d s rm)
  | 3, 0xF5 => return done (.pdep d s rm)
  | _, _ => throw s!"unsupported VEX BMI opcode {hexNat op}"

/-- The vector register of a 4-bit index (`0..15`; the decoder forms no other index). -/
def regMmOf (n : Nat) : RegMm :=
  match n with
  | 0  => .mm0  | 1  => .mm1  | 2  => .mm2  | 3  => .mm3
  | 4  => .mm4  | 5  => .mm5  | 6  => .mm6  | 7  => .mm7
  | 8  => .mm8  | 9  => .mm9  | 10 => .mm10 | 11 => .mm11
  | 12 => .mm12 | 13 => .mm13 | 14 => .mm14 | _  => .mm15

/-- The vector register of width `w` and index `n`. -/
def avxRegOf : (w : AvxWidth) → Nat → AvxReg w
  | .W128, n => .xmm (regMmOf n)
  | .W256, n => .ymm (regMmOf n)
  | .W512, n => .zmm (regMmOf n)

/-- Decode a VEX-encoded AVX, AVX2 or VPCLMULQDQ instruction whose opcode byte is at `pos`, at `off`;
a form that no case lists is rejected. `L` gives the width (128 or 256
bits) unless the form fixes it, and `W` is `0` unless it selects the lane or register width.
Operands: `D` the ModRM `reg` field, `V` the register `vvvv` names, `R` the `r/m` field, in
Kraken's order (destination first). -/
def decodeVexAvx (v : Vex) (bs : ByteArray) (off pos : Nat) : Except String (Instr × Nat) := do
  let some opByte := readU8 bs pos | throw "truncated VEX opcode"
  let op := opByte.toNat
  let w : AvxWidth := if v.l then .W256 else .W128
  let unsupported {α : Type} : Except String α :=
    throw s!"unsupported VEX instruction (map {v.map}, pp {v.pp}, opcode {hexNat op}, L {v.l}, W {v.w})"
  -- VZEROUPPER (0F 77, no ModRM)
  if v.map == 1 && v.pp == 0 && op == 0x77 then
    if v.l || v.w || v.vvvv != 0 then unsupported
    return (.avx .W64 .W128 .vzeroupper, pos + 1 - off)
  let m ← decodeVexModRM v bs (pos + 1)
  let D (w : AvxWidth) : AvxReg w := avxRegOf w m.reg
  let V (w : AvxWidth) : AvxReg w := avxRegOf w v.vvvv
  let R (w : AvxWidth) : AvxRegOrMem w := match m.rm with
    | .inl n => .avx (avxRegOf w n)
    | .inr a => .mem a
  let isReg := match m.rm with | .inl _ => true | .inr _ => false
  let done (w : AvxWidth) (o : AvxOperation w) : Except String (Instr × Nat) :=
    pure (.avx .W64 w o, m.nextOff - off)
  let imm8 : Except String (ConstExpr × Nat) := do
    let (i, p) ← readImmU8 bs m.nextOff
    pure (.int64 i, p)
  let doneImm (w : AvxWidth) (o : ConstExpr → AvxOperation w) : Except String (Instr × Nat) := do
    let (i, p) ← imm8
    pure (.avx .W64 w (o i), p - off)
  -- The checks of `L`, `W` and an unused `vvvv` each form makes before it decodes
  let need (l : Option Bool) (wBit : Bool) (usesV : Bool) : Except String Unit :=
    if l.any (· != v.l) || v.w != wBit || (!usesV && v.vvvv != 0) then unsupported else pure ()
  let laneW : Width := if v.w then .W64 else .W32
  match v.map, v.pp, op with
  -- Map 0F, no prefix
  | 1, 0, 0x10 => need none false false; done w (.vmovups (.avx (D w)) (R w))
  | 1, 0, 0x11 => need none false false; done w (.vmovups (R w) (.avx (D w)))
  | 1, 0, 0x28 => need none false false; done w (.vmovaps (.avx (D w)) (R w))
  | 1, 0, 0x29 => need none false false; done w (.vmovaps (R w) (.avx (D w)))
  | 1, 0, 0x13 =>
    need (some false) false false
    let .inr a := m.rm | unsupported
    done .W128 (.vmovlpsStore a (D .W128))
  | 1, 0, 0x16 =>
    need (some false) false true
    if !isReg then unsupported
    done .W128 (.vmovlhps (.avx (D .W128)) (.avx (V .W128)) (R .W128))
  | 1, 0, 0x14 => need none false true; done w (.vunpcklp .W32 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 0, 0x50 =>
    need none false false
    let .inl n := m.rm | unsupported
    done w (.vmovmsk .W32 (← vexGpReg .W32 m.reg) (avxRegOf w n))
  | 1, 0, 0x57 => need none false true; done w (.vxorp .W32 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 0, 0xC6 => need none false true; doneImm w (.vshufp .W32 (.avx (D w)) (.avx (V w)) (R w))
  -- Map 0F, 0x66
  | 1, 1, 0x10 => need none false false; done w (.vmovupd (.avx (D w)) (R w))
  | 1, 1, 0x11 => need none false false; done w (.vmovupd (R w) (.avx (D w)))
  | 1, 1, 0x28 => need none false false; done w (.vmovapd (.avx (D w)) (R w))
  | 1, 1, 0x29 => need none false false; done w (.vmovapd (R w) (.avx (D w)))
  | 1, 1, 0x14 => need none false true; done w (.vunpcklp .W64 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0x15 => need none false true; done w (.vunpckhp .W64 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0x2E => need (some false) false false; done .W128 (.vucomisd (D .W128) (R .W128))
  | 1, 1, 0x50 =>
    need none false false
    let .inl n := m.rm | unsupported
    done w (.vmovmsk .W64 (← vexGpReg .W32 m.reg) (avxRegOf w n))
  | 1, 1, 0x54 => need none false true; done w (.vandp .W64 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0x57 => need none false true; done w (.vxorp .W64 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0x5C => need none false true; done w (.vsubpd (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0x60 => need none false true; done w (.vpunpckl .W8 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0x61 => need none false true; done w (.vpunpckl .W16 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0x62 => need none false true; done w (.vpunpckl .W32 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0x63 => need none false true; done w (.vpackss .W8 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0x64 => need none false true; done w (.vpcmpgt .W8 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0x68 => need none false true; done w (.vpunpckh .W8 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0x69 => need none false true; done w (.vpunpckh .W16 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0x6A => need none false true; done w (.vpunpckh .W32 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0x6B => need none false true; done w (.vpackss .W16 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0x6C => need none false true; done w (.vpunpckl .W64 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0x6D => need none false true; done w (.vpunpckh .W64 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0x6E =>
    need (some false) v.w false
    done .W128 (.vmovIn laneW (D .W128) (← vexGpRm laneW m))
  | 1, 1, 0x6F => need none false false; done w (.vmovdqa (.avx (D w)) (R w))
  | 1, 1, 0x70 => need none false false; doneImm w (.vpshufd (.avx (D w)) (R w))
  | 1, 1, 0x71 | 1, 1, 0x72 | 1, 1, 0x73 =>
    need none false true
    let .inl n := m.rm | unsupported
    let src : AvxRegOrMem w := .avx (avxRegOf w n)
    let dst : AvxRegOrMem w := .avx (V w)
    let shift (o : AvxShiftCount → AvxOperation w) := doneImm w fun i => o (.imm8 i)
    match op, m.reg &&& 7 with
    | 0x71, 2 => shift (.vpsrl .W16 dst src)
    | 0x71, 6 => shift (.vpsll .W16 dst src)
    | 0x72, 2 => shift (.vpsrl .W32 dst src)
    | 0x72, 4 => shift (.vpsra .W32 dst src)
    | 0x72, 6 => shift (.vpsll .W32 dst src)
    | 0x73, 2 => shift (.vpsrl .W64 dst src)
    | 0x73, 3 => doneImm w (.vpsrldq dst src)
    | 0x73, 6 => shift (.vpsll .W64 dst src)
    | _, _ => unsupported
  | 1, 1, 0x74 => need none false true; done w (.vpcmpeq .W8 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0x75 => need none false true; done w (.vpcmpeq .W16 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0x76 => need none false true; done w (.vpcmpeq .W32 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0x7E =>
    need (some false) v.w false
    done .W128 (.vmovOut laneW (← vexGpRm laneW m) (D .W128))
  | 1, 1, 0x7F => need none false false; done w (.vmovdqa (R w) (.avx (D w)))
  | 1, 1, 0xC6 => need none false true; doneImm w (.vshufp .W64 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0xD4 => need none false true; done w (.vpadd .W64 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0xD6 =>
    need (some false) false false
    match m.rm with
    | .inl n => done .W128 (.vmovq (avxRegOf .W128 n) (D .W128))
    | .inr a => done .W128 (.vmovOut .W64 (.mem a) (D .W128))
  | 1, 1, 0xD7 =>
    need none false false
    let .inl n := m.rm | unsupported
    done w (.vmovmsk .W8 (← vexGpReg .W32 m.reg) (avxRegOf w n))
  | 1, 1, 0xDA => need none false true; done w (.vpminu .W8 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0xDB => need none false true; done w (.vpand (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0xDE => need none false true; done w (.vpmaxu .W8 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0xDF => need none false true; done w (.vpandn (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0xE7 =>
    need none false false
    if isReg then unsupported
    done w (.vmovntdq (R w) (.avx (D w)))
  | 1, 1, 0xEB => need none false true; done w (.vpor (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0xEF => need none false true; done w (.vpxor (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0xF4 => need none false true; done w (.vpmuludq (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0xF6 => need none false true; done w (.vpsadbw (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0xFB => need none false true; done w (.vpsub .W64 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0xFC => need none false true; done w (.vpadd .W8 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0xFD => need none false true; done w (.vpadd .W16 (.avx (D w)) (.avx (V w)) (R w))
  | 1, 1, 0xFE => need none false true; done w (.vpadd .W32 (.avx (D w)) (.avx (V w)) (R w))
  -- Map 0F, 0xF3
  | 1, 2, 0x10 =>
    need (some false) false false
    let .inr a := m.rm | unsupported
    done .W128 (.vmovsLoad .W32 (D .W128) a)
  | 1, 2, 0x6F => need none false false; done w (.vmovdqu (.avx (D w)) (R w))
  | 1, 2, 0x7E =>
    need (some false) false false
    match m.rm with
    | .inl n => done .W128 (.vmovq (D .W128) (avxRegOf .W128 n))
    | .inr a => done .W128 (.vmovIn .W64 (D .W128) (.mem a))
  | 1, 2, 0x7F => need none false false; done w (.vmovdqu (R w) (.avx (D w)))
  -- Map 0F, 0xF2
  | 1, 3, 0x10 =>
    need (some false) false false
    let .inr a := m.rm | unsupported
    done .W128 (.vmovsLoad .W64 (D .W128) a)
  | 1, 3, 0x11 =>
    need (some false) false false
    let .inr a := m.rm | unsupported
    done .W128 (.vmovsStore .W64 a (D .W128))
  | 1, 3, 0x12 => need (some false) false false; done .W128 (.vmovddup (.avx (D .W128)) (R .W128))
  | 1, 3, 0x2C =>
    need (some false) v.w false
    done .W128 (.vcvttsd2si laneW (← vexGpReg laneW m.reg) (R .W128))
  | 1, 3, 0x58 => need (some false) false true; done .W128 (.vaddsd (D .W128) (V .W128) (R .W128))
  | 1, 3, 0x59 => need (some false) false true; done .W128 (.vmulsd (D .W128) (V .W128) (R .W128))
  | 1, 3, 0x5C => need (some false) false true; done .W128 (.vsubsd (D .W128) (V .W128) (R .W128))
  | 1, 3, 0x5E => need (some false) false true; done .W128 (.vdivsd (D .W128) (V .W128) (R .W128))
  -- Map 0F38, 0x66
  | 2, 1, 0x00 => need none false true; done w (.vpshufb (.avx (D w)) (.avx (V w)) (R w))
  | 2, 1, 0x17 => need none false false; done w (.vptest (.avx (D w)) (R w))
  | 2, 1, 0x19 => need (some true) false false; done .W256 (.vbroadcastsd (.avx (D .W256)) (R .W128))
  | 2, 1, 0x25 =>
    need (some true) false false
    done .W256 (.vpmovsx .W32 .W64 (sw := .W128) (D .W256) (R .W128))
  | 2, 1, 0x29 => need none false true; done w (.vpcmpeq .W64 (.avx (D w)) (.avx (V w)) (R w))
  | 2, 1, 0x2B => need none false true; done w (.vpackus .W16 (.avx (D w)) (.avx (V w)) (R w))
  | 2, 1, 0x30 =>
    need (some false) false false
    done .W128 (.vpmovzx .W8 .W16 (sw := .W128) (D .W128) (R .W128))
  -- VPMOVZXBQ ymm1, xmm2 (Intel SDM, PMOVZX: VEX.256.66.0F38.WIG 32 /r), from a register, with W = 0 only
  | 2, 1, 0x32 =>
    need (some true) false false
    if !isReg then unsupported
    done .W256 (.vpmovzx .W8 .W64 (sw := .W128) (D .W256) (R .W128))
  | 2, 1, 0x35 =>
    need (some true) false false
    done .W256 (.vpmovzx .W32 .W64 (sw := .W128) (D .W256) (R .W128))
  | 2, 1, 0x36 => need (some true) false true; done .W256 (.vpermd (.avx (D .W256)) (.avx (V .W256)) (R .W256))
  | 2, 1, 0x37 => need none false true; done w (.vpcmpgt .W64 (.avx (D w)) (.avx (V w)) (R w))
  | 2, 1, 0x3F => need none false true; done w (.vpmaxu .W32 (.avx (D w)) (.avx (V w)) (R w))
  | 2, 1, 0x40 => need none false true; done w (.vpmull .W32 (.avx (D w)) (.avx (V w)) (R w))
  | 2, 1, 0x41 => need (some false) false false; done .W128 (.vphminposuw (.avx (D .W128)) (R .W128))
  | 2, 1, 0x45 => need none v.w true; done w (.vpsrlv laneW (.avx (D w)) (.avx (V w)) (R w))
  | 2, 1, 0x47 => need none v.w true; done w (.vpsllv laneW (.avx (D w)) (.avx (V w)) (R w))
  | 2, 1, 0x58 => need none false false; done w (.vpbroadcast .W32 (.avx (D w)) (R .W128))
  | 2, 1, 0x59 => need none false false; done w (.vpbroadcast .W64 (.avx (D w)) (R .W128))
  | 2, 1, 0x5A =>
    need (some true) false false
    if isReg then unsupported
    done .W256 (.vbroadcasti128 (.avx (D .W256)) (R .W128))
  | 2, 1, 0x78 => need none false false; done w (.vpbroadcast .W8 (.avx (D w)) (R .W128))
  | 2, 1, 0x79 => need none false false; done w (.vpbroadcast .W16 (.avx (D w)) (R .W128))
  | 2, 1, 0x8C =>
    need none v.w true
    let .inr a := m.rm | unsupported
    done w (.vpmaskmovLoad laneW (D w) (V w) a)
  -- Map 0F3A, 0x66
  | 3, 1, 0x00 => need (some true) true false; doneImm .W256 (.vpermq (.avx (D .W256)) (R .W256))
  | 3, 1, 0x01 => need (some true) true false; doneImm .W256 (.vpermpd (.avx (D .W256)) (R .W256))
  | 3, 1, 0x02 => need none false true; doneImm w (.vpblend .W32 (.avx (D w)) (.avx (V w)) (R w))
  | 3, 1, 0x06 =>
    need (some true) false true
    doneImm .W256 (.vperm2f128 (.avx (D .W256)) (.avx (V .W256)) (R .W256))
  | 3, 1, 0x0B =>
    need (some false) false true
    doneImm .W128 (.vroundsd (D .W128) (V .W128) (R .W128))
  | 3, 1, 0x0C => need none false true; doneImm w (.vblendp .W32 (.avx (D w)) (.avx (V w)) (R w))
  | 3, 1, 0x0F => need none false true; doneImm w (.vpalignr (.avx (D w)) (.avx (V w)) (R w))
  | 3, 1, 0x14 =>
    need (some false) false false
    let dst : RegOrMem (if isReg then .W32 else .W8) ← vexGpRm _ m
    doneImm .W128 (.vpextr .W8 dst (D .W128))
  | 3, 1, 0x16 =>
    need (some false) v.w false
    doneImm .W128 (.vpextr laneW (← vexGpRm laneW m) (D .W128))
  | 3, 1, 0x17 =>
    need (some false) false false
    doneImm .W128 (.vextractps (← vexGpRm .W32 m) (D .W128))
  | 3, 1, 0x18 =>
    need (some true) false true
    doneImm .W256 (.vinsertf128 (.avx (D .W256)) (.avx (V .W256)) (R .W128))
  | 3, 1, 0x19 =>
    need (some true) false false
    doneImm .W256 (.vextractf128 (R .W128) (.avx (D .W256)))
  | 3, 1, 0x22 =>
    need (some false) v.w true
    doneImm .W128 (.vpinsr laneW (D .W128) (V .W128) (← vexGpRm laneW m))
  | 3, 1, 0x38 =>
    need (some true) false true
    doneImm .W256 (.vinserti128 (.avx (D .W256)) (.avx (V .W256)) (R .W128))
  | 3, 1, 0x39 =>
    need (some true) false false
    doneImm .W256 (.vextracti128 (R .W128) (.avx (D .W256)))
  | 3, 1, 0x44 => need none false true; doneImm w (.vpclmulqdq (.avx (D w)) (.avx (V w)) (R w))
  | 3, 1, 0x46 =>
    need (some true) false true
    doneImm .W256 (.vperm2i128 (.avx (D .W256)) (.avx (V .W256)) (R .W256))
  | 3, 1, 0x4B =>
    need none false true
    -- The fourth register is the immediate's high four bits; its low four must be zero.
    let some ib := readU8 bs m.nextOff | throw "truncated VEX register immediate"
    if ib.toNat &&& 15 != 0 then unsupported
    pure (.avx .W64 w (.vblendvp .W64 (.avx (D w)) (.avx (V w)) (R w) (avxRegOf w (ib.toNat >>> 4))),
      m.nextOff + 1 - off)
  | _, _, _ => unsupported

/-- Decode an ALU operation selector (`0..7`: `add, or, adc, sbb, and, sub, xor, cmp`). -/
def mkAluOp {w : Width} (sel : Nat) (dst : RegOrMem w) (src : Operand w) : Option (Operation w) :=
  match sel with
  | 0 => some (.add dst src)
  | 1 => some (.or dst src)
  | 2 => some (.adc dst src)
  | 3 => some (.sbb dst src)
  | 4 => some (.and dst src)
  | 5 => some (.sub dst src)
  | 6 => some (.xor dst src)
  | 7 => some (.cmp dst src)
  | _ => none

/-- Decode a Group 2 shift/rotate selector (`0..7`). -/
def mkShiftOp {w : Width} (sel : Nat) (dst : RegOrMem w) (cnt : ShiftCountExpr) : Option (Operation w) :=
  match sel with
  | 0 => some (.rol dst cnt)
  | 1 => some (.ror dst cnt)
  | 2 => some (.rcl dst cnt)
  | 3 => some (.rcr dst cnt)
  | 4 => some (.shl dst cnt)
  | 5 => some (.shr dst cnt)
  | 7 => some (.sar dst cnt)
  | _ => none

/-- Decode a single x86-64 NOP instruction starting at `off`, returning its byte length if the
bytes at `off` form a canonical NOP (`0x90`, `0x66 0x90`, `[0x66] [0x2E] 0x0F 0x1F /0`). -/
def tryDecodeNop (bs : ByteArray) (off : Nat) : Option Nat :=
  match readU8 bs off with
  | some 0x90 => some 1
  | some 0x66 =>
    match readU8 bs (off + 1) with
    | some 0x90 => some 2
    | some 0x2E =>
      match readU8 bs (off + 2), readU8 bs (off + 3) with
      | some 0x0F, some 0x1F =>
        match decodeModRM .W32 {} bs (off + 4) with
        | .ok m => if m.regField == 0 then some (m.nextOff - off) else none
        | .error _ => none
      | _, _ => none
    | some 0x0F =>
      match readU8 bs (off + 2) with
      | some 0x1F =>
        match decodeModRM .W32 {} bs (off + 3) with
        | .ok m => if m.regField == 0 then some (m.nextOff - off) else none
        | .error _ => none
      | _ => none
    | _ => none
  | some 0x0F =>
    match readU8 bs (off + 1) with
    | some 0x1F =>
      match decodeModRM .W32 {} bs (off + 2) with
      | .ok m => if m.regField == 0 then some (m.nextOff - off) else none
      | .error _ => none
    | _ => none
  | _ => none

/-- Decode one or more consecutive NOP instructions covering `targetLen` bytes starting at `off`. -/
def checkNopPadding (bs : ByteArray) (off targetLen : Nat) : Bool :=
  let rec go (pos rem : Nat) : Nat → Bool
    | 0 => rem == 0
    | fuel + 1 =>
      if rem == 0 then true
      else match tryDecodeNop bs pos with
        | some n => if n > 0 && n ≤ rem then go (pos + n) (rem - n) fuel else false
        | none => false
  targetLen > 0 && go off targetLen targetLen

/-- The decoder of `decodeX64Instr`, without its check of a `ud2`'s form.
Returns `(decodedInstr, byteLen)`. Rejects EVEX, legacy SSE, x87, `addr32` (`0x67`), unknown opcodes
and the VEX forms `decodeVexBmi` and `decodeVexAvx` do not decode.
The legacy prefixes it accepts are `0xF3` (the string moves, `pause`, `tzcnt`, `lzcnt`, `popcnt`),
`0xF0` (`lock` `cmpxchg`, `xadd`, `inc`, `dec` to memory) and `0x66` (the NOPs and the listed 16-bit
forms). `F3 0F BC/BD/B8` decode as TZCNT/LZCNT/POPCNT. On a CPU without BMI1/LZCNT, the bytes
`F3 0F BC` and `F3 0F BD` execute as BSF and BSR, with other results. The decoding is the
instruction's meaning only on a CPU with those features. -/
def decodeX64InstrCore (bs : ByteArray) (off pc : Nat) : Except String (Instr × Nat) := do
  let err {α : Type} (msg : String) : Except String α :=
    throw s!"x86-64 decode error at {hexNat pc} (off {off}): {msg}"
  if readU8 bs off == none then err "unexpected EOF"

  -- Canonical NOP forms first (including 0x66/0x2E-prefixed multi-byte NOPs)
  if let some nopLen := tryDecodeNop bs off then
    return (.regular .W64 .W64 .nop, nopLen)

  -- Legacy prefixes: only `0x66`, `0xF3` (or `0x66 0xF3`, in this order) and `0xF0`, each at most once.
  let (p66, pF3, pF0, posP) : Bool × Bool × Bool × Nat :=
    match readU8 bs off, readU8 bs (off + 1) with
    | some 0x66, some 0xF3 => (true, true, false, off + 2)
    | some 0x66, _ => (true, false, false, off + 1)
    | some 0xF3, _ => (false, true, false, off + 1)
    | some 0xF0, _ => (false, false, true, off + 1)
    | _, _ => (false, false, false, off)
  -- Reject every other legacy prefix (0x67 addr32, segment overrides, 0xF2, a repeated prefix)
  let some pb := readU8 bs posP | err "truncated instruction after its prefixes"
  let fb := pb.toNat
  if fb == 0x67 || fb == 0x66 || fb == 0xF0 || fb == 0xF2 || fb == 0xF3 ||
     fb == 0x26 || fb == 0x2E || fb == 0x36 || fb == 0x3E || fb == 0x64 || fb == 0x65 then
    err s!"disallowed prefix byte {hexNat fb}"
  -- VEX (0xC4, 0xC5), without a legacy prefix: the BMI1 and BMI2 forms (`decodeVexBmi`) and the AVX,
  -- AVX2 and VPCLMULQDQ forms (`decodeVexAvx`); reject EVEX (0x62)
  if (fb == 0xC4 || fb == 0xC5) && posP == off then
    let some (v, pos) := parseVex bs off | err "truncated VEX prefix"
    match decodeVexBmi v bs off pos with
    | .ok (some r) => return r
    | .ok none =>
      match decodeVexAvx v bs off pos with
      | .ok r => return r
      | .error e => err e
    | .error e => err e
  if fb == 0xC4 || fb == 0xC5 || fb == 0x62 then
    err s!"VEX/EVEX SIMD prefix {hexNat fb} rejected"

  let (rex, pos0) := parseRex bs posP
  if p66 && rex.w then err "REX.W with the 0x66 prefix"
  let opW : Width := if p66 then .W16 else if rex.w then .W64 else .W32
  let some opByte := readU8 bs pos0 | err "truncated opcode after REX"
  let op := opByte.toNat
  let pos1 := pos0 + 1
  -- The byte after the opcode (`0` past the end), which only the prefixed forms read before decoding it
  let next := ((readU8 bs pos1).map (·.toNat)).getD 0

  -- 0xF3: the `rep` string moves (MOVSB 0xA4, MOVSL/MOVSQ 0xA5), PAUSE (0x90), and TZCNT (0x0F 0xBC),
  -- LZCNT (0x0F 0xBD) and POPCNT (0x0F 0xB8), these three also of 16 bits with 0x66 before 0xF3.
  if pF3 then
    if !p66 && (op == 0xA4 || op == 0xA5) then
      let w : Width := if op == 0xA4 then .W8 else if rex.w then .W64 else .W32
      return (.regular .W64 w (.movs true), pos1 - off)
    if !p66 && !rex.present && op == 0x90 then
      return (.regular .W64 .W64 .pause, pos1 - off)
    if op == 0x0F && (next == 0xBC || next == 0xBD || next == 0xB8) then
      let m ← decodeModRM opW rex bs (pos1 + 1)
      let some dst := decodeReg opW rex.present m.regField | err "invalid tzcnt/lzcnt/popcnt dst"
      let ins : Operation opW :=
        if next == 0xBC then .tzcnt dst m.rm else if next == 0xBD then .lzcnt dst m.rm else .popcnt dst m.rm
      return (.regular .W64 opW ins, m.nextOff - off)
    err s!"disallowed prefix byte {hexNat 0xF3}"

  -- 0xF0: LOCK CMPXCHG (0x0F 0xB1), LOCK XADD (0x0F 0xC1), LOCK INC and DEC (0xFF /0, /1), to memory
  if pF0 then
    let lockMem (w : Width) (lop : LockOp w) (m : DecodedModRM w) : Except String (Instr × Nat) :=
      match m.rm with
      | .mem a => pure (.regular .W64 w (.lock lop a), m.nextOff - off)
      | .reg _ => err "register destination with the 0xF0 prefix"
    if op == 0x0F && (next == 0xB1 || next == 0xC1) then
      let m ← decodeModRM opW rex bs (pos1 + 1)
      let some src := decodeReg opW rex.present m.regField | err "invalid lock cmpxchg/xadd src"
      return (← lockMem opW (if next == 0xB1 then .cmpxchg src else .xadd src) m)
    if op == 0xFF then
      let m ← decodeModRM opW rex bs pos1
      match m.regField &&& 7 with
      | 0 => return (← lockMem opW .inc m)
      | 1 => return (← lockMem opW .dec m)
      | sel => err s!"unsupported FF /{sel} with 0xF0"
    err s!"disallowed prefix byte {hexNat 0xF0}"

  -- 0x66 alone: the accepted 16-bit forms, decoded below at width 16: MOV r/m16, r16 (0x89) and
  -- MOV r/m16, imm16 (0xC7 /0), both to memory; CMP (0x39, 0x3B, 0x81 /7, 0x83 /7); XOR r/m16, imm8
  -- (0x83 /6); TEST r/m16, r16 (0x85); AND r/m16, r16 (0x21); ADD r16, r/m16 (0x03); INC r/m16
  -- (0xFF /0); DEC r16 (0xFF /1, a register only: Intel SDM, DEC r/m16); DIV r/m16 (0xF7 /6);
  -- MOV r16, imm16 (0xB8..0xBF).
  if p66 then
    let sel := (next >>> 3) &&& 7
    let isMem := next >>> 6 != 3
    let ok :=
      (op == 0x89 && isMem) || (op == 0xC7 && sel == 0 && isMem) || op == 0x39 || op == 0x3B ||
      (op == 0x81 && sel == 7) || (op == 0x83 && (sel == 7 || sel == 6)) || op == 0x85 ||
      op == 0x21 || op == 0x03 || (op == 0xFF && (sel == 0 || (sel == 1 && !isMem))) || (op == 0xF7 && sel == 6) ||
      (0xB8 ≤ op && op ≤ 0xBF)
    if !ok then err s!"unsupported opcode {hexNat op} with the 0x66 prefix"

  -- The immediate of operand size (`iz`): 16 bits at width 16, else 32 bits, sign-extended.
  let readImmZ (p : Nat) : Except String (Int64 × Nat) :=
    if p66 then
      match readU16LE bs p with
      | some imm =>
        let n := imm.toNat
        pure (if n ≥ 0x8000 then Int64.ofInt ((n : Int) - 0x10000) else Int64.ofNat n, p + 2)
      | none => err "truncated imm16"
    else readS32 bs p

  -- Two-byte 0x0F escape
  if op == 0x0F then
    let some op2Byte := readU8 bs pos1 | err "truncated 0x0F second opcode byte"
    let op2 := op2Byte.toNat
    let pos2 := pos1 + 1

    -- UD2 (0x0F 0x0B), bare: no legacy prefix and no REX (`pos0 = off`), so its length is 2.
    if op2 == 0x0B then
      if pos0 != off then err "prefixed ud2"
      return (.regular .W64 .W64 .ud2, pos2 - off)

    -- SFENCE (0x0F 0xAE 0xF8)
    if op2 == 0xAE then
      if rex.present || readU8 bs pos2 != some 0xF8 then err "unsupported 0x0F 0xAE form"
      return (.regular .W64 .W64 (.fence .s), pos2 + 1 - off)

    -- BSR r, r/m (0x0F 0xBD)
    if op2 == 0xBD then
      let m ← decodeModRM opW rex bs pos2
      let some dst := decodeReg opW rex.present m.regField | err "invalid bsr dst"
      return (.regular .W64 opW (.bsr dst m.rm), m.nextOff - off)

    -- BT r, imm8 (0x0F 0xBA /4)
    if op2 == 0xBA then
      let m ← decodeModRM opW rex bs pos2
      if (m.regField &&& 7) != 4 then err s!"unsupported 0F BA /{(m.regField &&& 7)}"
      let .reg _ := m.rm | err "memory operand in bt imm8 unsupported"
      let (imm, pos3) ← readImmU8 bs m.nextOff
      return (.regular .W64 opW (.bt m.rm (.imm (.int64 imm))), pos3 - off)

    -- CMOVcc r, r/m (0x0F 0x40..0x4F)
    if 0x40 ≤ op2 && op2 ≤ 0x4F then
      let some cc := decodeCond (op2 - 0x40) | err "invalid cmovcc"
      let m ← decodeModRM opW rex bs pos2
      let some dst := decodeReg opW rex.present m.regField | err "invalid cmovcc dst"
      return (.regular .W64 opW (.cmovcc cc dst m.rm), m.nextOff - off)

    -- Jcc rel32 (0x0F 0x80..0x8F)
    if 0x80 ≤ op2 && op2 ≤ 0x8F then
      let some cc := decodeCond (op2 - 0x80) | err "invalid jcc rel32"
      let (rel, pos3) ← readS32 bs pos2
      let len := pos3 - off
      let target := Int64.ofNat (pc + len) + rel
      return (.regular .W64 .W64 (.jcc cc (hexNat target.toBitVec.toNat)), len)

    -- SETcc r/m8 (0x0F 0x90..0x9F)
    if 0x90 ≤ op2 && op2 ≤ 0x9F then
      let some cc := decodeCond (op2 - 0x90) | err "invalid setcc"
      let m ← decodeModRM .W8 rex bs pos2
      return (.regular .W64 .W8 (.setcc cc m.rm), m.nextOff - off)

    -- BT r/m, r (0x0F 0xA3) and BTS r/m, r (0x0F 0xAB)
    if op2 == 0xA3 || op2 == 0xAB then
      let m ← decodeModRM opW rex bs pos2
      let some bitReg := decodeReg opW rex.present m.regField | err "invalid bt/bts bit reg"
      match m.rm with
      | .reg baseReg =>
        if op2 == 0xA3 then
          return (.regular .W64 opW (.bt (.reg baseReg) (.regOrMem (.reg bitReg))), m.nextOff - off)
        else
          return (.regular .W64 opW (.bts (.reg baseReg) (.regOrMem (.reg bitReg))), m.nextOff - off)
      | .mem _ => err "memory operand in bt/bts unsupported"

    -- SHLD / SHRD (0x0F 0xA4 imm8, 0xA5 %cl, 0xAC imm8, 0xAD %cl)
    if op2 == 0xA4 || op2 == 0xA5 || op2 == 0xAC || op2 == 0xAD then
      let m ← decodeModRM opW rex bs pos2
      let some srcReg := decodeReg opW rex.present m.regField | err "invalid shld/shrd src reg"
      let (cnt, pos3) ←
        if op2 == 0xA4 || op2 == 0xAC then
          let (imm, p) ← readImmU8 bs m.nextOff
          pure (.imm8 (.int64 imm), p)
        else
          pure (.cl, m.nextOff)
      if op2 == 0xA4 || op2 == 0xA5 then
        return (.regular .W64 opW (.shld m.rm srcReg cnt), pos3 - off)
      else
        return (.regular .W64 opW (.shrd m.rm srcReg cnt), pos3 - off)

    -- IMUL r, r/m (0x0F 0xAF)
    if op2 == 0xAF then
      let m ← decodeModRM opW rex bs pos2
      let some dst := decodeReg opW rex.present m.regField | err "invalid imul dst"
      return (.regular .W64 opW (.imul none (.reg dst) (.regOrMem m.rm)), m.nextOff - off)

    -- MOVZX r, r/m8 (0x0F 0xB6) / MOVZX r, r/m16 (0x0F 0xB7)
    if op2 == 0xB6 || op2 == 0xB7 then
      let srcW : Width := if op2 == 0xB6 then .W8 else .W16
      let m ← decodeModRM srcW rex bs pos2
      let some dst := decodeReg opW rex.present m.regField | err "invalid movzx dst"
      return (.regular .W64 opW (.movzx (.reg dst) m.rm), m.nextOff - off)

    -- MOVSX r, r/m8 (0x0F 0xBE) / MOVSX r, r/m16 (0x0F 0xBF)
    if op2 == 0xBE || op2 == 0xBF then
      let srcW : Width := if op2 == 0xBE then .W8 else .W16
      let m ← decodeModRM srcW rex bs pos2
      let some dst := decodeReg opW rex.present m.regField | err "invalid movsx dst"
      return (.regular .W64 opW (.movsx (.reg dst) m.rm), m.nextOff - off)

    -- BSWAP r32/r64 (0x0F 0xC8..0xCF)
    if 0xC8 ≤ op2 && op2 ≤ 0xCF then
      let regIdx := (if rex.b then 8 else 0) + (op2 - 0xC8)
      let some r := decodeReg opW rex.present regIdx | err "invalid bswap reg"
      return (.regular .W64 opW (.bswap r), pos2 - off)

    err s!"unsupported 0x0F opcode {hexNat op2}"

  -- Standard 1-byte ALU opcodes (0x00..0x3D): sel = op >>> 3, form = op &&& 7
  if op < 0x40 && (op &&& 7) < 6 then
    let sel := op >>> 3
    let form := op &&& 7
    match form with
    | 0 => -- op r/m8, r8
      let m ← decodeModRM .W8 rex bs pos1
      let some src := decodeReg .W8 rex.present m.regField | err "invalid alu8 src"
      let some ins := mkAluOp sel m.rm (.reg src) | err "invalid alu8 sel"
      return (.regular .W64 .W8 ins, m.nextOff - off)
    | 1 => -- op r/m, r
      let m ← decodeModRM opW rex bs pos1
      let some src := decodeReg opW rex.present m.regField | err "invalid alu src"
      let some ins := mkAluOp sel m.rm (.reg src) | err "invalid alu sel"
      return (.regular .W64 opW ins, m.nextOff - off)
    | 2 => -- op r8, r/m8
      let m ← decodeModRM .W8 rex bs pos1
      let some dst := decodeReg .W8 rex.present m.regField | err "invalid alu8 dst"
      let some ins := mkAluOp sel (.reg dst) (.regOrMem m.rm) | err "invalid alu8 sel"
      return (.regular .W64 .W8 ins, m.nextOff - off)
    | 3 => -- op r, r/m
      let m ← decodeModRM opW rex bs pos1
      let some dst := decodeReg opW rex.present m.regField | err "invalid alu dst"
      let some ins := mkAluOp sel (.reg dst) (.regOrMem m.rm) | err "invalid alu sel"
      return (.regular .W64 opW ins, m.nextOff - off)
    | 4 => -- op %al, imm8
      let (imm, pos2) ← readS8 bs pos1
      let some ins := mkAluOp sel (.reg (.low .rax .W8)) (.imm (.int64 imm)) | err "invalid alu al imm8"
      return (.regular .W64 .W8 ins, pos2 - off)
    | 5 => -- op %eax/%rax, imm32
      let (imm, pos2) ← readS32 bs pos1
      let some ins := mkAluOp sel (.reg (.low .rax opW)) (.imm (.int64 imm)) | err "invalid alu rax imm32"
      return (.regular .W64 opW ins, pos2 - off)
    | _ => err "unreachable alu form"

  -- PUSH r64 (0x50..0x57)
  if 0x50 ≤ op && op ≤ 0x57 then
    let regIdx := (if rex.b then 8 else 0) + (op - 0x50)
    let some r := decodeReg64 regIdx | err "invalid push reg"
    return (.regular .W64 .W64 (.push (.reg (.low r .W64))), pos1 - off)

  -- POP r64 (0x58..0x5F)
  if 0x58 ≤ op && op ≤ 0x5F then
    let regIdx := (if rex.b then 8 else 0) + (op - 0x58)
    let some r := decodeReg64 regIdx | err "invalid pop reg"
    return (.regular .W64 .W64 (.pop (.reg (.low r .W64))), pos1 - off)

  -- MOVSXD r64, r/m32 (REX.W 0x63; AT&T `movslq`)
  if op == 0x63 then
    if !rex.w then err "0x63 without REX.W"
    let m ← decodeModRM .W32 rex bs pos1
    let some dst := decodeReg .W64 rex.present m.regField | err "invalid movslq dst"
    return (.regular .W64 .W64 (.movsx (.reg dst) m.rm), m.nextOff - off)

  -- XCHG r/m, r (0x86 W8, 0x87 W16/W32/W64), with memory
  if op == 0x86 || op == 0x87 then
    let w : Width := if op == 0x86 then .W8 else opW
    let m ← decodeModRM w rex bs pos1
    let .mem _ := m.rm | err "register operands in xchg unsupported"
    let some src := decodeReg w rex.present m.regField | err "invalid xchg reg"
    return (.regular .W64 w (.xchg m.rm src), m.nextOff - off)

  -- PUSH sign-extended imm32 (0x68) / imm8 (0x6A)
  if op == 0x68 || op == 0x6A then
    let (imm, pos2) ← if op == 0x68 then readS32 bs pos1 else readS8 bs pos1
    return (.regular .W64 .W64 (.push (.imm (.int64 imm))), pos2 - off)

  -- IMUL r, r/m, imm32 (0x69) / imm8 (0x6B)
  if op == 0x69 || op == 0x6B then
    let m ← decodeModRM opW rex bs pos1
    let some dst := decodeReg opW rex.present m.regField | err "invalid imul3 dst"
    let (imm, pos2) ← if op == 0x69 then readS32 bs m.nextOff else readS8 bs m.nextOff
    return (.regular .W64 opW (.imul (some (.reg dst)) m.rm (.imm (.int64 imm))), pos2 - off)

  -- Jcc rel8 (0x70..0x7F)
  if 0x70 ≤ op && op ≤ 0x7F then
    let some cc := decodeCond (op - 0x70) | err "invalid jcc rel8"
    let (rel, pos2) ← readS8 bs pos1
    let len := pos2 - off
    let target := Int64.ofNat (pc + len) + rel
    return (.regular .W64 .W64 (.jcc cc (hexNat target.toBitVec.toNat)), len)

  -- Group 1 ALU with immediate (0x80 r/m8 imm8, 0x81 r/m imm32, 0x83 r/m sext-imm8)
  if op == 0x80 || op == 0x81 || op == 0x83 then
    let w : Width := if op == 0x80 then .W8 else opW
    let m ← decodeModRM w rex bs pos1
    let sel := m.regField &&& 7
    let (imm, pos2) ← if op == 0x81 then readImmZ m.nextOff else readS8 bs m.nextOff
    let some ins := mkAluOp sel m.rm (.imm (.int64 imm)) | err "invalid grp1 sel"
    return (.regular .W64 w ins, pos2 - off)

  -- TEST r/m, r (0x84 W8, 0x85 W32/W64)
  if op == 0x84 || op == 0x85 then
    let w : Width := if op == 0x84 then .W8 else opW
    let m ← decodeModRM w rex bs pos1
    let some src := decodeReg w rex.present m.regField | err "invalid test src"
    return (.regular .W64 w (.test m.rm (.reg src)), m.nextOff - off)

  -- MOV r/m, r (0x88 W8, 0x89 W32/W64)
  if op == 0x88 || op == 0x89 then
    let w : Width := if op == 0x88 then .W8 else opW
    let m ← decodeModRM w rex bs pos1
    let some src := decodeReg w rex.present m.regField | err "invalid mov src"
    return (.regular .W64 w (.mov m.rm (.reg src)), m.nextOff - off)

  -- MOV r, r/m (0x8A W8, 0x8B W32/W64)
  if op == 0x8A || op == 0x8B then
    let w : Width := if op == 0x8A then .W8 else opW
    let m ← decodeModRM w rex bs pos1
    let some dst := decodeReg w rex.present m.regField | err "invalid mov dst"
    return (.regular .W64 w (.mov (.reg dst) (.regOrMem m.rm)), m.nextOff - off)

  -- LEA r, m (0x8D)
  if op == 0x8D then
    let m ← decodeModRM opW rex bs pos1
    let some dst := decodeReg opW rex.present m.regField | err "invalid lea dst"
    match m.rm with
    | .mem a => return (.regular .W64 opW (.lea dst a), m.nextOff - off)
    | .reg _ => err "register operand in lea"

  -- TEST al/eax/rax, imm (0xA8 W8, 0xA9 W32/W64)
  if op == 0xA8 || op == 0xA9 then
    let w : Width := if op == 0xA8 then .W8 else opW
    let (imm, pos2) ← if op == 0xA8 then readS8 bs pos1 else readS32 bs pos1
    return (.regular .W64 w (.test (.reg (.low .rax w)) (.imm (.int64 imm))), pos2 - off)

  -- MOV r8, imm8 (0xB0..0xB7)
  if 0xB0 ≤ op && op ≤ 0xB7 then
    let regIdx := (if rex.b then 8 else 0) + (op - 0xB0)
    let some dst := decodeReg8 rex.present regIdx | err "invalid mov r8 imm8 dst"
    let (imm, pos2) ← readS8 bs pos1
    return (.regular .W64 .W8 (.mov (.reg dst) (.imm (.int64 imm))), pos2 - off)

  -- MOV r32, imm32 / MOVABS r64, imm64 (0xB8..0xBF)
  if 0xB8 ≤ op && op ≤ 0xBF then
    let regIdx := (if rex.b then 8 else 0) + (op - 0xB8)
    let some dst := decodeReg opW rex.present regIdx | err "invalid mov r imm dst"
    let (imm, pos2) ← if rex.w then readS64 bs pos1 else readImmZ pos1
    return (.regular .W64 opW (.mov (.reg dst) (.imm (.int64 imm))), pos2 - off)

  -- Group 2 shifts/rotates (0xC0/C1 imm8, 0xD0/D1 1, 0xD2/D3 %cl)
  if op == 0xC0 || op == 0xC1 || op == 0xD0 || op == 0xD1 || op == 0xD2 || op == 0xD3 then
    let w : Width := if op == 0xC0 || op == 0xD0 || op == 0xD2 then .W8 else opW
    let m ← decodeModRM w rex bs pos1
    let sel := m.regField &&& 7
    let (cnt, pos2) ←
      if op == 0xC0 || op == 0xC1 then
        let (imm, p) ← readImmU8 bs m.nextOff
        pure (.imm8 (.int64 imm), p)
      else if op == 0xD0 || op == 0xD1 then
        pure (.imm8 (.int64 1), m.nextOff)
      else
        pure (.cl, m.nextOff)
    let some ins := mkShiftOp sel m.rm cnt | err s!"invalid shift grp2 sel={sel}"
    return (.regular .W64 w ins, pos2 - off)

  -- RET (0xC3)
  if op == 0xC3 then
    return (.regular .W64 .W64 .ret, pos1 - off)

  -- MOV r/m, imm (0xC6 /0 W8 imm8, 0xC7 /0 W32/W64 imm32)
  if op == 0xC6 || op == 0xC7 then
    let w : Width := if op == 0xC6 then .W8 else opW
    let m ← decodeModRM w rex bs pos1
    if (m.regField &&& 7) != 0 then err s!"unsupported C6/C7 /{(m.regField &&& 7)}"
    let (imm, pos2) ← if op == 0xC6 then readS8 bs m.nextOff else readImmZ m.nextOff
    return (.regular .W64 w (.mov m.rm (.imm (.int64 imm))), pos2 - off)

  -- CALL rel32 (0xE8)
  if op == 0xE8 then
    let (rel, pos2) ← readS32 bs pos1
    let len := pos2 - off
    let target := Int64.ofNat (pc + len) + rel
    return (.regular .W64 .W64 (.call (.rel (.int64 target))), len)

  -- JMP rel32 (0xE9) / JMP rel8 (0xEB)
  if op == 0xE9 || op == 0xEB then
    let (rel, pos2) ← if op == 0xE9 then readS32 bs pos1 else readS8 bs pos1
    let len := pos2 - off
    let target := Int64.ofNat (pc + len) + rel
    return (.regular .W64 .W64 (.jmp (.rel (.int64 target))), len)

  -- Group 3 (0xF6 W8, 0xF7 W16/W32/W64): /0 test imm, /2 not, /3 neg, /4 mul, /5 imul1, /6 div
  if op == 0xF6 || op == 0xF7 then
    let w : Width := if op == 0xF6 then .W8 else opW
    let m ← decodeModRM w rex bs pos1
    let sel := m.regField &&& 7
    match sel with
    | 0 =>
      let (imm, pos2) ← if op == 0xF6 then readS8 bs m.nextOff else readS32 bs m.nextOff
      return (.regular .W64 w (.test m.rm (.imm (.int64 imm))), pos2 - off)
    | 2 => return (.regular .W64 w (.not m.rm), m.nextOff - off)
    | 3 => return (.regular .W64 w (.neg m.rm), m.nextOff - off)
    | 4 => return (.regular .W64 w (.mul m.rm), m.nextOff - off)
    | 5 => return (.regular .W64 w (.imul1 m.rm), m.nextOff - off)
    | 6 => return (.regular .W64 w (.div m.rm), m.nextOff - off)
    | _ => err s!"unsupported grp3 sel={sel}"

  -- Group 4/5 (0xFE W8, 0xFF W32/W64): /0 inc, /1 dec, /2 call *r/m64, /4 jmp *r/m64, /6 push r/m64
  if op == 0xFE then
    let m0 ← decodeModRM .W8 rex bs pos1
    match m0.regField &&& 7 with
    | 0 => return (.regular .W64 .W8 (.inc m0.rm), m0.nextOff - off)
    | 1 => return (.regular .W64 .W8 (.dec m0.rm), m0.nextOff - off)
    | sel => err s!"unsupported grp4 sel={sel}"
  if op == 0xFF then
    let m0 ← decodeModRM opW rex bs pos1
    match m0.regField &&& 7 with
    | 0 => return (.regular .W64 opW (.inc m0.rm), m0.nextOff - off)
    | 1 => return (.regular .W64 opW (.dec m0.rm), m0.nextOff - off)
    | 2 =>
      let m64 ← decodeModRM .W64 rex bs pos1
      match m64.rm with
      | .reg r => return (.regular .W64 .W64 (.call (.reg r)), m64.nextOff - off)
      | .mem a => return (.regular .W64 .W64 (.call (.mem a)), m64.nextOff - off)
    | 4 =>
      let m64 ← decodeModRM .W64 rex bs pos1
      match m64.rm with
      | .reg r => return (.regular .W64 .W64 (.jmp (.reg r)), m64.nextOff - off)
      | .mem a => return (.regular .W64 .W64 (.jmp (.mem a)), m64.nextOff - off)
    | 6 =>
      let m64 ← decodeModRM .W64 rex bs pos1
      return (.regular .W64 .W64 (.push (.regOrMem m64.rm)), m64.nextOff - off)
    | sel => err s!"unsupported grp5 sel={sel}"

  err s!"unsupported x86-64 opcode {hexNat op}"

/-- Whether `i` is a `ud2`, of any widths. -/
def isUd2Instr : Instr → Bool
  | .regular _ _ .ud2 => true
  | _ => false

/-- Decode a single x86-64 instruction at `(bs, off)` with virtual address `pc`
(`decodeX64InstrCore`), returning `(decodedInstr, byteLen)`. A `ud2` must be the bare `0F 0B`, of
widths 64 and length 2 (`decodeX64Instr_ud2`): the directive after it is then 2 bytes after it in
every accepted layout (`verifyX64Elf_ud2Size`). -/
def decodeX64Instr (bs : ByteArray) (off pc : Nat) : Except String (Instr × Nat) := do
  let r ← decodeX64InstrCore bs off pc
  if isUd2Instr r.1 && r != (.regular .W64 .W64 .ud2, 2) then
    throw s!"x86-64 decode error at {hexNat pc} (off {off}): ud2 of length {r.2}"
  pure r

/-- Evaluate a Kraken x86-64 `ConstExpr` using label addresses (a GOT slot's among them) and instruction span. -/
def evalX64Const (pc nextPc : Nat) (lookupLabel : Label → Option Nat) : ConstExpr → Option Int64
  | .label l => (lookupLabel l).map Int64.ofNat
  | .int64 i => some i
  | .after_current_instruction => some (Int64.ofNat nextPc)
  | .add a b => do pure ((← evalX64Const pc nextPc lookupLabel a) + (← evalX64Const pc nextPc lookupLabel b))
  | .sub a b => do pure ((← evalX64Const pc nextPc lookupLabel a) - (← evalX64Const pc nextPc lookupLabel b))

/-- True iff every `.label l` inside `e` satisfies `allowExt l`. -/
def x64ConstIsExternal (allowExt : Label → Bool) : ConstExpr → Bool
  | .label l => allowExt l
  | .int64 _ | .after_current_instruction => true
  | .add a b | .sub a b => x64ConstIsExternal allowExt a && x64ConstIsExternal allowExt b

/-- Compare two `ConstExpr`s for width-`w` value equality under concrete `pc`/`nextPc` and tables. -/
def constMatches (w : Width) (pc nextPc : Nat) (lookupLabel : Label → Option Nat)
    (allowExt : Label → Bool) (e1 e2 : ConstExpr) : Bool :=
  match evalX64Const pc nextPc lookupLabel e1, evalX64Const pc nextPc lookupLabel e2 with
  | some v1, some v2 =>
    match w with
    | .W8  => v1.toBitVec.setWidth 8 == v2.toBitVec.setWidth 8
    | .W16 => v1.toBitVec.setWidth 16 == v2.toBitVec.setWidth 16
    | .W32 => v1.toBitVec.setWidth 32 == v2.toBitVec.setWidth 32
    | .W64 => v1 == v2
  | none, some _ => x64ConstIsExternal allowExt e1
  | _, _ => false

/-- Check whether two x86-64 `AddrExpr`s match (handling RIP-relative displacements against labels/GOT). -/
def addrMatches (pc nextPc : Nat) (lookupLabel : Label → Option Nat)
    (allowExt : Label → Bool) (a1 a2 : AddrExpr) : Bool :=
  a1.base == a2.base && a1.idx == a2.idx &&
  constMatches .W64 pc nextPc lookupLabel allowExt a1.disp a2.disp

/-- Check whether two `RegOrMem w` operands match. -/
def rmMatches {w : Width} (pc nextPc : Nat) (lookupLabel : Label → Option Nat)
    (allowExt : Label → Bool) (x1 x2 : RegOrMem w) : Bool :=
  match x1, x2 with
  | .reg r1, .reg r2 => r1 == r2
  | .mem a1, .mem a2 => addrMatches pc nextPc lookupLabel allowExt a1 a2
  | _, _ => false

/-- Check whether two `Operand w` values match. -/
def opMatches {w : Width} (pc nextPc : Nat) (lookupLabel : Label → Option Nat)
    (allowExt : Label → Bool) (x1 x2 : Operand w) : Bool :=
  match x1, x2 with
  | .regOrMem a1, .regOrMem a2 => rmMatches pc nextPc lookupLabel allowExt a1 a2
  | .imm e1, .imm e2 => constMatches w pc nextPc lookupLabel allowExt e1 e2
  | _, _ => false

/-- Check whether two `ShiftCountExpr`s match. -/
def shiftMatches (pc nextPc : Nat) (lookupLabel : Label → Option Nat)
    (allowExt : Label → Bool) (c1 c2 : ShiftCountExpr) : Bool :=
  match c1, c2 with
  | .cl, .cl => true
  | .imm8 e1, .imm8 e2 => constMatches .W8 pc nextPc lookupLabel allowExt e1 e2
  | _, _ => false

/-- Check whether two `RelRegOrMem` branch/call targets match. Notice that `.mem` ONLY matches `.mem`
(never `.rel`), which guarantees that `callq *sym@GOTPCREL(%rip)` cannot match a relaxed direct `call`. -/
def targetMatches (pc nextPc : Nat) (lookupLabel : Label → Option Nat)
    (allowExt : Label → Bool) (t1 t2 : RelRegOrMem) : Bool :=
  match t1, t2 with
  | .rel e1, .rel (.int64 target2) =>
    let inner := match e1 with
      | .sub inner .after_current_instruction => inner
      | other => other
    match evalX64Const pc nextPc lookupLabel inner with
    | some v1 => v1 == target2
    | none => x64ConstIsExternal allowExt inner
  | .reg r1, .reg r2 => r1 == r2
  | .mem a1, .mem a2 => addrMatches pc nextPc lookupLabel allowExt a1 a2
  | _, _ => false

/-- Apply `f` to the memory operand of each operation `decodeVexAvx` forms; other operations unchanged. -/
def avxMapMem {m : Type → Type} [Monad m] (f : AddrExpr → m AddrExpr) {w : AvxWidth} :
    AvxOperation w → m (AvxOperation w) :=
  let r {w : AvxWidth} : AvxRegOrMem w → m (AvxRegOrMem w)
    | .avx x => pure (.avx x)
    | .mem a => .mem <$> f a
  let g {w : Width} : RegOrMem w → m (RegOrMem w)
    | .reg x => pure (.reg x)
    | .mem a => .mem <$> f a
  fun
  | .vmovups d s => return .vmovups (← r d) (← r s)
  | .vmovaps d s => return .vmovaps (← r d) (← r s)
  | .vmovupd d s => return .vmovupd (← r d) (← r s)
  | .vmovapd d s => return .vmovapd (← r d) (← r s)
  | .vmovdqa d s => return .vmovdqa (← r d) (← r s)
  | .vmovdqu d s => return .vmovdqu (← r d) (← r s)
  | .vmovntdq d s => return .vmovntdq (← r d) (← r s)
  | .vmovlpsStore a s => return .vmovlpsStore (← f a) s
  | .vmovsLoad n d a => return .vmovsLoad n d (← f a)
  | .vmovsStore n a s => return .vmovsStore n (← f a) s
  | .vmovIn n d s => return .vmovIn n d (← g s)
  | .vmovOut n d s => return .vmovOut n (← g d) s
  | .vmovddup d s => return .vmovddup (← r d) (← r s)
  | .vmovlhps d s1 s2 => return .vmovlhps (← r d) (← r s1) (← r s2)
  | .vunpcklp n d s1 s2 => return .vunpcklp n (← r d) (← r s1) (← r s2)
  | .vunpckhp n d s1 s2 => return .vunpckhp n (← r d) (← r s1) (← r s2)
  | .vxorp n d s1 s2 => return .vxorp n (← r d) (← r s1) (← r s2)
  | .vandp n d s1 s2 => return .vandp n (← r d) (← r s1) (← r s2)
  | .vsubpd d s1 s2 => return .vsubpd (← r d) (← r s1) (← r s2)
  | .vshufp n d s1 s2 i => return .vshufp n (← r d) (← r s1) (← r s2) i
  | .vucomisd s1 s2 => return .vucomisd s1 (← r s2)
  | .vcvttsd2si n d s => return .vcvttsd2si n d (← r s)
  | .vaddsd d s1 s2 => return .vaddsd d s1 (← r s2)
  | .vsubsd d s1 s2 => return .vsubsd d s1 (← r s2)
  | .vmulsd d s1 s2 => return .vmulsd d s1 (← r s2)
  | .vdivsd d s1 s2 => return .vdivsd d s1 (← r s2)
  | .vroundsd d s1 s2 i => return .vroundsd d s1 (← r s2) i
  | .vpunpckl n d s1 s2 => return .vpunpckl n (← r d) (← r s1) (← r s2)
  | .vpunpckh n d s1 s2 => return .vpunpckh n (← r d) (← r s1) (← r s2)
  | .vpackss n d s1 s2 => return .vpackss n (← r d) (← r s1) (← r s2)
  | .vpackus n d s1 s2 => return .vpackus n (← r d) (← r s1) (← r s2)
  | .vpcmpeq n d s1 s2 => return .vpcmpeq n (← r d) (← r s1) (← r s2)
  | .vpcmpgt n d s1 s2 => return .vpcmpgt n (← r d) (← r s1) (← r s2)
  | .vpadd n d s1 s2 => return .vpadd n (← r d) (← r s1) (← r s2)
  | .vpsub n d s1 s2 => return .vpsub n (← r d) (← r s1) (← r s2)
  | .vpmaxu n d s1 s2 => return .vpmaxu n (← r d) (← r s1) (← r s2)
  | .vpminu n d s1 s2 => return .vpminu n (← r d) (← r s1) (← r s2)
  | .vpmull n d s1 s2 => return .vpmull n (← r d) (← r s1) (← r s2)
  | .vpsllv n d s1 s2 => return .vpsllv n (← r d) (← r s1) (← r s2)
  | .vpsrlv n d s1 s2 => return .vpsrlv n (← r d) (← r s1) (← r s2)
  | .vpand d s1 s2 => return .vpand (← r d) (← r s1) (← r s2)
  | .vpandn d s1 s2 => return .vpandn (← r d) (← r s1) (← r s2)
  | .vpor d s1 s2 => return .vpor (← r d) (← r s1) (← r s2)
  | .vpxor d s1 s2 => return .vpxor (← r d) (← r s1) (← r s2)
  | .vpmuludq d s1 s2 => return .vpmuludq (← r d) (← r s1) (← r s2)
  | .vpsadbw d s1 s2 => return .vpsadbw (← r d) (← r s1) (← r s2)
  | .vpshufb d s1 s2 => return .vpshufb (← r d) (← r s1) (← r s2)
  | .vpermd d s1 s2 => return .vpermd (← r d) (← r s1) (← r s2)
  | .vpshufd d s i => return .vpshufd (← r d) (← r s) i
  | .vpsll n d s c => return .vpsll n (← r d) (← r s) c
  | .vpsrl n d s c => return .vpsrl n (← r d) (← r s) c
  | .vpsra n d s c => return .vpsra n (← r d) (← r s) c
  | .vpsrldq d s i => return .vpsrldq (← r d) (← r s) i
  | .vptest d s => return .vptest (← r d) (← r s)
  | .vphminposuw d s => return .vphminposuw (← r d) (← r s)
  | .vpbroadcast n d s => return .vpbroadcast n (← r d) (← r s)
  | .vbroadcastsd d s => return .vbroadcastsd (← r d) (← r s)
  | .vbroadcasti128 d s => return .vbroadcasti128 (← r d) (← r s)
  | .vpmovzx n k d s => return .vpmovzx n k d (← r s)
  | .vpmovsx n k d s => return .vpmovsx n k d (← r s)
  | .vpmaskmovLoad n d k a => return .vpmaskmovLoad n d k (← f a)
  | .vpermq d s i => return .vpermq (← r d) (← r s) i
  | .vpermpd d s i => return .vpermpd (← r d) (← r s) i
  | .vpblend n d s1 s2 i => return .vpblend n (← r d) (← r s1) (← r s2) i
  | .vblendp n d s1 s2 i => return .vblendp n (← r d) (← r s1) (← r s2) i
  | .vblendvp n d s1 s2 k => return .vblendvp n (← r d) (← r s1) (← r s2) k
  | .vpalignr d s1 s2 i => return .vpalignr (← r d) (← r s1) (← r s2) i
  | .vpclmulqdq d s1 s2 i => return .vpclmulqdq (← r d) (← r s1) (← r s2) i
  | .vperm2i128 d s1 s2 i => return .vperm2i128 (← r d) (← r s1) (← r s2) i
  | .vperm2f128 d s1 s2 i => return .vperm2f128 (← r d) (← r s1) (← r s2) i
  | .vinserti128 d s1 s2 i => return .vinserti128 (← r d) (← r s1) (← r s2) i
  | .vinsertf128 d s1 s2 i => return .vinsertf128 (← r d) (← r s1) (← r s2) i
  | .vextracti128 d s i => return .vextracti128 (← r d) (← r s) i
  | .vextractf128 d s i => return .vextractf128 (← r d) (← r s) i
  | .vpextr n d s i => return .vpextr n (← g d) s i
  | .vextractps d s i => return .vextractps (← g d) s i
  | .vpinsr n d s1 s2 i => return .vpinsr n d s1 (← g s2) i
  | op => pure op

/-- Check whether a decoded AVX operation matches an expected one at `[pc, nextPc)`: equal once the
expected memory operand is replaced by the decoded one, when `addrMatches` matches the two. -/
def avxOpMatches {w : AvxWidth} (pc nextPc : Nat) (lookupLabel : Label → Option Nat)
    (allowExt : Label → Bool) (expected decoded : AvxOperation w) : Bool :=
  let mems := ((avxMapMem (m := StateM (List AddrExpr))
    (fun a => do modify (a :: ·); pure a) decoded).run []).2
  match mems with
  | [a2] =>
    Id.run (avxMapMem (fun a1 => pure (if addrMatches pc nextPc lookupLabel allowExt a1 a2 then a2 else a1))
      expected) == decoded
  | _ => expected == decoded

/-- Check whether a decoded x86-64 `Instr` matches an expected Kraken `Instr` at `[pc, nextPc)`. -/
def x64InstrMatches (expected decoded : Instr) (pc nextPc : Nat)
    (lookupLabel : Label → Option Nat)
    (allowExt : Label → Bool := fun _ => false) : Bool :=
  if expected == decoded then true
  else
    match expected, decoded with
    | .regular aw1 w1 op1, .regular aw2 w2 op2 =>
      if aw1 != aw2 then false
      else if h : w1 = w2 then
        let op1' : Operation w2 := h ▸ op1
        match op1', op2 with
        | .mov d1 s1, .mov d2 s2 => rmMatches pc nextPc lookupLabel allowExt d1 d2 && opMatches pc nextPc lookupLabel allowExt s1 s2
        | .movzx (w' := u1) d1 s1, .movzx (w' := u2) d2 s2 =>
          if hu : u1 = u2 then
            rmMatches pc nextPc lookupLabel allowExt d1 d2 && rmMatches pc nextPc lookupLabel allowExt (hu ▸ s1) s2
          else false
        | .movsx (w' := u1) d1 s1, .movsx (w' := u2) d2 s2 =>
          if hu : u1 = u2 then
            rmMatches pc nextPc lookupLabel allowExt d1 d2 && rmMatches pc nextPc lookupLabel allowExt (hu ▸ s1) s2
          else false
        | .push s1, .push s2 => opMatches pc nextPc lookupLabel allowExt s1 s2
        | .pop d1, .pop d2 => rmMatches pc nextPc lookupLabel allowExt d1 d2
        | .setcc c1 d1, .setcc c2 d2 => c1 == c2 && rmMatches pc nextPc lookupLabel allowExt d1 d2
        | .cmovcc c1 d1 s1, .cmovcc c2 d2 s2 => c1 == c2 && d1 == d2 && rmMatches pc nextPc lookupLabel allowExt s1 s2
        | .lea d1 a1, .lea d2 a2 => d1 == d2 && addrMatches pc nextPc lookupLabel allowExt a1 a2
        | .add d1 s1, .add d2 s2 => rmMatches pc nextPc lookupLabel allowExt d1 d2 && opMatches pc nextPc lookupLabel allowExt s1 s2
        | .adc d1 s1, .adc d2 s2 => rmMatches pc nextPc lookupLabel allowExt d1 d2 && opMatches pc nextPc lookupLabel allowExt s1 s2
        | .sub d1 s1, .sub d2 s2 => rmMatches pc nextPc lookupLabel allowExt d1 d2 && opMatches pc nextPc lookupLabel allowExt s1 s2
        | .sbb d1 s1, .sbb d2 s2 => rmMatches pc nextPc lookupLabel allowExt d1 d2 && opMatches pc nextPc lookupLabel allowExt s1 s2
        | .cmp a1 b1, .cmp a2 b2 => rmMatches pc nextPc lookupLabel allowExt a1 a2 && opMatches pc nextPc lookupLabel allowExt b1 b2
        | .test a1 b1, .test a2 b2 => rmMatches pc nextPc lookupLabel allowExt a1 a2 && opMatches pc nextPc lookupLabel allowExt b1 b2
        | .and d1 s1, .and d2 s2 => rmMatches pc nextPc lookupLabel allowExt d1 d2 && opMatches pc nextPc lookupLabel allowExt s1 s2
        | .or d1 s1, .or d2 s2 => rmMatches pc nextPc lookupLabel allowExt d1 d2 && opMatches pc nextPc lookupLabel allowExt s1 s2
        | .xor d1 s1, .xor d2 s2 => rmMatches pc nextPc lookupLabel allowExt d1 d2 && opMatches pc nextPc lookupLabel allowExt s1 s2
        | .not d1, .not d2 => rmMatches pc nextPc lookupLabel allowExt d1 d2
        | .neg d1, .neg d2 => rmMatches pc nextPc lookupLabel allowExt d1 d2
        | .inc d1, .inc d2 => rmMatches pc nextPc lookupLabel allowExt d1 d2
        | .dec d1, .dec d2 => rmMatches pc nextPc lookupLabel allowExt d1 d2
        | .mul s1, .mul s2 => rmMatches pc nextPc lookupLabel allowExt s1 s2
        | .div s1, .div s2 => rmMatches pc nextPc lookupLabel allowExt s1 s2
        | .xchg d1 s1, .xchg d2 s2 => rmMatches pc nextPc lookupLabel allowExt d1 d2 && s1 == s2
        | .lock o1 a1, .lock o2 a2 => o1 == o2 && addrMatches pc nextPc lookupLabel allowExt a1 a2
        | .tzcnt d1 s1, .tzcnt d2 s2 => d1 == d2 && rmMatches pc nextPc lookupLabel allowExt s1 s2
        | .lzcnt d1 s1, .lzcnt d2 s2 => d1 == d2 && rmMatches pc nextPc lookupLabel allowExt s1 s2
        | .popcnt d1 s1, .popcnt d2 s2 => d1 == d2 && rmMatches pc nextPc lookupLabel allowExt s1 s2
        | .bsr d1 s1, .bsr d2 s2 => d1 == d2 && rmMatches pc nextPc lookupLabel allowExt s1 s2
        | .andn d1 s1 t1, .andn d2 s2 t2 => d1 == d2 && s1 == s2 && rmMatches pc nextPc lookupLabel allowExt t1 t2
        | .pdep d1 s1 t1, .pdep d2 s2 t2 => d1 == d2 && s1 == s2 && rmMatches pc nextPc lookupLabel allowExt t1 t2
        | .mulx d1 s1 t1, .mulx d2 s2 t2 => d1 == d2 && s1 == s2 && rmMatches pc nextPc lookupLabel allowExt t1 t2
        | .blsr d1 s1, .blsr d2 s2 => d1 == d2 && rmMatches pc nextPc lookupLabel allowExt s1 s2
        | .bzhi d1 s1 t1, .bzhi d2 s2 t2 => d1 == d2 && rmMatches pc nextPc lookupLabel allowExt s1 s2 && t1 == t2
        | .shlx d1 s1 t1, .shlx d2 s2 t2 => d1 == d2 && rmMatches pc nextPc lookupLabel allowExt s1 s2 && t1 == t2
        | .shrx d1 s1 t1, .shrx d2 s2 t2 => d1 == d2 && rmMatches pc nextPc lookupLabel allowExt s1 s2 && t1 == t2
        | .rorx d1 s1 i1, .rorx d2 s2 i2 =>
          d1 == d2 && rmMatches pc nextPc lookupLabel allowExt s1 s2 &&
            constMatches .W8 pc nextPc lookupLabel allowExt i1 i2
        | .imul1 s1, .imul1 s2 => rmMatches pc nextPc lookupLabel allowExt s1 s2
        | .imul od1 s1 t1, .imul od2 s2 t2 =>
          (match od1, od2 with
            | none, none => true
            | some x1, some x2 => rmMatches pc nextPc lookupLabel allowExt x1 x2
            | _, _ => false) &&
          rmMatches pc nextPc lookupLabel allowExt s1 s2 &&
          opMatches pc nextPc lookupLabel allowExt t1 t2
        | .shl d1 c1, .shl d2 c2 => rmMatches pc nextPc lookupLabel allowExt d1 d2 && shiftMatches pc nextPc lookupLabel allowExt c1 c2
        | .shr d1 c1, .shr d2 c2 => rmMatches pc nextPc lookupLabel allowExt d1 d2 && shiftMatches pc nextPc lookupLabel allowExt c1 c2
        | .sar d1 c1, .sar d2 c2 => rmMatches pc nextPc lookupLabel allowExt d1 d2 && shiftMatches pc nextPc lookupLabel allowExt c1 c2
        | .rol d1 c1, .rol d2 c2 => rmMatches pc nextPc lookupLabel allowExt d1 d2 && shiftMatches pc nextPc lookupLabel allowExt c1 c2
        | .ror d1 c1, .ror d2 c2 => rmMatches pc nextPc lookupLabel allowExt d1 d2 && shiftMatches pc nextPc lookupLabel allowExt c1 c2
        | .shld d1 s1 c1, .shld d2 s2 c2 => rmMatches pc nextPc lookupLabel allowExt d1 d2 && s1 == s2 && shiftMatches pc nextPc lookupLabel allowExt c1 c2
        | .shrd d1 s1 c1, .shrd d2 s2 c2 => rmMatches pc nextPc lookupLabel allowExt d1 d2 && s1 == s2 && shiftMatches pc nextPc lookupLabel allowExt c1 c2
        | .bswap d1, .bswap d2 => d1 == d2
        | .bt (.reg b1) o1, .bt (.reg b2) o2 =>
          b1 == b2 && match o1, o2 with
            | .regOrMem (.reg r1), .regOrMem (.reg r2) => r1 == r2
            | .imm e1, .imm e2 => constMatches .W8 pc nextPc lookupLabel allowExt e1 e2
            | _, _ => false
        | .bts (.reg b1) o1, .bts (.reg b2) o2 =>
          b1 == b2 && match o1, o2 with
            | .regOrMem (.reg r1), .regOrMem (.reg r2) => r1 == r2
            | .imm e1, .imm e2 => constMatches .W8 pc nextPc lookupLabel allowExt e1 e2
            | _, _ => false
        | .jcc c1 lbl1, .jcc c2 targetHex2 =>
          c1 == c2 && match lookupLabel lbl1 with
            | some a => hexNat a == targetHex2
            | none => allowExt lbl1
        | .jmp t1, .jmp t2 => targetMatches pc nextPc lookupLabel allowExt t1 t2
        | .call t1, .call t2 => targetMatches pc nextPc lookupLabel allowExt t1 t2
        | .ret, .ret => true
        | .nop, .nop => true
        | _, _ => false
      else false
    | .avx aw1 w1 op1, .avx aw2 w2 op2 =>
      aw1 == aw2 &&
      if h : w1 = w2 then avxOpMatches pc nextPc lookupLabel allowExt (h ▸ op1) op2 else false
    | _, _ => false

/-- Pass 1 over a linked x86-64 function slice: decode instruction boundaries to compute the exact
per-instruction byte-size list (`List Nat`) and all internal label addresses (`List (Label × Nat)`).
This pass does not resolve symbolic targets yet; Pass 2 (`matchX64Program`) checks every decoded
instruction and target against the complete cross-section label and GOT tables. -/
def scanX64Layout (bytes : ByteArray) (vaddr : Nat) (prog : Program) :
    Except String (List Nat × List (Label × Nat)) := do
  let rec go (off : Nat) (sizesRev : List Nat) (labelsRev : List (Label × Nat)) :
      Program → Except String (List Nat × List (Label × Nat))
    | [] =>
      if off == bytes.size then pure (sizesRev.reverse, labelsRev.reverse)
      else throw s!"x86-64 trailing bytes at {hexNat (vaddr + off)} ({bytes.size - off} remaining)"
    | .label l :: ds => go off sizesRev ((l, vaddr + off) :: labelsRev) ds
    | .align align (some 0x90) :: ds => do
      if align == 0 then throw "zero alignment"
      let curPc := vaddr + off
      let padLen := (align - (curPc % align)) % align
      -- The ingestion drops the alignments that pad zero bytes; one that pads zero bytes here is a
      -- stale ingestion.
      if padLen == 0 then
        throw s!"zero-length alignment at {hexNat curPc} (align {align})"
      if !checkNopPadding bytes off padLen then
        throw s!"invalid NOP padding for .align {align} at {hexNat curPc} ({padLen} bytes)"
      go (off + padLen) (padLen :: sizesRev) labelsRev ds
    | .instr _ :: ds => do
      let (_, len) ← decodeX64Instr bytes off (vaddr + off)
      if len == 0 then throw s!"zero-length decoded x86-64 instruction at {hexNat (vaddr + off)}"
      go (off + len) (len :: sizesRev) labelsRev ds
    | _ :: _ => throw s!"unexpected data directive in x86-64 code section at {hexNat (vaddr + off)}"
  go 0 [] [] prog

/-- Pass 2 over a linked x86-64 function slice: decode every instruction and verify exact 1-to-1
correspondence with `prog` under complete label and GOT slot tables, returning the verified
per-instruction byte-size list. -/
def matchX64Program (bytes : ByteArray) (vaddr : Nat) (prog : Program)
    (lookupLabel : Label → Option Nat)
    (allowExt : Label → Bool := fun _ => false) : Except String (List Nat) := do
  let rec go (off idx : Nat) (sizesRev : List Nat) : Program → Except String (List Nat)
    | [] =>
      if off == bytes.size then pure sizesRev.reverse
      else throw s!"x86-64 trailing bytes at {hexNat (vaddr + off)}"
    | .label _ :: ds => go off (idx + 1) sizesRev ds
    | .align align (some 0x90) :: ds => do
      if align == 0 then throw "zero alignment"
      let curPc := vaddr + off
      let padLen := (align - (curPc % align)) % align
      if padLen == 0 || !checkNopPadding bytes off padLen then
        throw s!"invalid NOP padding for .align {align} at {hexNat curPc} (directive #{idx})"
      go (off + padLen) (idx + 1) (padLen :: sizesRev) ds
    | .instr expected :: ds => do
      let (decoded, len) ← decodeX64Instr bytes off (vaddr + off)
      if len == 0 then throw s!"zero-length x86-64 instruction at {hexNat (vaddr + off)}"
      if !x64InstrMatches expected decoded (vaddr + off) (vaddr + off + len) lookupLabel allowExt then
        throw s!"x86-64 instruction mismatch at {hexNat (vaddr + off)} (directive #{idx}, len={len})"
      go (off + len) (idx + 1) (len :: sizesRev) ds
    | _ :: _ => throw s!"unexpected data directive in x86-64 code section at {hexNat (vaddr + off)}"
  go 0 0 [] prog

end

end NativeRustc.Binary.X64

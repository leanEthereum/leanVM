module

public import Kraken.X64.Syntax
public import Bridge.Elf.Binary.Elf64

/-!
# Pure, total x86-64 variable-length instruction decoder for Kraken

Decodes raw linked x86-64 machine-code bytes directly into Kraken's `Instr` AST
(`Kraken.X64.Syntax`) without `clang`, `objdump`, or `.s` text parsing:

- Covers every scalar general-purpose instruction used across `sphincs_verify`,
  `sphincs_verify_bool`, `sphincs_verify_checked`, `memcpy`, `memset`, `keccak_f`,
  `Hasher::update`, and `Hasher::finalize`, plus multi-byte alignment NOPs (`0x90`,
  `0x66 0x90`, `0x0F 0x1F`, `0x66 [0x2E] 0x0F 0x1F`).
- Explicitly rejects VEX/EVEX/SSE/AVX/x87/address-size-override (`0x67`)/unknown encodings.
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

/-- Decode a single x86-64 scalar instruction at `(bs, off)` with virtual address `pc`.
Returns `(decodedInstr, byteLen)`. Rejects VEX/EVEX/SSE/AVX/x87/`addr32` (`0x67`)/unknown opcodes. Only the string moves allow `0xF3`, and only the documented NOP, 16-bit store and compare forms allow `0x66`. -/
def decodeX64Instr (bs : ByteArray) (off pc : Nat) : Except String (Instr × Nat) := do
  let err {α : Type} (msg : String) : Except String α :=
    throw s!"x86-64 decode error at {hexNat pc} (off {off}): {msg}"
  let some firstByte := readU8 bs off | err "unexpected EOF"

  -- Canonical NOP forms first (including 0x66/0x2E-prefixed multi-byte NOPs)
  if let some nopLen := tryDecodeNop bs off then
    return (.regular .W64 .W64 (.nop nopLen), nopLen)

  -- The operand-size-prefixed forms rustc emits for 16-bit stores and compares.
  if firstByte.toNat == 0x66 then
    let (rex, pos0) := parseRex bs (off + 1)
    let some op16 := readU8 bs pos0 | err "truncated opcode after 0x66"
    if op16 != 0x89 && op16 != 0xC7 && op16 != 0x39 && op16 != 0x3B && op16 != 0x83 then
      err s!"disallowed prefix byte {hexNat 0x66}"
    if rex.w then err "REX.W with the 0x66 prefix"
    let m ← decodeModRM .W16 rex bs (pos0 + 1)
    if op16 == 0x83 then
      if (m.regField &&& 7) != 7 then err s!"unsupported 83 /{(m.regField &&& 7)} with 0x66"
      let (imm, next) ← readS8 bs m.nextOff
      return (.regular .W64 .W16 (.cmp m.rm (.imm (.int64 imm))), next - off)
    if op16 == 0x39 || op16 == 0x3B then
      let some r := decodeReg .W16 rex.present m.regField | err "invalid cmp16 register"
      let cmp := if op16 == 0x39 then .cmp m.rm (.reg r) else .cmp (.reg r) (.regOrMem m.rm)
      return (.regular .W64 .W16 cmp, m.nextOff - off)
    let .mem _ := m.rm | err "register destination of the 16-bit mov"
    if op16 == 0x89 then
      let some src := decodeReg .W16 rex.present m.regField | err "invalid mov16 src"
      return (.regular .W64 .W16 (.mov m.rm (.reg src)), m.nextOff - off)
    else
      if (m.regField &&& 7) != 0 then err s!"unsupported C7 /{(m.regField &&& 7)} with 0x66"
      let some imm := readU16LE bs m.nextOff | err "truncated imm16"
      let n := imm.toNat
      let v : Int64 := if n ≥ 0x8000 then Int64.ofInt ((n : Int) - 0x10000) else Int64.ofNat n
      return (.regular .W64 .W16 (.mov m.rm (.imm (.int64 v))), m.nextOff + 2 - off)

  -- The `rep` string moves: REP (0xF3), an optional REX, then MOVSB (0xA4) or MOVSL/MOVSQ (0xA5)
  if firstByte.toNat == 0xF3 then
    let (rex, pos0) := parseRex bs (off + 1)
    let some op := readU8 bs pos0 | err "truncated opcode after 0xF3"
    if op != 0xA4 && op != 0xA5 then err s!"disallowed prefix byte {hexNat 0xF3}"
    let w : Width := if op == 0xA4 then .W8 else if rex.w then .W64 else .W32
    return (.regular .W64 w (.movs true), pos0 + 1 - off)

  -- Reject legacy prefixes we never allow in proved code (0x67 addr32, segment overrides, LOCK, REP but for the string moves, 0x66 non-NOP)
  let fb := firstByte.toNat
  if fb == 0x67 || fb == 0x66 || fb == 0xF0 || fb == 0xF2 || fb == 0xF3 ||
     fb == 0x26 || fb == 0x2E || fb == 0x36 || fb == 0x3E || fb == 0x64 || fb == 0x65 then
    err s!"disallowed prefix byte {hexNat fb}"
  -- Explicitly reject VEX (0xC4, 0xC5) and EVEX (0x62)
  if fb == 0xC4 || fb == 0xC5 || fb == 0x62 then
    err s!"VEX/EVEX SIMD prefix {hexNat fb} rejected"

  let (rex, pos0) := parseRex bs off
  let opW : Width := if rex.w then .W64 else .W32
  let some opByte := readU8 bs pos0 | err "truncated opcode after REX"
  let op := opByte.toNat
  let pos1 := pos0 + 1

  -- Two-byte 0x0F escape
  if op == 0x0F then
    let some op2Byte := readU8 bs pos1 | err "truncated 0x0F second opcode byte"
    let op2 := op2Byte.toNat
    let pos2 := pos1 + 1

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
          return (.regular .W64 opW (.bt baseReg (.reg bitReg)), m.nextOff - off)
        else
          return (.regular .W64 opW (.bts baseReg (.reg bitReg)), m.nextOff - off)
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
    let (imm, pos2) ← if op == 0x81 then readS32 bs m.nextOff else readS8 bs m.nextOff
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
    let (imm, pos2) ← if rex.w then readS64 bs pos1 else readS32 bs pos1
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
    let (imm, pos2) ← if op == 0xC6 then readS8 bs m.nextOff else readS32 bs m.nextOff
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

  -- Group 3 (0xF6 W8, 0xF7 W32/W64): /0 test imm, /2 not, /3 neg, /4 mul, /5 imul1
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

/-- Evaluate a Kraken x86-64 `ConstExpr` using label addresses, GOT slot addresses, and instruction span. -/
def evalX64Const (pc nextPc : Nat) (lookupLabel lookupGot : Label → Option Nat) : ConstExpr → Option Int64
  | .label l => (lookupLabel l).map Int64.ofNat
  | .gotSlot l => (lookupGot l).map Int64.ofNat
  | .int64 i => some i
  | .before_current_instruction => some (Int64.ofNat pc)
  | .after_current_instruction => some (Int64.ofNat nextPc)
  | .add a b => do pure ((← evalX64Const pc nextPc lookupLabel lookupGot a) + (← evalX64Const pc nextPc lookupLabel lookupGot b))
  | .sub a b => do pure ((← evalX64Const pc nextPc lookupLabel lookupGot a) - (← evalX64Const pc nextPc lookupLabel lookupGot b))

/-- True iff every `.label l` inside `e` satisfies `allowExt l` and `e` contains no `.gotSlot`. -/
def x64ConstIsExternal (allowExt : Label → Bool) : ConstExpr → Bool
  | .label l => allowExt l
  | .gotSlot _ => false
  | .int64 _ | .before_current_instruction | .after_current_instruction => true
  | .add a b | .sub a b => x64ConstIsExternal allowExt a && x64ConstIsExternal allowExt b

/-- Compare two `ConstExpr`s for width-`w` value equality under concrete `pc`/`nextPc` and tables. -/
def constMatches (w : Width) (pc nextPc : Nat) (lookupLabel lookupGot : Label → Option Nat)
    (allowExt : Label → Bool) (e1 e2 : ConstExpr) : Bool :=
  match evalX64Const pc nextPc lookupLabel lookupGot e1, evalX64Const pc nextPc lookupLabel lookupGot e2 with
  | some v1, some v2 =>
    match w with
    | .W8  => v1.toBitVec.setWidth 8 == v2.toBitVec.setWidth 8
    | .W16 => v1.toBitVec.setWidth 16 == v2.toBitVec.setWidth 16
    | .W32 => v1.toBitVec.setWidth 32 == v2.toBitVec.setWidth 32
    | .W64 => v1 == v2
  | none, some _ => x64ConstIsExternal allowExt e1
  | _, _ => false

/-- Check whether two x86-64 `AddrExpr`s match (handling RIP-relative displacements against labels/GOT). -/
def addrMatches (pc nextPc : Nat) (lookupLabel lookupGot : Label → Option Nat)
    (allowExt : Label → Bool) (a1 a2 : AddrExpr) : Bool :=
  a1.base == a2.base && a1.idx == a2.idx &&
  constMatches .W64 pc nextPc lookupLabel lookupGot allowExt a1.disp a2.disp

/-- Check whether two `RegOrMem w` operands match. -/
def rmMatches {w : Width} (pc nextPc : Nat) (lookupLabel lookupGot : Label → Option Nat)
    (allowExt : Label → Bool) (x1 x2 : RegOrMem w) : Bool :=
  match x1, x2 with
  | .reg r1, .reg r2 => r1 == r2
  | .mem a1, .mem a2 => addrMatches pc nextPc lookupLabel lookupGot allowExt a1 a2
  | _, _ => false

/-- Check whether two `Operand w` values match. -/
def opMatches {w : Width} (pc nextPc : Nat) (lookupLabel lookupGot : Label → Option Nat)
    (allowExt : Label → Bool) (x1 x2 : Operand w) : Bool :=
  match x1, x2 with
  | .regOrMem a1, .regOrMem a2 => rmMatches pc nextPc lookupLabel lookupGot allowExt a1 a2
  | .imm e1, .imm e2 => constMatches w pc nextPc lookupLabel lookupGot allowExt e1 e2
  | _, _ => false

/-- Check whether two `ShiftCountExpr`s match. -/
def shiftMatches (pc nextPc : Nat) (lookupLabel lookupGot : Label → Option Nat)
    (allowExt : Label → Bool) (c1 c2 : ShiftCountExpr) : Bool :=
  match c1, c2 with
  | .cl, .cl => true
  | .imm8 e1, .imm8 e2 => constMatches .W8 pc nextPc lookupLabel lookupGot allowExt e1 e2
  | _, _ => false

/-- Check whether two `RelRegOrMem` branch/call targets match. Notice that `.mem` ONLY matches `.mem`
(never `.rel`), which guarantees that `callq *sym@GOTPCREL(%rip)` cannot match a relaxed direct `call`. -/
def targetMatches (pc nextPc : Nat) (lookupLabel lookupGot : Label → Option Nat)
    (allowExt : Label → Bool) (t1 t2 : RelRegOrMem) : Bool :=
  match t1, t2 with
  | .rel e1, .rel (.int64 target2) =>
    let inner := match e1 with
      | .sub inner .after_current_instruction => inner
      | other => other
    match evalX64Const pc nextPc lookupLabel lookupGot inner with
    | some v1 => v1 == target2
    | none => x64ConstIsExternal allowExt inner
  | .reg r1, .reg r2 => r1 == r2
  | .mem a1, .mem a2 => addrMatches pc nextPc lookupLabel lookupGot allowExt a1 a2
  | _, _ => false

/-- Check whether a decoded x86-64 `Instr` matches an expected Kraken `Instr` at `[pc, nextPc)`. -/
def x64InstrMatches (expected decoded : Instr) (pc nextPc : Nat)
    (lookupLabel lookupGot : Label → Option Nat)
    (allowExt : Label → Bool := fun _ => false) : Bool :=
  if expected == decoded then true
  else
    match expected, decoded with
    | .regular aw1 w1 op1, .regular aw2 w2 op2 =>
      if aw1 != aw2 then false
      else if h : w1 = w2 then
        let op1' : Operation w2 := h ▸ op1
        match op1', op2 with
        | .mov d1 s1, .mov d2 s2 => rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2 && opMatches pc nextPc lookupLabel lookupGot allowExt s1 s2
        | .movzx (w' := u1) d1 s1, .movzx (w' := u2) d2 s2 =>
          if hu : u1 = u2 then
            rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2 && rmMatches pc nextPc lookupLabel lookupGot allowExt (hu ▸ s1) s2
          else false
        | .movsx (w' := u1) d1 s1, .movsx (w' := u2) d2 s2 =>
          if hu : u1 = u2 then
            rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2 && rmMatches pc nextPc lookupLabel lookupGot allowExt (hu ▸ s1) s2
          else false
        | .push s1, .push s2 => opMatches pc nextPc lookupLabel lookupGot allowExt s1 s2
        | .pop d1, .pop d2 => rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2
        | .setcc c1 d1, .setcc c2 d2 => c1 == c2 && rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2
        | .cmovcc c1 d1 s1, .cmovcc c2 d2 s2 => c1 == c2 && d1 == d2 && rmMatches pc nextPc lookupLabel lookupGot allowExt s1 s2
        | .lea d1 a1, .lea d2 a2 => d1 == d2 && addrMatches pc nextPc lookupLabel lookupGot allowExt a1 a2
        | .add d1 s1, .add d2 s2 => rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2 && opMatches pc nextPc lookupLabel lookupGot allowExt s1 s2
        | .adc d1 s1, .adc d2 s2 => rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2 && opMatches pc nextPc lookupLabel lookupGot allowExt s1 s2
        | .sub d1 s1, .sub d2 s2 => rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2 && opMatches pc nextPc lookupLabel lookupGot allowExt s1 s2
        | .sbb d1 s1, .sbb d2 s2 => rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2 && opMatches pc nextPc lookupLabel lookupGot allowExt s1 s2
        | .cmp a1 b1, .cmp a2 b2 => rmMatches pc nextPc lookupLabel lookupGot allowExt a1 a2 && opMatches pc nextPc lookupLabel lookupGot allowExt b1 b2
        | .test a1 b1, .test a2 b2 => rmMatches pc nextPc lookupLabel lookupGot allowExt a1 a2 && opMatches pc nextPc lookupLabel lookupGot allowExt b1 b2
        | .and d1 s1, .and d2 s2 => rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2 && opMatches pc nextPc lookupLabel lookupGot allowExt s1 s2
        | .or d1 s1, .or d2 s2 => rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2 && opMatches pc nextPc lookupLabel lookupGot allowExt s1 s2
        | .xor d1 s1, .xor d2 s2 => rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2 && opMatches pc nextPc lookupLabel lookupGot allowExt s1 s2
        | .not d1, .not d2 => rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2
        | .neg d1, .neg d2 => rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2
        | .inc d1, .inc d2 => rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2
        | .dec d1, .dec d2 => rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2
        | .mul s1, .mul s2 => rmMatches pc nextPc lookupLabel lookupGot allowExt s1 s2
        | .imul1 s1, .imul1 s2 => rmMatches pc nextPc lookupLabel lookupGot allowExt s1 s2
        | .imul od1 s1 t1, .imul od2 s2 t2 =>
          (match od1, od2 with
            | none, none => true
            | some x1, some x2 => rmMatches pc nextPc lookupLabel lookupGot allowExt x1 x2
            | _, _ => false) &&
          rmMatches pc nextPc lookupLabel lookupGot allowExt s1 s2 &&
          opMatches pc nextPc lookupLabel lookupGot allowExt t1 t2
        | .shl d1 c1, .shl d2 c2 => rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2 && shiftMatches pc nextPc lookupLabel lookupGot allowExt c1 c2
        | .shr d1 c1, .shr d2 c2 => rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2 && shiftMatches pc nextPc lookupLabel lookupGot allowExt c1 c2
        | .sar d1 c1, .sar d2 c2 => rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2 && shiftMatches pc nextPc lookupLabel lookupGot allowExt c1 c2
        | .rol d1 c1, .rol d2 c2 => rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2 && shiftMatches pc nextPc lookupLabel lookupGot allowExt c1 c2
        | .ror d1 c1, .ror d2 c2 => rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2 && shiftMatches pc nextPc lookupLabel lookupGot allowExt c1 c2
        | .shld d1 s1 c1, .shld d2 s2 c2 => rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2 && s1 == s2 && shiftMatches pc nextPc lookupLabel lookupGot allowExt c1 c2
        | .shrd d1 s1 c1, .shrd d2 s2 c2 => rmMatches pc nextPc lookupLabel lookupGot allowExt d1 d2 && s1 == s2 && shiftMatches pc nextPc lookupLabel lookupGot allowExt c1 c2
        | .bswap d1, .bswap d2 => d1 == d2
        | .bt b1 o1, .bt b2 o2 =>
          b1 == b2 && match o1, o2 with
            | .reg r1, .reg r2 => r1 == r2
            | .imm e1, .imm e2 => constMatches .W8 pc nextPc lookupLabel lookupGot allowExt e1 e2
            | _, _ => false
        | .bts b1 o1, .bts b2 o2 =>
          b1 == b2 && match o1, o2 with
            | .reg r1, .reg r2 => r1 == r2
            | .imm e1, .imm e2 => constMatches .W8 pc nextPc lookupLabel lookupGot allowExt e1 e2
            | _, _ => false
        | .jcc c1 lbl1, .jcc c2 targetHex2 =>
          c1 == c2 && match lookupLabel lbl1 with
            | some a => hexNat a == targetHex2
            | none => allowExt lbl1
        | .jmp t1, .jmp t2 => targetMatches pc nextPc lookupLabel lookupGot allowExt t1 t2
        | .call t1, .call t2 => targetMatches pc nextPc lookupLabel lookupGot allowExt t1 t2
        | .ret, .ret => true
        | .nop n1, .nop n2 => n1 == n2
        | _, _ => false
      else false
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
    | .instr (.regular _ _ (.nopalign align _)) :: ds => do
      if align == 0 then throw "zero nopalign alignment"
      let curPc := vaddr + off
      let padLen := (align - (curPc % align)) % align
      -- `SectionLayout.instrSize_pos` requires every `.instr` directive to have size >= 1;
      -- rejecting `padLen == 0` prevents silent address desynchronization in `x64CodeSectionLayout`.
      if padLen == 0 then
        throw s!"zero-length nopalign at {hexNat curPc} (align {align}); SectionLayout requires size > 0"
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
    (lookupLabel lookupGot : Label → Option Nat)
    (allowExt : Label → Bool := fun _ => false) : Except String (List Nat) := do
  let rec go (off idx : Nat) (sizesRev : List Nat) : Program → Except String (List Nat)
    | [] =>
      if off == bytes.size then pure sizesRev.reverse
      else throw s!"x86-64 trailing bytes at {hexNat (vaddr + off)}"
    | .label _ :: ds => go off (idx + 1) sizesRev ds
    | .instr (.regular _ _ (.nopalign align _)) :: ds => do
      if align == 0 then throw "zero nopalign alignment"
      let curPc := vaddr + off
      let padLen := (align - (curPc % align)) % align
      if padLen == 0 || !checkNopPadding bytes off padLen then
        throw s!"invalid NOP padding for .align {align} at {hexNat curPc} (directive #{idx})"
      go (off + padLen) (idx + 1) (padLen :: sizesRev) ds
    | .instr expected :: ds => do
      let (decoded, len) ← decodeX64Instr bytes off (vaddr + off)
      if len == 0 then throw s!"zero-length x86-64 instruction at {hexNat (vaddr + off)}"
      if !x64InstrMatches expected decoded (vaddr + off) (vaddr + off + len) lookupLabel lookupGot allowExt then
        throw s!"x86-64 instruction mismatch at {hexNat (vaddr + off)} (directive #{idx}, len={len})"
      go (off + len) (idx + 1) (len :: sizesRev) ds
    | _ :: _ => throw s!"unexpected data directive in x86-64 code section at {hexNat (vaddr + off)}"
  go 0 0 [] prog

end

end NativeRustc.Binary.X64

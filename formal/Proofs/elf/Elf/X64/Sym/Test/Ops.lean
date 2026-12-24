module

public import Elf.X64.Sym

open Kraken.X64 (Operation)

/-!
# Vector moves, shuffles and shifts through the x86-64 symbolic executor

`VMOVSD` between registers and with memory; the qword unpacks and `VMOVLHPS`; `VPERM2I128`,
`VPERM2F128`, `VINSERTF128`; `VBLENDPS`; `VPBROADCASTW`; `VPSLLW`; `VPCMPEQD`; `SFENCE`. On
literal vectors, the lanes the executor computes are those Intel's manual gives (computed apart
from the executor). The soundness theorems' axioms.
-/

namespace NativeRustcX64.Sym.Test.Ops

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

/-- info: 'NativeRustcX64.Sym.stepAvx_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stepAvx_ok

/-- info: 'NativeRustcX64.Sym.stepOp_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms stepOp_ok

/-- A vector instruction of 64-bit addresses. -/
abbrev vins {w : AvxWidth} (op : AvxOperation w) : Directive := .instr (.avx .W64 w op)

/-- `off(%rdi)`. -/
abbrev at_ (off : Int64) : AddrExpr := ⟨some (.reg .rdi), none, .int64 off⟩

/-- `%ymmN`. -/
abbrev Y (r : RegMm) : AvxRegOrMem .W256 := .avx (.ymm r)

/-- `%xmmN`. -/
abbrev X (r : RegMm) : AvxRegOrMem .W128 := .avx (.xmm r)

/-- A shift count by an immediate. -/
abbrev imm (k : Int64) : AvxShiftCount := .imm8 (.int64 k)

/-- `SFENCE`. -/
def sfence : Directive := .instr (.regular .W64 .W64 (.fence .s))

/-- YMM0, YMM1 and YMM2 as literal lanes: YMM2 equals YMM0 in dwords 0, 3, 4 and 7. -/
def startLit : SState :=
  (((init [] []).setVReg .mm0 [.lit 0x0123456789abcdef, .lit 0xfedcba9876543210,
      .lit 0x0f1e2d3c4b5a6978, .lit 0x8877665544332211]).setVReg .mm1
    [.lit 0x1111111122222222, .lit 0x3333333344444444, .lit 0x5555555566666666,
      .lit 0x7777777788888888]).setVReg .mm2
    [.lit 0x0122456689abcdef, .lit 0xfedcba9876553211, .lit 0x0f1f2d3d4b5a6978,
      .lit 0x8877665544322210]

def blkLit : List Directive := [
  vins (.vunpcklp .W64 (Y .mm4) (Y .mm0) (Y .mm1)),
  vins (.vunpckhp .W64 (Y .mm5) (Y .mm0) (Y .mm1)),
  vins (w := .W128) (.vmovlhps (X .mm6) (X .mm0) (X .mm1)),
  vins (w := .W256) (.vperm2i128 (Y .mm7) (Y .mm0) (Y .mm1) (.int64 0x21)),
  vins (w := .W256) (.vperm2i128 (Y .mm8) (Y .mm0) (Y .mm1) (.int64 0x38)),
  vins (w := .W256) (.vperm2f128 (Y .mm9) (Y .mm0) (Y .mm1) (.int64 0x30)),
  vins (.vinsertf128 (Y .mm10) (Y .mm0) (X .mm1) (.int64 1)),
  vins (.vblendp .W32 (Y .mm11) (Y .mm0) (Y .mm1) (.int64 0xA5)),
  vins (.vpbroadcast .W16 (Y .mm12) (X .mm1)),
  vins (.vpsll .W16 (Y .mm13) (Y .mm0) (imm 5)),
  vins (.vpcmpeq .W32 (Y .mm14) (Y .mm0) (Y .mm2)),
  vins (.vmovsMerge .W64 (.xmm .mm15) (.xmm .mm0) (.xmm .mm1)),
  sfence]

sym_block blkLit_exec := exec blkLit startLit

/-- The unpacks of qwords: the low qword of each 128-bit block of `a`, then of `b`; then the high. -/
example : (exec blkLit startLit).map (fun r => (r.1.vreg .mm4, r.1.vreg .mm5, r.1.vreg .mm6)) =
    some (some [.lit 0x0123456789abcdef, .lit 0x1111111122222222, .lit 0x0f1e2d3c4b5a6978,
        .lit 0x5555555566666666],
      some [.lit 0xfedcba9876543210, .lit 0x3333333344444444, .lit 0x8877665544332211,
        .lit 0x7777777788888888],
      some [.lit 0x0123456789abcdef, .lit 0x1111111122222222]) := by
  rw [blkLit_exec]
  rfl

/-- The 128-bit permutations (the high half of `a` then the low of `b`; zero then the high half of
`b`; the low of `a` then the high of `b`), and the insert at 1. -/
example : (exec blkLit startLit).map
    (fun r => (r.1.vreg .mm7, r.1.vreg .mm8, r.1.vreg .mm9, r.1.vreg .mm10)) =
    some (some [.lit 0x0f1e2d3c4b5a6978, .lit 0x8877665544332211, .lit 0x1111111122222222,
        .lit 0x3333333344444444],
      some [.lit 0, .lit 0, .lit 0x5555555566666666, .lit 0x7777777788888888],
      some [.lit 0x0123456789abcdef, .lit 0xfedcba9876543210, .lit 0x5555555566666666,
        .lit 0x7777777788888888],
      some [.lit 0x0123456789abcdef, .lit 0xfedcba9876543210, .lit 0x1111111122222222,
        .lit 0x3333333344444444]) := by
  rw [blkLit_exec]
  rfl

/-- The dword blend by `0xA5`, the word broadcast, the word shift by 5, the dword comparison and
the move between registers. -/
example : (exec blkLit startLit).map
    (fun r => (r.1.vreg .mm11, r.1.vreg .mm12, r.1.vreg .mm13, r.1.vreg .mm14, r.1.vreg .mm15)) =
    some (some [.lit 0x0123456722222222, .lit 0xfedcba9844444444, .lit 0x555555554b5a6978,
        .lit 0x7777777744332211],
      some [.lit 0x2222222222222222, .lit 0x2222222222222222, .lit 0x2222222222222222,
        .lit 0x2222222222222222],
      some [.lit 0x2460ace03560bde0, .lit 0xdb805300ca804200, .lit 0xe3c0a7806b402f00,
        .lit 0x0ee0caa086604220],
      some [.lit 0xffffffff, .lit 0xffffffff00000000, .lit 0xffffffff, .lit 0xffffffff00000000],
      some [.lit 0x1111111122222222, .lit 0xfedcba9876543210]) := by
  rw [blkLit_exec]
  rfl

/-- A word shift by 16 or more clears every lane. -/
example : (exec [vins (.vpsll .W16 (Y .mm4) (Y .mm0) (imm 16))] startLit).map
    (fun r => r.1.vreg .mm4) = some (some [.lit 0, .lit 0, .lit 0, .lit 0]) := by
  rfl

/-- A fence changes nothing. -/
example : (exec [sfence] startLit).map (fun r => r.1.vreg .mm0) = some (startLit.vreg .mm0) := by
  rfl

/-- RDI at a 64-byte region: `VMOVSD` loads a qword and clears the lane above, a store writes the
low qword of a register, and `VPBROADCASTW` of 2 bytes of memory is followed. -/
def blkMem : List Directive := [
  vins (.vmovsLoad .W64 (.xmm .mm0) (at_ 0)),
  vins (.vmovsLoad .W64 (.xmm .mm1) (at_ 8)),
  vins (.vmovsMerge .W64 (.xmm .mm2) (.xmm .mm0) (.xmm .mm1)),
  vins (.vmovsStore .W64 (at_ 32) (.xmm .mm2)),
  vins (.vmovlpsStore (at_ 40) (.xmm .mm2)),
  vins (.vpbroadcast .W16 (Y .mm3) (.mem (at_ 16)))]

def startMem : SState := init [64] [(.rdi, .ptr 0 0)]

sym_block blkMem_exec := exec blkMem startMem

example : (exec blkMem startMem).map (fun r =>
    (r.1.vreg .mm0, r.1.vreg .mm1, r.1.vreg .mm2, loadSym r.1.mem 0 32 8)) =
    some (some [.load 0 0 8], some [.load 0 8 8], some [.load 0 8 8, .lit 0], .load 0 8 8) := by
  rw [blkMem_exec]
  rfl

example : (exec blkMem startMem).map (fun r => (r.1.vreg .mm3).map (·.length)) = some (some 4) := by
  rw [blkMem_exec]
  rfl

/-! ## `PDEP`, `PEXT` and `VPSHUFB` by any mask -/

/-- `PDEP`/`PEXT %rcx, %rbx, %rax` at width `w` (`rcx` the mask, `rbx` the source). -/
def bitsDir (w : Width) (pext : Bool) : Directive :=
  .instr (.regular .W64 w (if pext then .pext (.low .rax w) (.low .rbx w) (.reg (.low .rcx w))
    else .pdep (.low .rax w) (.low .rbx w) (.reg (.low .rcx w))))

/-- A start state with RBX and RCX literal. -/
def startBits (src mask : Nat) : SState :=
  (init [] [(.rbx, .lit src), (.rcx, .lit mask)])

/-- Deposit the low bits of the source at the set bits of the mask, in order; extract them back.
The values are an independent bit-by-bit computation. -/
example : ((exec [bitsDir .W64 false] (startBits 0x0123456789abcdef 0xf0f000ffff000f0f)).map
    (·.1.reg .rax)) = some (some (.lit 0x809000abcd000e0f)) := by
  rfl

example : ((exec [bitsDir .W64 true] (startBits 0x0123456789abcdef 0xf0f000ffff000f0f)).map
    (·.1.reg .rax)) = some (some (.lit 0x26789df)) := by
  rfl

/-- At width 32 the operands are the low 32 bits and the result is zero-extended. -/
example : ((exec [bitsDir .W32 false] (startBits 0x0123456789abcdef 0xabcd0000f0f000ff)).map
    (·.1.reg .rax)) = some (some (.lit 0xc0d000ef)) := by
  rfl

example : ((exec [bitsDir .W32 true] (startBits 0x0123456789abcdef 0xabcd0000f0f000ff)).map
    (·.1.reg .rax)) = some (some (.lit 0x8aef)) := by
  rfl

/-- The table's and the mask's 256 bits as lanes, bytes as `VPSHUFB` indexes them: the mask has
bytes with the top bit set (zero), with the top bit and a low nibble (`0x8f`, `0xff`, `0x90`), and
nibbles above 15 (`0x13`, `0x1f`, `0x40`, `0x7f`), over two 128-bit lanes. -/
def tabLanes : List Sym := [.lit 0x39501a7fee0eb782, .lit 0x6e067f34c27ef0be,
  .lit 0xe3472451c75d8fd0, .lit 0x55546e6b02004340]

def maskLanes : List Sym := [.lit 0xff1f13038f800f00, .lit 0x02017f4009080707,
  .lit 0x050000900c0d0e0f, .lit 0xf00201800b0a3020]

/-- The shuffle's lanes, from the symbolic byte formula, on literal lanes: each byte of the result
is the table byte in its own 128-bit lane that the mask byte's low nibble picks, zero where the
mask byte's top bit is set. Independent of the executor: computed byte by byte. -/
example : (mkLanes 4 (shufLaneSym tabLanes maskLanes)) =
    [.lit 0x006eeeee00006e82, .lit 0x0eb76e82f0be3939, .lit 0x24d0d0006b6e5455,
      .lit 0x005d8f000200d0d0] := by
  rfl

/-- The literal-mask path gives the same lanes. -/
example : shufLanes 4 tabLanes maskLanes = mkLanes 4 (shufLane tabLanes
    [0xff1f13038f800f00, 0x02017f4009080707, 0x050000900c0d0e0f, 0xf00201800b0a3020]) := by
  rfl

/-- A mask with an unknown lane is followed: the other lanes are exact, the unknown one a formula. -/
def startShuf : SState :=
  ((init [] []).setVReg .mm0 tabLanes).setVReg .mm1
    [.var 0, .lit 0x02017f4009080707, .lit 0x050000900c0d0e0f, .lit 0xf00201800b0a3020]

example : ((exec [vins (.vpshufb (Y .mm2) (Y .mm0) (Y .mm1))] startShuf).map
    (fun r => ((r.1.vreg .mm2).map (·.length), (r.1.vreg .mm2).map (·.getD 1 (.lit 0))))) =
    some (some 4, some (.lit 0x0eb76e82f0be3939)) := by
  rfl

/-! ## `VPEXTRQ` -/

/-- `vpextrq $imm, %xmm0, %rax`: lane `imm` modulo 2 of the source, to a register. -/
def pextrqDir (k : Int64) : Directive :=
  vins (w := .W128) (.vpextr .W64 (dw := .W64) (.reg (.low .rax .W64)) (.xmm .mm0) (.int64 k))

def startPextr : SState := (init [] []).setVReg .mm0 [.lit 0x0123456789abcdef, .lit 0xfedcba9876543210]

example : ((exec [pextrqDir 0] startPextr).map (·.1.reg .rax)) = some (some (.lit 0x0123456789abcdef)) := by
  rfl

example : ((exec [pextrqDir 1] startPextr).map (·.1.reg .rax)) = some (some (.lit 0xfedcba9876543210)) := by
  rfl

/-- Only the low bit of the immediate counts. -/
example : ((exec [pextrqDir 3] startPextr).map (·.1.reg .rax)) = some (some (.lit 0xfedcba9876543210)) := by
  rfl

/-- A lane past the register's list is zero. -/
example : ((exec [pextrqDir 1] ((init [] []).setVReg .mm0 [.lit 7])).map (·.1.reg .rax)) =
    some (some (.lit 0)) := by
  rfl

/-! ## `VPSLLVQ` and `BZHI` -/

def startVar : SState :=
  (((init [] []).setVReg .mm0 [.lit 1, .lit 0x8000000000000001, .lit 0xff, .lit 0x0123456789abcdef]).setVReg
    .mm1 [.lit 4, .lit 1, .lit 64, .lit 63]).setVReg .mm2
    [.lit 4, .lit 1, .lit 64, .lit 0x100000000000003f]

/-- Each lane shifted left by its own count; a count of 64 or more gives zero, and the count is the
whole lane (`0x100000000000003f`, not its low byte). -/
example : ((exec [vins (.vpsllv .W64 (Y .mm3) (Y .mm0) (Y .mm1))] startVar).map
    (·.1.vreg .mm3)) =
    some (some [.lit 0x10, .lit 2, .lit 0, .lit 0x8000000000000000]) := by
  rfl

example : ((exec [vins (.vpsllv .W64 (Y .mm3) (Y .mm0) (Y .mm2))] startVar).map
    (·.1.vreg .mm3)) =
    some (some [.lit 0x10, .lit 2, .lit 0, .lit 0]) := by
  rfl

/-- A symbolic count gives a conditional lane; the other lanes stay exact. -/
example : ((exec [vins (.vpsllv .W64 (Y .mm3) (Y .mm0) (Y .mm4))]
    (startVar.setVReg .mm4 [.var 0, .lit 1, .lit 64, .lit 63])).map
    (fun r => ((r.1.vreg .mm3).map (·.length), (r.1.vreg .mm3).map (·.getD 1 (.lit 9))))) =
    some (some 4, some (.lit 2)) := by
  rfl

/-- `BZHI %rcx, %rbx, %rax` at width `w`: the index is the low byte of RCX. -/
def bzhiDir (w : Width) : Directive :=
  .instr (.regular .W64 w (.bzhi (.low .rax w) (.reg (.low .rbx w)) (.low .rcx w)))

def startBzhi (src idx : Nat) : SState := (init [] [(.rbx, .lit src), (.rcx, .lit idx)])

/-- The low `idx` bits; all of them from the width; none at index 0 (ZF); the index is its low byte. -/
example : ((exec [bzhiDir .W64] (startBzhi 0x0123456789abcdef 20)).map
    (fun r => (r.1.reg .rax, r.1.flags.cf, r.1.flags.zf, r.1.flags.sf))) =
    some (some (.lit 0xbcdef), some (.lit false), some (.lit false), some (.lit false)) := by
  rfl

example : ((exec [bzhiDir .W64] (startBzhi 0x0123456789abcdef 0x114)).map (·.1.reg .rax)) =
    some (some (.lit 0xbcdef)) := by
  rfl

example : ((exec [bzhiDir .W64] (startBzhi 0x0123456789abcdef 64)).map
    (fun r => (r.1.reg .rax, r.1.flags.cf))) =
    some (some (.lit 0x0123456789abcdef), some (.lit true)) := by
  rfl

example : ((exec [bzhiDir .W64] (startBzhi 0x0123456789abcdef 0)).map
    (fun r => (r.1.reg .rax, r.1.flags.cf, r.1.flags.zf))) =
    some (some (.lit 0), some (.lit false), some (.lit true)) := by
  rfl

/-- The sign flag of a result whose top bit is set (the whole source). -/
example : ((exec [bzhiDir .W64] (startBzhi 0xfedcba9876543210 64)).map (·.1.flags.sf)) =
    some (some (.lit true)) := by
  rfl

example : ((exec [bzhiDir .W32] (startBzhi 0x0123456789abcdef 12)).map
    (fun r => (r.1.reg .rax, r.1.flags.cf))) =
    some (some (.lit 0xdef), some (.lit false)) := by
  rfl

example : ((exec [bzhiDir .W32] (startBzhi 0x0123456789abcdef 32)).map
    (fun r => (r.1.reg .rax, r.1.flags.cf))) =
    some (some (.lit 0x89abcdef), some (.lit true)) := by
  rfl

/-! ## `TZCNT`, `BLSR`, byte compares, broadcasts and masks, `VMOVD`, the zero and ones idioms,
`VPERMPD`, `VSHUFPS` -/

def zcntDir (w : Width) : Directive :=
  .instr (.regular .W64 w (.tzcnt (.low .rax w) (.reg (.low .rbx w))))

def blsrDir (w : Width) : Directive :=
  .instr (.regular .W64 w (.blsr (.low .rax w) (.reg (.low .rbx w))))

/-- The trailing zeros; of zero the width. -/
example : ((exec [zcntDir .W64] (init [] [(.rbx, .lit 0x100000)])).map (·.1.reg .rax)) =
    some (some (.lit 20)) := by
  decide +kernel

example : ((exec [zcntDir .W64] (init [] [(.rbx, .lit 0)])).map (·.1.reg .rax)) =
    some (some (.lit 64)) := by
  decide +kernel

example : ((exec [zcntDir .W32] (init [] [(.rbx, .lit 0x100000000)])).map (·.1.reg .rax)) =
    some (some (.lit 32)) := by
  decide +kernel

example : ((exec [zcntDir .W32] (init [] [(.rbx, .lit 0x8000_0008)])).map (·.1.reg .rax)) =
    some (some (.lit 3)) := by
  decide +kernel

/-- `a & (a - 1)` clears the lowest set bit; CF when the source is zero, ZF and SF of the result. -/
example : ((exec [blsrDir .W64] (init [] [(.rbx, .lit 0xb8)])).map
    (fun r => (r.1.reg .rax, r.1.flags.cf, r.1.flags.zf, r.1.flags.sf))) =
    some (some (.lit 0xb0), some (.lit false), some (.lit false), some (.lit false)) := by
  rfl

example : ((exec [blsrDir .W64] (init [] [(.rbx, .lit 0)])).map
    (fun r => (r.1.reg .rax, r.1.flags.cf, r.1.flags.zf))) =
    some (some (.lit 0), some (.lit true), some (.lit true)) := by
  rfl

example : ((exec [blsrDir .W64] (init [] [(.rbx, .lit 0xc000000000000000)])).map
    (fun r => (r.1.reg .rax, r.1.flags.sf))) =
    some (some (.lit 0x8000000000000000), some (.lit true)) := by
  rfl

example : ((exec [blsrDir .W32] (init [] [(.rbx, .lit 0x1_0000_0006)])).map
    (fun r => (r.1.reg .rax, r.1.flags.zf))) =
    some (some (.lit 4), some (.lit false)) := by
  rfl

/-- `VPCMPEQB`: `0xff` in the bytes where YMM0 and YMM2 agree (Intel's definition, computed byte by byte). -/
example : ((exec [vins (.vpcmpeq .W8 (Y .mm3) (Y .mm0) (Y .mm2))] startLit).map (·.1.vreg .mm3)) =
    some (some [.lit 0xff00ff00ffffffff, .lit 0xffffffffff00ff00, .lit 0xff00ff00ffffffff,
      .lit 0xffffffffff00ff00]) := by
  rfl

example : ((exec [vins (w := .W128) (.vpcmpeq .W8 (X .mm3) (X .mm0) (X .mm2))] startLit).map
    (·.1.vreg .mm3)) =
    some (some [.lit 0xff00ff00ffffffff, .lit 0xffffffffff00ff00]) := by
  rfl

/-- `VPCMPEQQ`: all ones where the qwords are equal. -/
example : ((exec [vins (.vpcmpeq .W64 (Y .mm3) (Y .mm0) (Y .mm2))] startLit).map (·.1.vreg .mm3)) =
    some (some [.lit 0, .lit 0, .lit 0, .lit 0]) := by
  rfl

/-- A symbolic lane of a comparison is a conditional; the others stay exact. -/
example : ((exec [vins (.vpcmpeq .W8 (Y .mm3) (Y .mm0) (Y .mm4))]
    (startLit.setVReg .mm4 [.var 0, .lit 0x3333333344444444, .lit 0x5555555566666666,
      .lit 0x7777777788888888])).map (fun r => (r.1.vreg .mm3).map (·.getD 1 (.lit 9)))) =
    some (some (.lit 0)) := by
  rfl

/-- The all-ones idiom: a register against itself, whatever it holds (here unknown). -/
example : ((exec [vins (.vpcmpeq .W8 (Y .mm9) (Y .mm9) (Y .mm9))] (init [] [])).map
    (·.1.vreg .mm9)) =
    some (some [.lit 0xffffffffffffffff, .lit 0xffffffffffffffff, .lit 0xffffffffffffffff,
      .lit 0xffffffffffffffff]) := by
  rfl

example : ((exec [vins (w := .W128) (.vpcmpeq .W32 (X .mm9) (X .mm9) (X .mm9))] (init [] [])).map
    (·.1.vreg .mm9)) = some (some [.lit 0xffffffffffffffff, .lit 0xffffffffffffffff]) := by
  rfl

example : ((exec [vins (.vpcmpeq .W64 (Y .mm9) (Y .mm9) (Y .mm9))] (init [] [])).map
    (·.1.vreg .mm9)) =
    some (some [.lit 0xffffffffffffffff, .lit 0xffffffffffffffff, .lit 0xffffffffffffffff,
      .lit 0xffffffffffffffff]) := by
  rfl

/-- Two different unknown registers are not the idiom. -/
example : exec [vins (.vpcmpeq .W8 (Y .mm9) (Y .mm9) (Y .mm8))] (init [] []) = none := by
  rfl

/-- The VEX zero idiom `vpxor %ymm9, %ymm9, %ymm9`, the register unknown. -/
example : ((exec [vins (.vpxor (Y .mm9) (Y .mm9) (Y .mm9))] (init [] [])).map (·.1.vreg .mm9)) =
    some (some [.lit 0, .lit 0, .lit 0, .lit 0]) := by
  rfl

example : exec [vins (.vpxor (Y .mm9) (Y .mm9) (Y .mm8))] (init [] []) = none := by
  rfl

/-- `VPBROADCASTB` from the low byte of a register, and from a byte of memory. -/
example : ((exec [vins (.vpbroadcast .W8 (Y .mm5) (X .mm1))] startLit).map (·.1.vreg .mm5)) =
    some (some [.lit 0x2222222222222222, .lit 0x2222222222222222, .lit 0x2222222222222222,
      .lit 0x2222222222222222]) := by
  rfl

example : ((exec [vins (w := .W128) (.vpbroadcast .W8 (X .mm5) (.mem (at_ 3)))] startMem).map
    (fun r => (r.1.vreg .mm5).map (·.length))) = some (some 2) := by
  rfl

/-- `VPMOVMSKB`: the top bit of each byte, ymm and xmm. -/
example : ((exec [vins (w := .W256) (.vmovmsk .W8 (.low .rax .W32) (.ymm .mm0))] startLit).map
    (·.1.reg .rax)) = some (some (.lit 0x8000f00f)) := by
  decide +kernel

example : ((exec [vins (w := .W128) (.vmovmsk .W8 (.low .rax .W32) (.xmm .mm0))] startLit).map
    (·.1.reg .rax)) = some (some (.lit 0xf00f)) := by
  rfl

/-- `VMOVD %eax, %xmm5` zero-extends; `VMOVD %xmm1, %ecx` takes the low dword. -/
example : ((exec [vins (w := .W128) (.vmovIn .W32 (.xmm .mm5) (.reg (.low .rax .W32)))]
    (init [] [(.rax, .lit 0x0123456789abcdef)])).map (·.1.vreg .mm5)) = some (some [.lit 0x89abcdef]) := by
  rfl

example : ((exec [vins (w := .W128) (.vmovOut .W32 (.reg (.low .rcx .W32)) (.xmm .mm1))] startLit).map
    (·.1.reg .rcx)) = some (some (.lit 0x22222222)) := by
  rfl

/-- `VPERMPD`: qword `i` of the result is qword `(imm >> 2 i) & 3` of the source. -/
example : ((exec [vins (.vpermpd (Y .mm5) (Y .mm0) (.int64 236))] startLit).map (·.1.vreg .mm5)) =
    some (some [.lit 0x0123456789abcdef, .lit 0x8877665544332211, .lit 0x0f1e2d3c4b5a6978,
      .lit 0x8877665544332211]) := by
  rfl

example : ((exec [vins (.vpermpd (Y .mm5) (Y .mm0) (.int64 196))] startLit).map (·.1.vreg .mm5)) =
    some (some [.lit 0x0123456789abcdef, .lit 0xfedcba9876543210, .lit 0x0123456789abcdef,
      .lit 0x8877665544332211]) := by
  rfl

example : ((exec [vins (.vpermpd (Y .mm5) (Y .mm0) (.int64 100))] startLit).map (·.1.vreg .mm5)) =
    some (some [.lit 0x0123456789abcdef, .lit 0xfedcba9876543210, .lit 0x0f1e2d3c4b5a6978,
      .lit 0xfedcba9876543210]) := by
  rfl

example : ((exec [vins (.vpermpd (Y .mm5) (Y .mm0) (.int64 248))] startLit).map (·.1.vreg .mm5)) =
    some (some [.lit 0x0123456789abcdef, .lit 0x0f1e2d3c4b5a6978, .lit 0x8877665544332211,
      .lit 0x8877665544332211]) := by
  rfl

example : ((exec [vins (.vpermpd (Y .mm5) (Y .mm0) (.int64 230))] startLit).map (·.1.vreg .mm5)) =
    some (some [.lit 0x0f1e2d3c4b5a6978, .lit 0xfedcba9876543210, .lit 0x0f1e2d3c4b5a6978,
      .lit 0x8877665544332211]) := by
  rfl

/-- A memory source is followed (four lanes). -/
example : ((exec [vins (.vpermpd (Y .mm5) (.mem (at_ 0)) (.int64 236))] (init [64] [(.rdi, .ptr 0 0)])).map
    (fun r => (r.1.vreg .mm5).map (·.length))) = some (some 4) := by
  rfl

/-- `VSHUFPS $78, %ymm1, %ymm0, %ymm5`: in each 128-bit block the low two dwords from the first source
(by imm bits 0-3) and the high two from the second (bits 4-7). -/
example : ((exec [vins (.vshufp .W32 (Y .mm5) (Y .mm0) (Y .mm1) (.int64 78))] startLit).map
    (·.1.vreg .mm5)) =
    some (some [.lit 0xfedcba9876543210, .lit 0x1111111122222222, .lit 0x8877665544332211,
      .lit 0x5555555566666666]) := by
  rfl

example : ((exec [vins (w := .W128) (.vshufp .W32 (X .mm5) (X .mm0) (X .mm1) (.int64 78))] startLit).map
    (·.1.vreg .mm5)) = some (some [.lit 0xfedcba9876543210, .lit 0x1111111122222222]) := by
  rfl

example : ((exec [vins (.vshufp .W32 (Y .mm5) (Y .mm0) (Y .mm1) (.int64 228))] startLit).map
    (·.1.vreg .mm5)) =
    some (some [.lit 0x0123456789abcdef, .lit 0x3333333344444444, .lit 0x0f1e2d3c4b5a6978,
      .lit 0x7777777788888888]) := by
  rfl

/-! ## Atomics: `LOCK INC/DEC`, `LOCK XADD`, `LOCK CMPXCHG`, `XCHG` with memory, `PAUSE` -/

/-- A 64- or 32-bit operation. -/
def aop {w : Width} (op : Operation w) : Directive := .instr (.regular .W64 w op)

/-- RDI at a 64-byte region, RBX 7. -/
def startAt : SState := init [64] [(.rdi, .ptr 0 0), (.rbx, .lit 7)]

/-- `lock incq 8(%rdi)`: the word plus one, ZF of it, CF kept. -/
example : ((exec [aop (w := .W64) (.lock .inc (at_ 8))] startAt).map
    (fun r => (loadSym r.1.mem 0 8 8, r.1.flags.zf, r.1.flags.cf))) =
    some (.bin .add .W64 (.load 0 8 8) (.lit 1),
      some (.cmp .eq .W64 (.bin .add .W64 (.load 0 8 8) (.lit 1)) (.lit 0)), some .flagCF) := by
  rfl

/-- `lock decl 8(%rdi)` at 32 bits. -/
example : ((exec [aop (w := .W32) (.lock .dec (at_ 8))] startAt).map
    (fun r => (loadSym r.1.mem 0 8 4, r.1.flags.zf))) =
    some (.bin .sub .W32 (.load 0 8 4) (.lit 1),
      some (.cmp .eq .W32 (.bin .sub .W32 (.load 0 8 4) (.lit 1)) (.lit 0))) := by
  rfl

/-- `lock xaddq %rbx, 40(%rdi)`: the word plus 7 into the word, the old word into RBX, the flags unknown; and
at 32 bits. -/
example : ((exec [aop (w := .W64) (.lock (.xadd (.low .rbx .W64)) (at_ 40))] startAt).map
    (fun r => (loadSym r.1.mem 0 40 8, r.1.reg .rbx, r.1.flags.zf))) =
    some (.bin .add .W64 (.load 0 40 8) (.lit 7), some (.load 0 40 8), none) := by
  rfl

example : ((exec [aop (w := .W32) (.lock (.xadd (.low .rbx .W32)) (at_ 40))] startAt).map
    (fun r => (loadSym r.1.mem 0 40 4, r.1.reg .rbx))) =
    some (.bin .add .W32 (.load 0 40 4) (.lit 7), some (.load 0 40 4)) := by
  rfl

/-- `xchgq %rbx, 16(%rdi)`: 7 into the word, the word into RBX; and at 32 bits. -/
example : ((exec [aop (w := .W64) (.xchg (.mem (at_ 16)) (.low .rbx .W64))] startAt).map
    (fun r => (loadSym r.1.mem 0 16 8, r.1.reg .rbx))) = some (.lit 7, some (.load 0 16 8)) := by
  rfl

example : ((exec [aop (w := .W32) (.xchg (.mem (at_ 16)) (.low .rbx .W32))] startAt).map
    (fun r => (loadSym r.1.mem 0 16 4, r.1.reg .rbx))) = some (.lit 7, some (.load 0 16 4)) := by
  rfl

/-- `lock cmpxchgq %rbx, 24(%rdi)` with RAX the word just loaded (the exchange succeeds): RBX stored,
ZF set, RAX kept. When RAX is not the word, the step is not followed. -/
def startRax : SState := startAt.setReg .rax (some (.load 0 24 8))

example : ((exec [aop (w := .W64) (.lock (.cmpxchg (.low .rbx .W64)) (at_ 24))] startRax).map
    (fun r => (loadSym r.1.mem 0 24 8, r.1.flags.zf, r.1.reg .rax))) =
    some (.lit 7, some (.lit true), some (.load 0 24 8)) := by
  rfl

example : exec [aop (w := .W64) (.lock (.cmpxchg (.low .rbx .W64)) (at_ 32))] startRax = none := by
  rfl

example : ((exec [aop (w := .W32) (.lock (.cmpxchg (.low .rbx .W32)) (at_ 24))]
    (startAt.setReg .rax (some (.load 0 24 4)))).map (fun r => (loadSym r.1.mem 0 24 4, r.1.flags.zf))) =
    some (.lit 7, some (.lit true)) := by
  rfl

/-- `pause` changes nothing. -/
example : ((exec [aop (w := .W64) .pause] startAt).map (fun r => r.1.reg .rbx)) = some (some (.lit 7)) := by
  rfl

/-! ## `BSR` -/

def bsrDir (w : Width) : Directive :=
  .instr (.regular .W64 w (.bsr (.low .rax w) (.reg (.low .rbx w))))

/-- `bsrq`: the index of the highest set bit; of zero the destination is kept and ZF set. -/
example : ((exec [bsrDir .W64] ((init [] [(.rbx, .lit 0x100000), (.rax, .lit 99)])))).map
    (fun r => (r.1.reg .rax, r.1.flags.zf)) = some (some (.lit 20), some (.lit false)) := by
  decide +kernel

example : ((exec [bsrDir .W64] ((init [] [(.rbx, .lit 0x8000000000000001), (.rax, .lit 99)])))).map
    (fun r => (r.1.reg .rax, r.1.flags.zf)) = some (some (.lit 63), some (.lit false)) := by
  decide +kernel

example : ((exec [bsrDir .W64] ((init [] [(.rbx, .lit 0), (.rax, .lit 99)])))).map
    (fun r => (r.1.reg .rax, r.1.flags.zf)) = some (some (.lit 99), some (.lit true)) := by
  decide +kernel

/-- `bsrl` looks at the low 32 bits only; the result is zero-extended, and for zero the whole
destination, its upper half too, is kept. -/
example : ((exec [bsrDir .W32] ((init [] [(.rbx, .lit 0x100000000), (.rax, .lit 0x7700000063)])))).map
    (fun r => (r.1.reg .rax, r.1.flags.zf)) = some (some (.lit 0x7700000063), some (.lit true)) := by
  decide +kernel

example : ((exec [bsrDir .W32] ((init [] [(.rbx, .lit 0xc0000100), (.rax, .lit 0x7700000063)])))).map
    (fun r => (r.1.reg .rax, r.1.flags.zf)) = some (some (.lit 31), some (.lit false)) := by
  decide +kernel

/-- A symbolic source: RAX a conditional on `src = 0`, ZF that condition. -/
example : ((exec [bsrDir .W64] ((init [] [(.rbx, .var 0), (.rax, .lit 99)])))).map
    (fun r => r.1.flags.zf) = some (some (.cmp .eq .W64 (.var 0) (.lit 0))) := by
  decide +kernel

/-! ## `vpmaskmovq` load with a mask from the bits of a subset, lanes past the region

The span loops of the standard proof build the mask as `(subset >>> (k + j)) <<< 63`, a symbolic
lane `j` for each lane, and load at `8 + 8 * (i + j)`, which for the lanes not selected is past the
end of the region. Only the selected lanes are read, so the proof gives a bound on the index
guarded by each lane's condition (`ite c i 0 < B`), and the load is placed with that. -/

/-- The mask lane `j`: bit `j` of the subset `var 0` at the shift `var 2 + j`, in the top bit. -/
def subsetLane (j : Nat) : Sym :=
  mkBin .shl .W64 (mkIte (mkCmp .ult .W64 (.var (2 + j)) (.lit 64))
    (mkBin .shr .W64 (.var 0) (.var (2 + j))) (.lit 0)) (.lit 63)

def subsetLd : AddrExpr := ⟨some (.reg .r15), some ⟨.r12, .W64⟩, .int64 8⟩

def subsetSt (bounds : List (Sym × Nat)) : SState :=
  (init [200] [(.r15, .ptr 0 0), (.r12, .var 1)] [] bounds).setVReg .mm10
    (mkLanes 4 subsetLane)

def subsetGuards : List (Sym × Nat) :=
  (List.range 4).map fun j => (.ite (mkMsb .W64 (subsetLane j)) (.var 1) (.lit 0), 20)

def subsetLoad : Directive := vins (.vpmaskmovLoad .W64 (.ymm .mm10) (.ymm .mm10) subsetLd)

/-- With the guarded bounds the load is placed, every lane the conditional of its top bit. -/
example : ((exec [subsetLoad] (subsetSt subsetGuards)).map fun r => (r.1.vreg .mm10).map (·.length)) =
    some (some 4) := by
  decide +kernel

/-- With no bound on the index it is not (the lanes may be read). -/
example : (exec [subsetLoad] (subsetSt [])).isNone := by
  decide +kernel

/-! ## `VPMULUDQ` -/

def muludqSt : SState :=
  ((init []).setVReg .mm1 [.lit 0x1_0000_0003, .lit 0xffffffff, .var 0, .lit 7]).setVReg .mm2
    [.lit 0x5_0000_0004, .lit 0xffffffff, .lit 6, .var 1]

/-- The low dwords only, as a qword: `3 * 4`, `(2^32-1)^2`, and symbolic lanes masked. -/
example : ((exec [vins (.vpmuludq (Y .mm0) (Y .mm1) (Y .mm2))] muludqSt).map
    fun r => (r.1.vreg .mm0).map (·.take 2)) =
    some (some [.lit 12, .lit 0xfffffffe00000001]) := by
  decide +kernel

example : ((exec [vins (.vpmuludq (Y .mm0) (Y .mm1) (Y .mm2))] muludqSt).map
    fun r => (r.1.vreg .mm0).map (·.drop 2 |>.length)) = some (some 2) := by
  decide +kernel

/-! ## `VPSRLW` -/

/-- Each 16-bit word shifted right by 4, nothing crossing into the word below. -/
example : ((exec [vins (.vpsrl .W16 (X .mm0) (X .mm0) (imm 4))]
      ((init [] []).setVReg .mm0 [.lit 0xabcd_1234_ffff_0001, .lit 0x8000_0000_0010_000f])).map
    fun r => (r.1.vreg .mm0).map (·.take 2)) =
    some (some [.lit 0x0abc_0123_0fff_0000, .lit 0x0800_0000_0001_0000]) := by
  decide +kernel

/-! ## `VPCMPGTB`, `VPCMPGTQ`, `VBLENDVPD`, `VBLENDVPS` and `VPSUBQ` (128-bit) -/

def gtSt : SState :=
  ((init [] []).setVReg .mm5 [.lit 0x7f80ff010080fe7f, .lit 0x80017fff00ff0001]).setVReg .mm6 [.lit 0x80017fff00ff0001, .lit 0x7f80ff010080fe7f]

/-- Signed bytes: `0x80` is below `0x7f`, `0xff` below `0x01`; equal bytes give zero. -/
example : ((exec [vins (w := .W128) (.vpcmpgt .W8 (X .mm3) (X .mm5) (X .mm6))] gtSt).map
    (·.1.vreg .mm3)) = some (some [.lit 0xff0000ff000000ff, .lit 0xffff0000ffff00]) := by
  decide +kernel

/-- Signed qwords: `0x7f80...` is above `0x8001...`, which is below it. -/
example : ((exec [vins (w := .W128) (.vpcmpgt .W64 (X .mm3) (X .mm5) (X .mm6))] gtSt).map
    (·.1.vreg .mm3)) = some (some [.lit 0xffffffffffffffff, .lit 0]) := by
  decide +kernel

/-- `VBLENDVPD` by the top bits of XMM5's qwords: lane 1's is set, so it comes from XMM6. -/
example : ((exec [vins (w := .W128) (.vblendvp .W64 (X .mm3) (X .mm5) (X .mm6) (.xmm .mm5))]
    gtSt).map (·.1.vreg .mm3)) = some (some [.lit 0x7f80ff010080fe7f, .lit 0x7f80ff010080fe7f]) := by
  decide +kernel

/-- `VBLENDVPS` by the top bits of XMM5's dwords: only dword 3's is set. -/
example : ((exec [vins (w := .W128) (.vblendvp .W32 (X .mm3) (X .mm5) (X .mm6) (.xmm .mm5))]
    gtSt).map (·.1.vreg .mm3)) = some (some [.lit 0x7f80ff010080fe7f, .lit 0x7f80ff0100ff0001]) := by
  decide +kernel

example : ((exec [vins (w := .W128) (.vpsub .W64 (X .mm3) (X .mm5) (X .mm6))] gtSt).map
    (·.1.vreg .mm3)) = some (some [.lit 0xff7f7f01ff81fe7e, .lit 0x8080fe007e0182]) := by
  decide +kernel

/-- A symbolic lane of a subtraction is the subtraction; the literal one stays exact. -/
example : ((exec [vins (w := .W128) (.vpsub .W64 (X .mm3) (X .mm5) (X .mm6))]
    (((init [] []).setVReg .mm5 [.var 0, .lit 5]).setVReg .mm6 [.lit 3, .lit 9])).map
    (·.1.vreg .mm3)) = some (some [mkBin .sub .W64 (.var 0) (.lit 3), .lit 0xfffffffffffffffc]) := by
  decide +kernel

/-! ## 128-bit dword operations: `VPINSRD`, `VPMULLD`, `VPMAXUD`, `VPBROADCASTD` -/

/-- `VPINSRD $2`: dword 2 of the source replaced by the low dword of RBX, the rest kept. -/
example : ((exec [vins (w := .W128) (.vpinsr .W32 (.xmm .mm3) (.xmm .mm0) (.reg (.low .rbx .W32)) (.int64 2))]
    (startLit.setReg .rbx (some (.lit 0xaabbccdd11223344)))).map (·.1.vreg .mm3)) =
    some (some [.lit 0x123456789abcdef, .lit 0xfedcba9811223344]) := by
  decide +kernel

/-- `VPMULLD`: the low 32 bits of each dword product. -/
example : ((exec [vins (w := .W128) (.vpmull .W32 (X .mm3) (X .mm0) (X .mm2))] startLit).map
    (·.1.vreg .mm3)) = some (some [.lit 0x94706a0a90f2a521, .lit 0xdd413a404cae7310]) := by
  decide +kernel

/-- `VPMAXUD`: the larger dword, unsigned. -/
example : ((exec [vins (w := .W128) (.vpmaxu .W32 (X .mm3) (X .mm0) (X .mm2))] startLit).map
    (·.1.vreg .mm3)) = some (some [.lit 0x123456789abcdef, .lit 0xfedcba9876553211]) := by
  decide +kernel

/-- `VPBROADCASTD`: the low dword of a register in every dword; from memory, a load of four bytes,
inside the region. -/
example : ((exec [vins (w := .W128) (.vpbroadcast .W32 (X .mm3) (X .mm0))] startLit).map
    (·.1.vreg .mm3)) = some (some [.lit 0x89abcdef89abcdef, .lit 0x89abcdef89abcdef]) := by
  decide +kernel

example : ((exec [vins (w := .W256) (.vpbroadcast .W32 (Y .mm3) (.mem (at_ 4)))] startMem).map
    (fun r => (r.1.vreg .mm3).map (·.length))) = some (some 4) := by
  rfl

example : exec [vins (w := .W128) (.vpbroadcast .W32 (X .mm3) (.mem (at_ 61)))] startMem = none := by
  rfl

/-! ## `VPUNPCKLWD`, `VPUNPCKHWD` and `VPEXTRD` -/

/-- Words interleaved, `a` first, in each 128-bit block: the low four (high four) words of each half. -/
example : ((exec [vins (.vpunpckl .W16 (Y .mm3) (Y .mm0) (Y .mm1))] startLit).map (·.1.vreg .mm3)) =
    some (some [.lit 0x222289ab2222cdef, .lit 0x1111012311114567, .lit 0x66664b5a66666978, .lit 0x55550f1e55552d3c]) := by
  decide +kernel

example : ((exec [vins (.vpunpckh .W16 (Y .mm3) (Y .mm0) (Y .mm1))] startLit).map (·.1.vreg .mm3)) =
    some (some [.lit 0x4444765444443210, .lit 0x3333fedc3333ba98, .lit 0x8888443388882211, .lit 0x7777887777776655]) := by
  decide +kernel

example : ((exec [vins (w := .W128) (.vpunpckl .W16 (X .mm3) (X .mm0) (X .mm1))] startLit).map
    (·.1.vreg .mm3)) = some (some [.lit 0x222289ab2222cdef, .lit 0x1111012311114567]) := by
  decide +kernel

/-- `VPEXTRD $3`: dword 3 into the 32-bit register, zero-extended into the 64-bit one. -/
example : ((exec [vins (w := .W128) (.vpextr .W32 (.reg (.low .rax .W32)) (.xmm .mm0) (.int64 3))]
    (startLit.setReg .rax (some (.lit 0xffffffffffffffff)))).map (·.1.reg .rax)) =
    some (some (.lit 0xfedcba98)) := by
  decide +kernel

/-- The index is taken modulo 4. -/
example : ((exec [vins (w := .W128) (.vpextr .W32 (.reg (.low .rax .W32)) (.xmm .mm0) (.int64 4))]
    startLit).map (·.1.reg .rax)) = some (some (.lit 0x89abcdef)) := by
  decide +kernel

/-! ## `VPERMD`, `VPSRAD` and `VPMOVSXDQ` -/

def permSt : SState := startLit.setVReg .mm7 [.lit 0x7, .lit 0x300000003, .lit 0x600000001, .lit 0x200000005]

/-- `VPERMD`: dword `i` of the result is the dword of the data (the second source) that dword `i` of
the index (the first) picks. -/
example : ((exec [vins (.vpermd (Y .mm3) (Y .mm7) (Y .mm0))] permSt).map (·.1.vreg .mm3)) =
    some (some [.lit 0x89abcdef88776655, .lit 0xfedcba98fedcba98, .lit 0x4433221101234567, .lit 0x765432100f1e2d3c]) := by
  decide +kernel

/-- An index that is not literal is not followed. -/
example : exec [vins (.vpermd (Y .mm3) (Y .mm7) (Y .mm0))]
    (startLit.setVReg .mm7 [.var 0, .lit 0, .lit 0, .lit 0]) = none := by
  decide +kernel

/-- `VPSRAD`: the sign fills the high bits, a count of 32 or more shifts by 31. -/
example : ((exec [vins (.vpsra .W32 (Y .mm3) (Y .mm0) (imm 4))] startLit).map (·.1.vreg .mm3)) =
    some (some [.lit 0x123456f89abcde, .lit 0xffedcba907654321, .lit 0xf1e2d304b5a697, .lit 0xf887766504433221]) := by
  decide +kernel

example : ((exec [vins (.vpsra .W32 (Y .mm3) (Y .mm0) (imm 40))] startLit).map (·.1.vreg .mm3)) =
    some (some [.lit 0xffffffff, .lit 0xffffffff00000000, .lit 0x0, .lit 0xffffffff00000000]) := by
  decide +kernel

/-- `VPMOVSXDQ ymm, xmm`: the low four dwords sign-extended to qwords. -/
example : ((exec [vins (w := .W256) (.vpmovsx .W32 .W64 (.ymm .mm3) (X .mm0))] startLit).map
    (·.1.vreg .mm3)) = some (some [.lit 0xffffffff89abcdef, .lit 0x1234567, .lit 0x76543210, .lit 0xfffffffffedcba98]) := by
  decide +kernel

example : ((exec [vins (w := .W128) (.vpmovsx .W32 .W64 (.xmm .mm3) (X .mm0))] startLit).map
    (·.1.vreg .mm3)) = some (some [.lit 0xffffffff89abcdef, .lit 0x1234567]) := by
  decide +kernel

/-! ## `VPSRLDQ` and `VPALIGNR` -/

/-- `VPSRLDQ`: each 16-byte block shifted right by the byte count, zero-filled; 16 or more clears it. -/
example : ((exec [vins (.vpsrldq (Y .mm3) (Y .mm0) (.int64 3))] startLit).map (·.1.vreg .mm3)) =
    some (some [.lit 0x5432100123456789, .lit 0xfedcba9876, .lit 0x3322110f1e2d3c4b, .lit 0x8877665544]) := by
  decide +kernel

example : ((exec [vins (.vpsrldq (Y .mm3) (Y .mm0) (.int64 8))] startLit).map (·.1.vreg .mm3)) =
    some (some [.lit 0xfedcba9876543210, .lit 0x0, .lit 0x8877665544332211, .lit 0x0]) := by
  decide +kernel

example : ((exec [vins (.vpsrldq (Y .mm3) (Y .mm0) (.int64 16))] startLit).map (·.1.vreg .mm3)) =
    some (some [.lit 0x0, .lit 0x0, .lit 0x0, .lit 0x0]) := by
  decide +kernel

/-- `VPALIGNR`: `src1` above `src2` in each 16-byte block, shifted right; a count of 16 gives `src1`, of 32 or more zero. -/
example : ((exec [vins (.vpalignr (Y .mm3) (Y .mm0) (Y .mm1) (.int64 5))] startLit).map
    (·.1.vreg .mm3)) = some (some [.lit 0x3344444444111111, .lit 0x6789abcdef333333, .lit 0x7788888888555555, .lit 0x3c4b5a6978777777]) := by
  decide +kernel

example : ((exec [vins (.vpalignr (Y .mm3) (Y .mm0) (Y .mm1) (.int64 16))] startLit).map
    (·.1.vreg .mm3)) = some (some [.lit 0x123456789abcdef, .lit 0xfedcba9876543210, .lit 0xf1e2d3c4b5a6978, .lit 0x8877665544332211]) := by
  decide +kernel

example : ((exec [vins (.vpalignr (Y .mm3) (Y .mm0) (Y .mm1) (.int64 20))] startLit).map
    (·.1.vreg .mm3)) = some (some [.lit 0x7654321001234567, .lit 0xfedcba98, .lit 0x443322110f1e2d3c, .lit 0x88776655]) := by
  decide +kernel

example : ((exec [vins (.vpalignr (Y .mm3) (Y .mm0) (Y .mm1) (.int64 32))] startLit).map
    (·.1.vreg .mm3)) = some (some [.lit 0x0, .lit 0x0, .lit 0x0, .lit 0x0]) := by
  decide +kernel

example : ((exec [vins (w := .W128) (.vpalignr (X .mm3) (X .mm0) (X .mm1) (.int64 5))] startLit).map
    (·.1.vreg .mm3)) = some (some [.lit 0x3344444444111111, .lit 0x6789abcdef333333]) := by
  decide +kernel

/-- A shift by whole qwords moves the lanes as they are: the source lane expressions, no byte
extracts and `or`s, for the normalizer to see through. -/
def alnS : SState :=
  ((init [] []).setVReg .mm0 [.var 0, .var 1, .var 2, .var 3]).setVReg .mm1 [.var 4, .var 5, .var 6, .var 7]

example : ((exec [vins (.vpsrldq (Y .mm3) (Y .mm0) (.int64 8))] alnS).map (·.1.vreg .mm3)) =
    some (some [.var 1, .lit 0, .var 3, .lit 0]) := by
  decide +kernel

example : ((exec [vins (w := .W128) (.vpsrldq (X .mm3) (X .mm0) (.int64 8))] alnS).map
    (·.1.vreg .mm3)) = some (some [.var 1, .lit 0]) := by
  decide +kernel

example : ((exec [vins (.vpsrldq (Y .mm3) (Y .mm0) (.int64 16))] alnS).map (·.1.vreg .mm3)) =
    some (some [.lit 0, .lit 0, .lit 0, .lit 0]) := by
  decide +kernel

/-- `VPALIGNR $8`: the high qword of each block of `src2`, then the low of `src1`. -/
example : ((exec [vins (.vpalignr (Y .mm3) (Y .mm0) (Y .mm1) (.int64 8))] alnS).map
    (·.1.vreg .mm3)) = some (some [.var 5, .var 0, .var 7, .var 2]) := by
  decide +kernel

example : ((exec [vins (.vpalignr (Y .mm3) (Y .mm0) (Y .mm1) (.int64 16))] alnS).map
    (·.1.vreg .mm3)) = some (some [.var 0, .var 1, .var 2, .var 3]) := by
  decide +kernel

example : ((exec [vins (.vpalignr (Y .mm3) (Y .mm0) (Y .mm1) (.int64 24))] alnS).map
    (·.1.vreg .mm3)) = some (some [.var 1, .lit 0, .var 3, .lit 0]) := by
  decide +kernel

example : ((exec [vins (.vpalignr (Y .mm3) (Y .mm0) (Y .mm1) (.int64 0))] alnS).map
    (·.1.vreg .mm3)) = some (some [.var 4, .var 5, .var 6, .var 7]) := by
  decide +kernel

/-! ## `VPUNPCKLBW`, `VPUNPCKHBW`, `VPUNPCKLDQ` and `VPUNPCKHDQ` -/
example : ((exec [vins (.vpunpckl .W8 (Y .mm3) (Y .mm0) (Y .mm1))] startLit).map (·.1.vreg .mm3)) =
    some (some [.lit 0x228922ab22cd22ef, .lit 0x1101112311451167, .lit 0x664b665a66696678, .lit 0x550f551e552d553c]) := by
  decide +kernel

example : ((exec [vins (w := .W128) (.vpunpckl .W8 (X .mm3) (X .mm0) (X .mm1))] startLit).map
    (·.1.vreg .mm3)) = some (some [.lit 0x228922ab22cd22ef, .lit 0x1101112311451167]) := by
  decide +kernel

example : ((exec [vins (.vpunpckh .W8 (Y .mm3) (Y .mm0) (Y .mm1))] startLit).map (·.1.vreg .mm3)) =
    some (some [.lit 0x4476445444324410, .lit 0x33fe33dc33ba3398, .lit 0x8844883388228811, .lit 0x7788777777667755]) := by
  decide +kernel

example : ((exec [vins (w := .W128) (.vpunpckh .W8 (X .mm3) (X .mm0) (X .mm1))] startLit).map
    (·.1.vreg .mm3)) = some (some [.lit 0x4476445444324410, .lit 0x33fe33dc33ba3398]) := by
  decide +kernel

example : ((exec [vins (.vpunpckl .W32 (Y .mm3) (Y .mm0) (Y .mm1))] startLit).map (·.1.vreg .mm3)) =
    some (some [.lit 0x2222222289abcdef, .lit 0x1111111101234567, .lit 0x666666664b5a6978, .lit 0x555555550f1e2d3c]) := by
  decide +kernel

example : ((exec [vins (w := .W128) (.vpunpckl .W32 (X .mm3) (X .mm0) (X .mm1))] startLit).map
    (·.1.vreg .mm3)) = some (some [.lit 0x2222222289abcdef, .lit 0x1111111101234567]) := by
  decide +kernel

example : ((exec [vins (.vpunpckh .W32 (Y .mm3) (Y .mm0) (Y .mm1))] startLit).map (·.1.vreg .mm3)) =
    some (some [.lit 0x4444444476543210, .lit 0x33333333fedcba98, .lit 0x8888888844332211, .lit 0x7777777788776655]) := by
  decide +kernel

example : ((exec [vins (w := .W128) (.vpunpckh .W32 (X .mm3) (X .mm0) (X .mm1))] startLit).map
    (·.1.vreg .mm3)) = some (some [.lit 0x4444444476543210, .lit 0x33333333fedcba98]) := by
  decide +kernel

/-- Dwords unpack as dword values of the source lanes: symbolic lanes give `dword` expressions. -/
example : ((exec [vins (w := .W128) (.vpunpckl .W32 (X .mm3) (X .mm0) (X .mm1))] alnS).map
    (·.1.vreg .mm3)) = some (some [join32 (dword [.var 0, .var 1] 0) (dword [.var 4, .var 5] 0),
      join32 (dword [.var 0, .var 1] 1) (dword [.var 4, .var 5] 1)]) := by
  decide +kernel

end NativeRustcX64.Sym.Test.Ops

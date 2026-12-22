module

public import ProverX64V3Clmul.Pool.Fixups.States
public meta import ProverX64V3Clmul.Pool.Fixups.States
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# The fixups trampoline's probe, run by the symbolic executor (x86-64)

The overlay's probe for a fixup's cell, hashbrown's `find` on groups of 16 control bytes:

- `wGrp`, from a group (`L13`, directive `102`): the group's bytes equal to `h2` (`grpMask`) and
  its `EMPTY` bytes (`emptyMask`); a match to the matching byte (`109`), else a panic on an
  `EMPTY` byte, else the next group;
- `wBit`, from a matching byte (`L14`, `109`): its bucket (`tzcnt`) to the key's comparison (`116`);
- `wCmp`, from the comparison (`116`): the hit (`L18`, `133`), else the next matching byte, else as
  `wGrp` without a match.
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02

@[expose] public section

/-- The group's bytes equal to XMM1's (`h2`): `VPMOVMSKB` of `VPCMPEQB`. -/
def grpMask : Sym := movmskB 16 (cmpeqBLanes 2 grpL h2L)

/-- The group's bytes equal to XMM0's (all `EMPTY` in the code). -/
def emptyMask : Sym := movmskB 16 (cmpeqBLanes 2 grpL x0L)

/-- XMM2's bytes equal to XMM0's. -/
def emptyMask2 : Sym := movmskB 16 (cmpeqBLanes 2 x2L x0L)

/-- No byte of the group is `h2`. -/
def zX : SBool := .cmp .eq .W32 (.bin .and .W32 grpMask grpMask) (.lit 0)

/-- No byte of the group is `EMPTY`. -/
def zE : SBool := .cmp .eq .W32 (.bin .and .W32 emptyMask emptyMask) (.lit 0)

/-- No byte of XMM2 is `EMPTY`. -/
def zE2 : SBool := .cmp .eq .W32 (.bin .and .W32 emptyMask2 emptyMask2) (.lit 0)

/-- The bucket's key is the cell (EDX). -/
def zK : SBool := .cmp .eq .W32 (.reg .rdx) (.load 1 0 4)

/-- `R15 - 1` on 32 bits (`lea -1(%r15), %r11d`). -/
def r15m1 : Sym := .un .trunc .W32 (.bin .add .W64 (.reg .r15) (.lit 18446744073709551615))

/-- Its 16 bits `and` R15's (`andw %r15w, %r11w`). -/
def andLow : Sym := .bin .and .W16 r15m1 (.reg .r15)

/-- The matching bytes left after the lowest: `R15 & (R15 - 1)`, of 16 bits, nonzero. -/
def zB : SBool := (SBool.cmp .eq .W16 andLow (.lit 0)).not

/-- `R15` with its lowest set bit cleared, as `lea -1(%r15), %r11d; andw %r15w, %r11w` leave it. -/
def clrLow : Sym := .un .trunc .W32 (.bin .merge .W16 r15m1 andLow)

/-- The bucket of the lowest matching byte, `(RDI + tzcnt R15) & R10`. -/
def bucketIdx : Sym :=
  .bin .and .W64 (.bin .add .W64 (.reg .rdi) (.un .ctz .W32 (.reg .r15))) (.reg .r10)

/-- The registers the probe's walks keep, but RDI, R11, R14 and R15. -/
def probeKept : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r12, .r13]

/-- `-48` times the bucket, as `neg; lea (%r11, %r11, 2); shl $4` leave it in R11. -/
def bucketOff : Sym :=
  .bin .shl .W64 (.bin .add .W64 (.un .neg .W64 bucketIdx)
    (.bin .mul .W64 (.un .neg .W64 bucketIdx) (.lit 2))) (.lit 4)

end

set_option Elab.async false

sym_walk wGrp := run code (jumpTable code) cuts 102 grpS
sym_walk wBit := run code (jumpTable code) cuts 109 bitS
sym_walk wCmp := run code (jumpTable code) cuts 116 cmpS

public section

/-- `wGrp`'s leaves: a panic on an `EMPTY` byte, the next group, a matching byte. -/
theorem wGrp_eq : run code (jumpTable code) cuts 102 grpS = some
    [⟨[(zE.not, true), (zX, true)], wGrp.S0, .at 298⟩,
     ⟨[(zE.not, false), (zX, true)], wGrp.S1, .at 102⟩,
     ⟨[(zX, false)], wGrp.S2, .at 109⟩] := by
  rw [wGrp]
  heavy_decide

theorem wGrp_S0 : wGrp.S0.reg .rsp = some (.ptr 0 8) := by heavy_decide

theorem wGrp_S1 : wGrp.S1.reg .rsp = some (.ptr 0 8) ∧
    wGrp.S1.reg .rdi = some (.bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .r14)
      (.bin .and .W64 (.reg .rdi) (.reg .r10)))) ∧
    wGrp.S1.reg .r14 = some (.bin .add .W64 (.lit 16) (.reg .r14)) ∧
    keepsAll wGrp.S1 probeKept = true ∧ wGrp.S1.mem = [] ∧ wGrp.S1.vreg .mm1 = some h2L := by
  heavy_decide

theorem wGrp_S2 : wGrp.S2.reg .rsp = some (.ptr 0 8) ∧
    wGrp.S2.reg .rdi = some (.bin .and .W64 (.reg .rdi) (.reg .r10)) ∧
    wGrp.S2.reg .r15 = some grpMask ∧ keepsAll wGrp.S2 (.r14 :: probeKept) = true ∧
    wGrp.S2.mem = [] ∧ wGrp.S2.vreg .mm1 = some h2L := by
  heavy_decide

/-- `wBit`'s leaf: the comparison, R11 the bucket's offset. -/
theorem wBit_eq : run code (jumpTable code) cuts 109 bitS = some [⟨[], wBit.S0, .at 116⟩] := by
  rw [wBit]

theorem wBit_S0 : wBit.S0.reg .rsp = some (.ptr 0 8) ∧ wBit.S0.reg .r11 = some bucketOff ∧
    keepsAll wBit.S0 (.rdi :: .r14 :: .r15 :: probeKept) = true ∧ wBit.S0.mem = [] ∧
    wBit.S0.vreg .mm1 = some h2L := by
  heavy_decide

/-- `wCmp`'s leaves: the hit, the next matching byte, a panic on an `EMPTY` byte, the next group. -/
theorem wCmp_eq : run code (jumpTable code) cuts 116 cmpS = some
    [⟨[(zK, true)], wCmp.S0, .at 133⟩,
     ⟨[(zB, true), (zK, false)], wCmp.S1, .at 109⟩,
     ⟨[(zE2.not, true), (zB, false), (zK, false)], wCmp.S2, .at 298⟩,
     ⟨[(zE2.not, false), (zB, false), (zK, false)], wCmp.S3, .at 102⟩] := by
  rw [wCmp]
  heavy_decide

theorem wCmp_S0 : wCmp.S0.reg .rsp = some (.ptr 0 8) ∧
    keepsAll wCmp.S0 (.r11 :: probeKept) = true ∧ wCmp.S0.mem = [] ∧
    wCmp.S0.vreg .mm1 = some h2L := by
  heavy_decide

theorem wCmp_S1 : wCmp.S1.reg .rsp = some (.ptr 0 8) ∧ wCmp.S1.reg .r15 = some clrLow ∧
    keepsAll wCmp.S1 (.rdi :: .r14 :: probeKept) = true ∧ wCmp.S1.mem = [] ∧
    wCmp.S1.vreg .mm1 = some h2L := by
  heavy_decide

theorem wCmp_S2 : wCmp.S2.reg .rsp = some (.ptr 0 8) := by heavy_decide

theorem wCmp_S3 : wCmp.S3.reg .rsp = some (.ptr 0 8) ∧
    wCmp.S3.reg .rdi = some (.bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .r14) (.reg .rdi))) ∧
    wCmp.S3.reg .r14 = some (.bin .add .W64 (.lit 16) (.reg .r14)) ∧
    keepsAll wCmp.S3 probeKept = true ∧ wCmp.S3.mem = [] ∧ wCmp.S3.vreg .mm1 = some h2L := by
  heavy_decide

end

end ProverX64V3Clmul.Pool.Fixups

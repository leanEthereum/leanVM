module

public import ProverAsm.Commit.X64.StandardRowsLoop
public meta import ProverAsm.Commit.X64.StandardRowsLoop

/-!
# `standard`'s scaling, run by the symbolic executor

From `b41` (`.LBB615_36`): `b41` stores the field's `27` at `32(%rsp)` (16 bytes, aligned) and sets RBX to `0`, RDX
to `dim`. Per row `i` (RBX): `b42` subtracts the row's length from the vector's (the bounds check), `b43` loads the
row's first (`(%rcx)`) and calls `F64::inv`, `b44` keeps the inverse in XMM0 and loads `27` and the lookup into
XMM4 and XMM5, `b45` multiplies each word of the row (`RDX + RAX`) by the inverse (`mulT`), `b46` steps to the next
row or falls into the tables (`b47`).
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard

@[expose] public section

/-- The frame, with `32(%rsp)` 16-byte aligned. -/
def sclFS : SState := init [6648] [(.rsp, .ptr 0 8)] [] [alignFactAt 0 40 16]

/-- At `b43`: the frame, the row's first. -/
def firstS : SState := init [6648, 8] [(.rsp, .ptr 0 8)] [] [] [(.reg .rcx, 1, 0)]

/-- At `b44`: the frame with `27` at `32(%rsp)`, the lookup read-only. -/
def lutS : SState :=
  kw 1 [lutLo, lutHi] ((initRo [1] [6648, 16] [(.rsp, .ptr 0 8)] [(".LCPI615_15", 1)]
    [alignFactAt 0 40 16, alignFact 1 16]) |>.withKnownBytes 0 40 8 (.lit 27) |>.withKnownBytes 0 48 8 (.lit 0))

/-- The word `b45` multiplies, `RDX + RAX`. -/
def x45 : Sym := .bin .add .W64 (.reg .rdx) (.reg .rax)

/-- Lanes `0` and `1` of a vector register the literals `a`, `b`, the others its atoms. -/
def lanes2 (r : RegMm) (a b : Nat) : List Sym := ((mkLanes 8 (Sym.vreg r)).set 0 (.lit a)).set 1 (.lit b)

/-- At `b45`: the word; XMM0 the inverse, XMM4 `27`, XMM5 the lookup. -/
def scaleS : SState :=
  (init [8] [] [] [] [(x45, 0, 0)]) |>.setVReg .mm0 (mkLanes 8 (Sym.vreg .mm0)) |>.setVReg .mm4 (lanes2 .mm4 27 0)
    |>.setVReg .mm5 (lanes2 .mm5 lutLo lutHi)

/-- `F64::inv`'s label. -/
def invLabel : Label := "_RNvMNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_64NtB2_3F643inv"

end

set_option Elab.async false

sym_part c41 := exec b41 sclFS
sym_part c42 := exec b42 frameS
sym_part c43 := exec b43 firstS
sym_part c44 := exec b44 lutS
sym_part c45 := exec b45 scaleS
sym_part c46 := exec b46 frameS

public section

theorem c41_exit : c41.exit = .fall := by decide +kernel
theorem c41_out : c41.out.reg .rbx = some (.lit 0) ∧ c41.out.reg .rdx = some (.load 0 8 8) ∧
    c41.out.reg .rsp = some (.ptr 0 8) ∧
    (∀ r ∈ [Reg64.rcx, .r12, .r13], c41.out.reg r = some (.reg r)) ∧
    c41.out.mem = [⟨0, 48, 8, .lit 0⟩, ⟨0, 40, 8, .lit 27⟩] := by decide +kernel

theorem c42_exit : c42.exit = .cond (.cmp .ult .W64 (.reg .r13) (.bin .sub .W64 (.reg .rdx) (.reg .rbx))) label_101 := by
  decide +kernel
theorem c42_out : c42.out.reg .r13 = some (.bin .sub .W64 (.reg .r13) (.bin .sub .W64 (.reg .rdx) (.reg .rbx))) ∧
    c42.out.reg .rsp = some (.ptr 0 8) ∧
    (∀ r ∈ [Reg64.rbx, .rcx, .rdx, .r12], c42.out.reg r = some (.reg r)) ∧ c42.out.mem = [] := by decide +kernel

theorem c43_exit : c43.exit = .call invLabel := by decide +kernel
theorem c43_out : c43.out.reg .rdi = some (.load 1 0 8) ∧ c43.out.reg .rsp = some (.ptr 0 0) ∧
    c43.out.reg .r14 = some (.reg .rcx) ∧
    (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], c43.out.reg r = some (.reg r)) ∧
    c43.out.mem = [⟨0, 0, 8, .retAddr⟩] := by decide +kernel

theorem c44_exit : c44.exit = .fall := by decide +kernel
theorem c44_out : c44.out.reg .rax = some (.lit 0) ∧ c44.out.reg .rbx = some (.bin .add .W64 (.reg .rbx) (.lit 1)) ∧
    c44.out.reg .rcx = some (.bin .add .W64 (.reg .r14) (.reg .r12)) ∧ c44.out.reg .rdx = some (.reg .r14) ∧
    c44.out.reg .rsp = some (.ptr 0 8) ∧ (∀ r ∈ [Reg64.r12, .r13, .r14], c44.out.reg r = some (.reg r)) ∧
    c44.out.mem = [] := by decide +kernel

theorem c44_vregs : c44.out.vreg .mm0 = some [.reg .rax] ∧ c44.out.vreg .mm4 = some [.lit 27, .lit 0] ∧
    c44.out.vreg .mm5 = some [.lit lutLo, .lit lutHi] := by decide +kernel

theorem c45_vregs : c45.out.vreg .mm0 = some (mkLanes 8 (Sym.vreg .mm0)) ∧ c45.out.vreg .mm4 = some (lanes2 .mm4 27 0) ∧
    c45.out.vreg .mm5 = some (lanes2 .mm5 lutLo lutHi) := by decide +kernel

theorem c45_exit : c45.exit = .cond (.not (.cmp .eq .W64 (.reg .r12) (.bin .add .W64 (.lit 8) (.reg .rax)))) label_40 := by
  decide +kernel
theorem c45_out : c45.out.reg .rax = some (.bin .add .W64 (.lit 8) (.reg .rax)) ∧
    (∀ r ∈ [Reg64.rbx, .rcx, .rdx, .rsp, .r12, .r13], c45.out.reg r = some (.reg r)) ∧
    c45.out.mem = [⟨0, 0, 8, mulT (.load 0 0 8) (.vreg .mm0 0)⟩] := by decide +kernel

theorem c46_exit : c46.exit = .cond (.not (.cmp .eq .W64 (.reg .rbx) (.load 0 8 8))) label_37 := by decide +kernel
theorem c46_out : c46.out.reg .rdx = some (.load 0 8 8) ∧ c46.out.reg .rsp = some (.ptr 0 8) ∧
    c46.out.reg .r12 = some (.bin .add .W64 (.lit 18446744073709551608) (.reg .r12)) ∧
    (∀ r ∈ [Reg64.rbx, .rcx, .r13], c46.out.reg r = some (.reg r)) ∧ c46.out.mem = [] := by decide +kernel

end

end ProverAsm.Commit.X64.Standard

module

public import ProverAsm.Commit.X64.StandardRowsAlloc
public import ProverAsm.Commit.X64.StandardMul
public meta import ProverAsm.Commit.X64.StandardRowsAlloc
public meta import ProverAsm.Commit.X64.StandardMul

/-!
# `standard`'s rows' loop, run by the symbolic executor

After `memcpy` (`b26`): below two rows (`dim < 2`) `b39` goes to the scaling; else `b27` sets the loop up (the
length `dim`, the frame's 16 bytes `27` at `176(%rsp)`) and jumps to the row's head `b30`, which spills the row's
counters and goes to `b33`. `b33` to `b35` check the indices and load the entry `v` (`RCX + R15 + 8`) and the row's
first `first` (`RCX + 8 RAX`) into RBX and R12 (`v ^ first`); `b32` writes their product (`mulT`) at the vector's end
(`RCX + 8 R13`) and steps; `b29` ends a row; after the last, `b40` reloads the vector and the basis's size for the scaling (`b41`).

The loads run in `ldS` (the frame, the two words), the product in `mulS` (the frame with its `27`, the word
written, the lookup `.LCPI615_15` read-only).
-/

namespace ProverAsm.Commit.X64.Standard

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Standard

@[expose] public section

/-- The frame, with `176(%rsp)` 16-byte aligned. -/
def rowFS : SState := init [6648] [(.rsp, .ptr 0 8)] [] [alignFactAt 0 184 16]

/-- The entry `v` and the row's first, as `b35` addresses them. -/
def xv : Sym := .bin .add .W64 (.bin .add .W64 (.reg .rcx) (.reg .r15)) (.lit 8)
def xf : Sym := .bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rax) (.lit 8))

/-- At `b33`: the frame, `v` and the row's first. -/
def ldS : SState := init [6648, 8, 8] [(.rsp, .ptr 0 8)] [] [] [(xv, 1, 0), (xf, 2, 0)]

/-- The word `b32` writes, `RCX + 8 R13`. -/
def x32 : Sym := .bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .r13) (.lit 8))

/-- At `b32`: the frame with `27` at `176(%rsp)`, the word written, the lookup read-only. -/
def mulS : SState :=
  kw 2 [lutLo, lutHi] ((initRo [2] [6648, 8, 16] [(.rsp, .ptr 0 8)] [(".LCPI615_15", 2)] [alignFact 2 16]
    [(x32, 1, 0)]) |>.withKnownBytes 0 184 8 (.lit 27) |>.withKnownBytes 0 192 8 (.lit 0))

end

set_option Elab.async false

sym_part l26 := exec b26 rowFS
sym_part l27 := exec b27 (after b26 rowFS)
sym_part l39 := exec b39 (after b26 rowFS)
sym_part l29 := exec b29 frameS
sym_part l30 := exec b30 frameS
sym_part l33 := exec b33 ldS
sym_part l34 := exec b34 (after b33 ldS)
sym_part l35 := exec b35 (after b34 (after b33 ldS))
sym_part l32 := exec b32 mulS
sym_part l40 := exec b40 frameS

public section

theorem l26_after : after b26 rowFS = l26.out := by rw [after, l26.run]
theorem l33_after : after b33 ldS = l33.out := by rw [after, l33.run]
theorem l34_after : after b34 (after b33 ldS) = l34.out := by rw [after, l34.run]

theorem l26_exit : l26.exit = .cond (.cmp .ult .W64 (.load 0 8 8) (.lit 2)) label_34 := by decide +kernel
theorem l26_out : l26.out.reg .rcx = some (.load 0 8 8) ∧
    l26.out.reg .r13 = some (.bin .add .W64 (.load 0 8 8) (.reg .r13)) ∧ l26.out.reg .rsp = some (.ptr 0 8) ∧
    l26.out.mem = [⟨0, 208, 8, .reg .r15⟩, ⟨0, 464, 8, .bin .add .W64 (.load 0 8 8) (.reg .r13)⟩] := by
  decide +kernel

theorem l27_exit : l27.exit = .jump label_26 := by decide +kernel
theorem l27_out : l27.out.reg .rax = some (.lit 0) ∧ l27.out.reg .rcx = some (.reg .rbx) ∧
    l27.out.reg .rdx = some (.bin .mul .W64 (.load 0 8 8) (.lit 8)) ∧ l27.out.reg .rsi = some (.load 0 8 8) ∧
    l27.out.reg .rdi = some (.lit 1) ∧ l27.out.reg .rsp = some (.ptr 0 8) ∧
    l27.out.reg .rbp = some (.bin .add .W64 (.load 0 8 8) (.lit 18446744073709551615)) ∧
    l27.out.reg .r13 = some (.bin .add .W64 (.load 0 8 8) (.reg .r13)) ∧ l27.out.reg .r14 = some (.lit 1) ∧
    l27.out.reg .r15 = some (.lit 0) ∧ l27.out.reg .rbx = some (.reg .rbx) ∧ l27.out.reg .r12 = some (.reg .r12) ∧
    l27.out.mem = [⟨0, 192, 8, .lit 0⟩, ⟨0, 184, 8, .lit 27⟩, ⟨0, 104, 8, .reg .r12⟩, ⟨0, 208, 8, .reg .r15⟩,
      ⟨0, 464, 8, .bin .add .W64 (.load 0 8 8) (.reg .r13)⟩] := by decide +kernel

theorem l39_exit : l39.exit = .jump label_36 := by decide +kernel
theorem l39_out : l39.out.reg .rcx = some (.reg .rbx) ∧
    l39.out.reg .r13 = some (.bin .add .W64 (.load 0 8 8) (.reg .r13)) ∧ l39.out.reg .rsp = some (.ptr 0 8) ∧
    (∀ r ∈ [Reg64.rbx, .r12, .r15], l39.out.reg r = some (.reg r)) ∧
    l39.out.mem = [⟨0, 208, 8, .reg .r15⟩, ⟨0, 464, 8, .bin .add .W64 (.load 0 8 8) (.reg .r13)⟩] := by
  decide +kernel

theorem l29_exit : l29.exit = .cond (.cmp .eq .W64 (.load 0 64 8) (.load 0 8 8)) label_35 := by decide +kernel
theorem l29_out : l29.out.reg .rax = some (.bin .sub .W64 (.bin .add .W64 (.load 0 112 8) (.reg .rax)) (.reg .rdi)) ∧
    l29.out.reg .rdx = some (.bin .add .W64 (.lit 18446744073709551608) (.load 0 80 8)) ∧
    l29.out.reg .rsi = some (.load 0 56 8) ∧ l29.out.reg .rdi = some (.load 0 64 8) ∧
    l29.out.reg .rsp = some (.ptr 0 8) ∧ l29.out.reg .rbp = some (.bin .sub .W64 (.load 0 88 8) (.lit 1)) ∧
    l29.out.reg .r14 = some (.bin .add .W64 (.reg .rsi) (.load 0 120 8)) ∧
    l29.out.reg .r15 = some (.bin .add .W64 (.load 0 80 8) (.load 0 72 8)) ∧
    (∀ r ∈ [Reg64.rcx, .r13], l29.out.reg r = some (.reg r)) ∧ l29.out.mem = [] := by decide +kernel

theorem l30_exit : l30.exit = .jump label_28 := by decide +kernel
theorem l30_out : l30.out.reg .rdx = some (.bin .add .W64 (.reg .rdi) (.lit 1)) ∧ l30.out.reg .rsp = some (.ptr 0 8) ∧
    l30.out.reg .rbp = some (.bin .add .W64 (.reg .rbp)
      (.ite (.cmp .ult .W64 (.reg .rbp) (.lit 1)) (.lit 1) (.lit 0))) ∧
    (∀ r ∈ [Reg64.rax, .rcx, .rsi, .rdi, .r13, .r14, .r15], l30.out.reg r = some (.reg r)) ∧
    l30.out.mem = [⟨0, 32, 8, .reg .rdi⟩, ⟨0, 24, 8, .reg .rsi⟩, ⟨0, 40, 8, .reg .rax⟩, ⟨0, 72, 8, .reg .r15⟩,
      ⟨0, 120, 8, .reg .r14⟩, ⟨0, 64, 8, .bin .add .W64 (.reg .rdi) (.lit 1)⟩,
      ⟨0, 56, 8, .bin .add .W64 (.reg .rsi) (.lit 18446744073709551615)⟩, ⟨0, 88, 8, .reg .rbp⟩,
      ⟨0, 80, 8, .reg .rdx⟩] := by decide +kernel

theorem l33_exit : l33.exit = .cond (.not (.cmp .ult .W64 (.reg .r14) (.reg .r13))) label_106 := by decide +kernel
theorem l34_exit : l34.exit = .cond (.not (.cmp .ult .W64 (.reg .rax) (.reg .r13))) label_107 := by decide +kernel
theorem l35_exit : l35.exit = .cond (.not (.cmp .eq .W64 (.reg .r13) (.load 0 448 8))) label_27 := by decide +kernel
theorem l35_out : l35.out.reg .rbx = some (.load 1 0 8) ∧
    l35.out.reg .r12 = some (.bin .xor .W64 (.load 2 0 8) (.load 1 0 8)) ∧ l35.out.reg .rsp = some (.ptr 0 8) ∧
    (∀ r ∈ [Reg64.rax, .rcx, .rsi, .rdi, .rbp, .r13, .r14, .r15], l35.out.reg r = some (.reg r)) ∧
    l35.out.mem = [] := by
  decide +kernel

theorem l32_exit : l32.exit = .cond (.cmp .eq .W64 (.bin .sub .W64 (.reg .rbp) (.lit 1)) (.lit 0)) label_25 := by
  decide +kernel
theorem l32_out : l32.out.reg .rax = some (.load 0 40 8) ∧ l32.out.reg .rsi = some (.load 0 24 8) ∧
    l32.out.reg .rdi = some (.load 0 32 8) ∧ l32.out.reg .rsp = some (.ptr 0 8) ∧
    l32.out.reg .rbp = some (.bin .sub .W64 (.reg .rbp) (.lit 1)) ∧
    l32.out.reg .r13 = some (.bin .add .W64 (.reg .r13) (.lit 1)) ∧
    l32.out.reg .r14 = some (.bin .add .W64 (.reg .r14) (.lit 1)) ∧
    l32.out.reg .r15 = some (.bin .add .W64 (.lit 8) (.reg .r15)) ∧ l32.out.reg .rcx = some (.reg .rcx) ∧
    l32.out.mem = [⟨0, 464, 8, .bin .add .W64 (.reg .r13) (.lit 1)⟩, ⟨1, 0, 8, mulT (.reg .rbx) (.reg .r12)⟩] := by
  decide +kernel

theorem l40_exit : l40.exit = .fall := by decide +kernel
theorem l40_out : l40.out.reg .rcx = some (.load 0 456 8) ∧ l40.out.reg .r12 = some (.load 0 104 8) ∧
    l40.out.reg .rsp = some (.ptr 0 8) ∧ (∀ r ∈ [Reg64.r13], l40.out.reg r = some (.reg r)) ∧ l40.out.mem = [] := by
  decide +kernel

end

end ProverAsm.Commit.X64.Standard

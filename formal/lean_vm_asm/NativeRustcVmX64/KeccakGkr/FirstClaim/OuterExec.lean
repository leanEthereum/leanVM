module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.Exec
public import NativeRustcVmX64.Code.Vm.Names
public meta import NativeRustcVmX64.KeccakGkr.FirstClaim.Exec
public meta import NativeRustcVmX64.Code.Vm.FirstClaim
public meta import NativeRustcVmX64.Transcript.Frame

/-! Read the two encoded windows of an output word and prepare their inner loops. -/

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.FirstClaim NativeRustcVmX64.Transcript

@[expose] public section

abbrev windowsLabel := NativeRustcVmX64.Vm.Symbols.rodata0Label

def rowAddrS : Sym := .bin .add .W64 (.bin .shl .W64 (.reg .rcx) (.lit 6)) (.label windowsLabel)
def wordAddrS : Sym := .bin .add .W64 (.load 0 64 8) (.bin .shl .W64 (.reg .rcx) (.lit 4))

def rowS : SState := { init [904, 32, 64] [(.rsp, .ptr 0 8)] [] []
  [(rowAddrS, 2, 0), (.bin .add .W64 (.label windowsLabel)
    (.bin .shl .W64 (.reg .rcx) (.lit 6)), 2, 0)] with roRegions := [1, 2] }

def setupS : SState := { init [904, 32, 64, 16] [(.rsp, .ptr 0 8)] [] []
  [(.bin .add .W64 (.reg .r8) (.label windowsLabel), 2, 0),
    (.bin .add .W64 (.label windowsLabel) (.reg .r8), 2, 0),
    (wordAddrS, 3, 0), (.bin .add .W64 (.bin .shl .W64 (.reg .rcx) (.lit 4)) (.load 0 64 8), 3, 0)]
  with roRegions := [1, 2, 3] }

def rowAfterS : SState := { init [904, 32, 64] [(.rsp, .ptr 0 8)] [] [] [(.load 0 88 8, 2, 0)]
  with roRegions := [1, 2] }
def rowSecondS : SState := { init [904, 32, 64] [(.rsp, .ptr 0 8), (.rcx, .ptr 2 0)] [] [] argAliases
  with roRegions := [1, 2] }

def baseFirstS : Sym := .bin .add .W64 (.load 2 8 8) (.bin .shl .W64 (.load 2 0 8) (.lit 6))
def endFirstS : Sym := .bin .add .W64 (.load 2 16 8) baseFirstS

def baseSecondS : Sym := .bin .shl .W64 (.load 2 32 8) (.lit 6)
def endSecondS : Sym := .bin .add .W64 baseSecondS (.load 2 48 8)

def wordNoS : Sym := .bin .add .W64 (.reg .rcx) (.lit 1)
def setupRowS : Sym := .bin .add .W64 (.label windowsLabel) (.reg .r8)
def cursorFirstS : Sym := .bin .add .W64 (.reg .rdx) (.bin .shl .W64 (.reg .r13) (.lit 4))
def stopFirstS : Sym := .bin .add .W64 cursorFirstS (.bin .shl .W64 (.reg .rbx) (.lit 4))
def cursorSecondS : Sym := .bin .add .W64 (.load 1 24 8) (.bin .shl .W64 (.reg .rbx) (.lit 4))
def stopSecondS : Sym := .bin .add .W64 cursorSecondS (.bin .shl .W64 (.reg .r12) (.lit 4))

end

set_option Elab.async false

sym_block e4 := exec b4 callS
sym_block e5 := exec b5 rowS
sym_block e6 := exec b6 callS
sym_block e7 := exec b7 setupS
sym_block e10 := exec b10 rowAfterS
sym_block e11 := exec b11 callS
sym_block e12 := exec b12 callS
sym_block e13 := exec b13 rowSecondS
sym_block e16 := exec b16 callS

public section

theorem ok_b4 : MidOk 896 8 slots (after b4 callS) = true ∧ (after b4 callS).mem = [] ∧
    (after b4 callS).reg .rcx = some (.load 0 72 8) ∧
    (after b4 callS).reg .rdx = some (.load 1 24 8) := by
  rw [after_eq e4]; decide +kernel

theorem exit_b4 : exec b4 callS = some (after b4 callS,
    .cond (.cmp .eq .W64 (.load 0 72 8) (.lit 35)) label_13) :=
  e4.trans (by rw [after_eq e4])

theorem ok_b5 : MidOk 896 8 slots (after b5 rowS) = true ∧ (after b5 rowS).mem = [] ∧
    (after b5 rowS).reg .r13 = some baseFirstS ∧ (after b5 rowS).reg .rbx = some (.load 2 16 8) ∧
    (after b5 rowS).reg .rax = some endFirstS ∧
    (after b5 rowS).reg .r8 = some (.bin .shl .W64 (.reg .rcx) (.lit 6)) ∧
    atoms (after b5 rowS) [.rcx, .rdx] = true := by
  rw [after_eq e5]; decide +kernel

theorem exit_b5 : exec b5 rowS = some (after b5 rowS,
    .cond (.cmp .ult .W64 endFirstS baseFirstS) label_18) := e5.trans (by rw [after_eq e5]; rfl)

theorem ok_b6 : MidOk 896 8 slots (after b6 callS) = true ∧ (after b6 callS).mem = [] ∧
    atoms (after b6 callS) [.r13, .rbx, .rcx, .rdx, .r8] = true := by
  rw [after_eq e6]; decide +kernel

theorem exit_b6 : exec b6 callS = some (after b6 callS,
    .cond (SBool.cmp .ult .W64 (.reg .rax) (.lit 1601)).not label_18) :=
  e6.trans (by rw [after_eq e6])

theorem ok_b7 : MidOk 896 8 slots (after b7 setupS) = true ∧ within (after b7 setupS) 72 96 = true ∧
    (after b7 setupS).reg .rdi = some (.load 3 0 8) ∧ (after b7 setupS).reg .rsi = some (.load 3 8 8) ∧
    (after b7 setupS).reg .rcx = some (.load 2 24 8) ∧
    (after b7 setupS).reg .r13 = some cursorFirstS ∧ (after b7 setupS).reg .rbx = some stopFirstS ∧
    (∀ i < 8, findWrite 0 (72 + i) (after b7 setupS).mem = some (wordNoS, i)) ∧
    (∀ i < 8, findWrite 0 (80 + i) (after b7 setupS).mem = some (.reg .rcx, i)) ∧
    (∀ i < 8, findWrite 0 (88 + i) (after b7 setupS).mem = some (setupRowS, i)) := by
  rw [after_eq e7]; decide +kernel

theorem exit_b7 : exec b7 setupS = some (after b7 setupS, .fall) := e7.trans (by rw [after_eq e7])

theorem ok_b10 : MidOk 896 8 slots (after b10 rowAfterS) = true ∧ (after b10 rowAfterS).mem = [] ∧
    (after b10 rowAfterS).reg .rbx = some baseSecondS ∧ (after b10 rowAfterS).reg .r12 = some (.load 2 48 8) ∧
    (after b10 rowAfterS).reg .rax = some endSecondS ∧ (after b10 rowAfterS).reg .rdx = some (.load 0 80 8) ∧
    (after b10 rowAfterS).reg .rcx = some (.load 0 88 8) ∧ atoms (after b10 rowAfterS) [.r15, .rbp, .rsi] = true := by
  rw [after_eq e10]; decide +kernel

theorem exit_b10 : exec b10 rowAfterS = some (after b10 rowAfterS,
    .cond (.cmp .ult .W64 endSecondS baseSecondS) label_18) := e10.trans (by rw [after_eq e10]; rfl)

theorem ok_b11 : MidOk 896 8 slots (after b11 callS) = true ∧ (after b11 callS).mem = [] ∧
    atoms (after b11 callS) [.rbx, .r12, .rdx, .rcx, .r15, .rbp, .rsi] = true := by
  rw [after_eq e11]; decide +kernel

theorem exit_b11 : exec b11 callS = some (after b11 callS,
    .cond ((SBool.cmp .ult .W64 (.reg .rax) (.lit 1600)).not.and
      (SBool.cmp .eq .W64 (.reg .rax) (.lit 1600)).not) label_18) :=
  e11.trans (by rw [after_eq e11])

theorem ok_b12 : MidOk 896 8 slots (after b12 callS) = true ∧ (after b12 callS).mem = [] ∧
    atoms (after b12 callS) [.rbx, .r12, .rcx, .r15, .rbp, .rsi] = true := by
  rw [after_eq e12]; decide +kernel

theorem exit_b12 : exec b12 callS = some (after b12 callS,
    .cond (.cmp .ult .W64 (.reg .rdx) (.lit 29)) label_12) := e12.trans (by rw [after_eq e12])

theorem ok_b13 : MidOk 896 8 slots (after b13 rowSecondS) = true ∧ (after b13 rowSecondS).mem = [] ∧
    (after b13 rowSecondS).reg .rcx = some (.load 2 56 8) ∧
    (after b13 rowSecondS).reg .rbx = some cursorSecondS ∧ (after b13 rowSecondS).reg .r12 = some stopSecondS ∧
    atoms (after b13 rowSecondS) [.r15, .rbp, .rsi] = true := by
  rw [after_eq e13]; decide +kernel

theorem exit_b13 : exec b13 rowSecondS = some (after b13 rowSecondS, .fall) := e13.trans (by rw [after_eq e13])

theorem ok_b16 : MidOk 896 8 slots (after b16 callS) = true ∧ (after b16 callS).mem = [] := by
  rw [after_eq e16]; decide +kernel

theorem exit_b16 : exec b16 callS = some (after b16 callS, .jump label_12) := e16.trans (by rw [after_eq e16])

end

end NativeRustcVmX64.KeccakGkr.FirstClaim

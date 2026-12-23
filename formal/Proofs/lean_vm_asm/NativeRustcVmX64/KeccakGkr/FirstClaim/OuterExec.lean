module

public import NativeRustcVmX64.KeccakGkr.FirstClaim.Exec
public import Bridge.NativeRustcVmX64.Code.Vm.Names
public meta import NativeRustcVmX64.KeccakGkr.FirstClaim.Exec
public meta import Bridge.NativeRustcVmX64.Code.Vm.FirstClaim
public meta import NativeRustcVmX64.Transcript.Frame

/-! Symbolic certificates for the `first_claim` window descriptors and setups. -/

namespace NativeRustcVmX64.KeccakGkr.FirstClaim

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.FirstClaim

@[expose] public section

abbrev windowsLabel := NativeRustcVmX64.Vm.Symbols.rodata2Label

def plus (a b : Sym) : Sym := .bin .add .W64 a b
def times (a : Sym) (n : Nat) : Sym := .bin .mul .W64 a (.lit n)
def laneBytes (a : Sym) : Sym := times (plus a (times a 2)) 8
def rowAddrS : Sym := plus (.bin .shl .W64 (.reg .rax) (.lit 6)) (.label windowsLabel)
def setupRowS : Sym := plus (.label windowsLabel) (.reg .r9)
def wordAddrS : Sym := plus (.load 0 104 8) (laneBytes (.reg .rsi))

def rowS : SState := { init [1336, 16, 64] [(.rsp, .ptr 0 8)] [] [] [(rowAddrS, 2, 0)] with roRegions := [1, 2] }
def setupS : SState := { init [1336, 16, 64, 24] [(.rsp, .ptr 0 8)] [] []
  [(setupRowS, 2, 0), (wordAddrS, 3, 0)] with roRegions := [1, 2, 3] }
def rowAfterS : SState := { init [1336, 16, 64] [(.rsp, .ptr 0 8)] [] []
  (argAliases ++ [(.load 0 112 8, 2, 0)]) with roRegions := [1, 2] }
def rowSecondS : SState := { init [1336, 16, 64] [(.rsp, .ptr 0 8)] [] [] [(.reg .r9, 2, 0)] with roRegions := [1, 2] }

def baseFirstS : Sym := plus (.load 2 8 8) (.bin .shl .W64 (.load 2 0 8) (.lit 6))
def endFirstS : Sym := plus baseFirstS (.load 2 16 8)
def baseSecondS : Sym := .bin .shl .W64 (.load 2 32 8) (.lit 6)
def endSecondS : Sym := plus baseSecondS (.load 2 48 8)

def wordNoS : Sym := plus (.reg .rsi) (.lit 1)
def cursorFirstS : Sym := plus (.reg .rdi) (laneBytes (.reg .rdx))
def stopFirstS : Sym := plus cursorFirstS (laneBytes (.reg .rax))
def cursorSecondS : Sym := plus (.reg .rsi) (laneBytes (.reg .rdx))
/-- The compiler's test that word `j` (at frame word 120) has one window: `j - 35 < 2⁶⁴ - 6`
(unsigned), false exactly for the two-window words `29 ≤ j < 35`. -/
def oneWindowS : SBool :=
  .cmp .ult .W64 (.bin .add .W64 (.lit 18446744073709551581) (.load 0 128 8)) (.lit 18446744073709551610)
def stopSecondS : Sym := plus cursorSecondS (laneBytes (.reg .rax))

abbrev writesSetup (S : SState) : Prop := ∀ w ∈ S.mem, w.r = 0 ∧
  ((24 ≤ w.off ∧ w.off + w.n ≤ 32) ∨ (80 ≤ w.off ∧ w.off + w.n ≤ 96) ∨
    (112 ≤ w.off ∧ w.off + w.n ≤ 136))

abbrev putWord (S : SState) (o : Nat) (v : Sym) : Prop :=
  ∀ i < 8, findWrite 0 (o + i) S.mem = some (v, i)

end

set_option Elab.async false

sym_block e4 := exec b4 callS
sym_block e5 := exec b5 rowS
sym_block e6 := exec b6 callS
sym_block e7 := exec b7 setupS
sym_block e12 := exec b12 callS
sym_block e13 := exec b13 rowAfterS
sym_block e14 := exec b14 callS
sym_block e15 := exec b15 rowSecondS
sym_block e20 := exec b20 callS

public section

theorem exit_b4 : exec b4 callS = some (after b4 callS,
    .cond (.cmp .eq .W64 (.load 0 120 8) (.lit 36)) label_3) := e4.trans (by rw [after_eq e4])

theorem ok_b4 : MidOk 1328 8 slots (after b4 callS) = true ∧ (after b4 callS).mem = [] ∧
    (after b4 callS).reg .rax = some (.load 0 120 8) ∧ (after b4 callS).reg .rdi = some (.load 1 8 8) := by
  rw [after_eq e4]; decide +kernel

theorem exit_b5 : exec b5 rowS = some (after b5 rowS,
    .cond (.cmp .ult .W64 endFirstS baseFirstS) label_8) := e5.trans (by rw [after_eq e5]; rfl)

theorem ok_b5 : MidOk 1328 8 slots (after b5 rowS) = true ∧ (after b5 rowS).mem = [] ∧
    (after b5 rowS).reg .rdx = some baseFirstS ∧ (after b5 rowS).reg .rax = some (.load 2 16 8) ∧
    (after b5 rowS).reg .rcx = some endFirstS ∧
    (after b5 rowS).reg .rsi = some (.reg .rax) ∧
    (after b5 rowS).reg .r9 = some (.bin .shl .W64 (.reg .rax) (.lit 6)) ∧
    atoms (after b5 rowS) [.rdi] = true := by rw [after_eq e5]; decide +kernel

theorem exit_b6 : exec b6 callS = some (after b6 callS,
    .cond (SBool.cmp .ult .W64 (.reg .rcx) (.lit 1601)).not label_8) := e6.trans (by rw [after_eq e6])

theorem ok_b6 : MidOk 1328 8 slots (after b6 callS) = true ∧ (after b6 callS).mem = [] ∧
    atoms (after b6 callS) [.rdx, .rax, .rsi, .r9, .rdi] = true := by rw [after_eq e6]; decide +kernel

theorem exit_b7 : exec b7 setupS = some (after b7 setupS, .fall) := e7.trans (by rw [after_eq e7])

theorem ok_b7 : MidOk 1328 8 slots (after b7 setupS) = true ∧ writesSetup (after b7 setupS) ∧
    (after b7 setupS).reg .r14 = some cursorFirstS ∧ (after b7 setupS).reg .rcx = some (.load 2 24 8) ∧
    (after b7 setupS).reg .r8 = some (.load 3 0 8) ∧ (after b7 setupS).reg .rbp = some (.load 3 8 8) ∧
    (after b7 setupS).reg .r13 = some (.load 3 16 8) ∧
    putWord (after b7 setupS) 24 stopFirstS ∧ putWord (after b7 setupS) 80 (.load 3 8 8) ∧
    putWord (after b7 setupS) 88 (.load 3 0 8) ∧ putWord (after b7 setupS) 112 setupRowS ∧
    putWord (after b7 setupS) 120 wordNoS ∧ putWord (after b7 setupS) 128 (.reg .rsi) := by
  rw [after_eq e7]; decide +kernel

theorem exit_b12 : exec b12 callS = some (after b12 callS,
    .cond oneWindowS label_15) := e12.trans (by rw [after_eq e12]; rfl)

theorem ok_b12 : MidOk 1328 8 slots (after b12 callS) = true ∧ (after b12 callS).mem = [] ∧
    atoms (after b12 callS) [.r8, .rbp, .r13] = true := by rw [after_eq e12]; decide +kernel

theorem exit_b13 : exec b13 rowAfterS = some (after b13 rowAfterS,
    .cond (.cmp .ult .W64 endSecondS baseSecondS) label_8) := e13.trans (by rw [after_eq e13]; rfl)

theorem ok_b13 : MidOk 1328 8 slots (after b13 rowAfterS) = true ∧ (after b13 rowAfterS).mem = [] ∧
    (after b13 rowAfterS).reg .rdx = some baseSecondS ∧ (after b13 rowAfterS).reg .rax = some (.load 2 48 8) ∧
    (after b13 rowAfterS).reg .rcx = some endSecondS ∧ (after b13 rowAfterS).reg .r9 = some (.load 0 112 8) ∧
    (after b13 rowAfterS).reg .rsi = some (.load 1 8 8) ∧
    atoms (after b13 rowAfterS) [.r8, .rbp, .r13] = true := by rw [after_eq e13]; decide +kernel

theorem exit_b14 : exec b14 callS = some (after b14 callS,
    .cond ((SBool.cmp .ult .W64 (.reg .rcx) (.lit 1600)).not.and
      (SBool.cmp .eq .W64 (.reg .rcx) (.lit 1600)).not) label_8) := e14.trans (by rw [after_eq e14])

theorem ok_b14 : MidOk 1328 8 slots (after b14 callS) = true ∧ (after b14 callS).mem = [] ∧
    atoms (after b14 callS) [.rdx, .rax, .r9, .rsi, .r8, .rbp, .r13] = true := by rw [after_eq e14]; decide +kernel

theorem exit_b15 : exec b15 rowSecondS = some (after b15 rowSecondS, .fall) := e15.trans (by rw [after_eq e15])

theorem ok_b15 : MidOk 1328 8 slots (after b15 rowSecondS) = true ∧ within (after b15 rowSecondS) 24 40 = true ∧
    (after b15 rowSecondS).reg .r14 = some cursorSecondS ∧ (after b15 rowSecondS).reg .rcx = some (.load 2 56 8) ∧
    putWord (after b15 rowSecondS) 32 stopSecondS ∧ putWord (after b15 rowSecondS) 24 (.reg .r13) ∧
    atoms (after b15 rowSecondS) [.r8, .rbp] = true := by rw [after_eq e15]; decide +kernel

theorem exit_b20 : exec b20 callS = some (after b20 callS, .jump label_15) := e20.trans (by rw [after_eq e20])

theorem ok_b20 : MidOk 1328 8 slots (after b20 callS) = true ∧ (after b20 callS).mem = [] := by
  rw [after_eq e20]; decide +kernel

end

end NativeRustcVmX64.KeccakGkr.FirstClaim

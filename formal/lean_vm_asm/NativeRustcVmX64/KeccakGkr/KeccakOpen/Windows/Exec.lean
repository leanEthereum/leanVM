module

public import NativeRustcVmX64.Transcript.Frame
public import NativeRustcVmX64.Code.Vm.KeccakOpen
public import NativeRustcVmX64.Code.Vm.EWMul.Names
public meta import NativeRustcVmX64.Transcript.Frame
public meta import NativeRustcVmX64.Code.Vm.KeccakOpen

/-! # Symbolic blocks of the Keccak opening's input-window loops -/

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.KeccakOpen
open NativeRustcVmX64.Transcript

@[expose] public section

abbrev winSlots : Slots := [(264, .rbp), (256, .r15), (248, .r14), (240, .r13), (232, .r12), (224, .rbx)]
abbrev spReg : Reg64 × Sym := (.rsp, .ptr 0 8)
def frameS : SState := init [280] [spReg]
def shift4 (x : Sym) : Sym := .bin .shl .W64 x (.lit 4)
def shift6 (x : Sym) : Sym := .bin .shl .W64 x (.lit 6)
def rowS : Sym := .bin .add .W64 (.reg .rbx) (.reg .r15)
def weightS : Sym := .bin .add .W64 (.reg .rcx) (shift4 (.reg .rax))
def slotS (o : Nat) : Sym := shift4 (.load 1 o 8)
def weightIn : SState := init [280, 16] [spReg] [] [] [(weightS, 1, 0)]
def tableIn : SState := init [280, 64] [spReg] [] [] [(.bin .add .W64 (.reg .r15) (.reg .rbx), 1, 0)]
def scaleIn (second : Bool) : SState :=
  init [280, 64, 1024] [spReg] [] [(slotS (if second then 32 else 0), 1009)]
    [(if second then .load 0 152 8 else rowS, 1, 0), (.load 0 64 8, 2, 0)]

def cellReg (second : Bool) : Reg64 := if second then .r13 else .r14
def highReg (second : Bool) : Reg64 := if second then .r14 else .r15
def nextReg (second : Bool) : Reg64 := if second then .rbp else .r12
def oldLo (second : Bool) : Reg64 := if second then .r12 else .r13
def oldHi (second : Bool) : Reg64 := if second then .r15 else .rbp
def cellIn (second : Bool) : SState := init [280, 16] [spReg, (cellReg second, .ptr 1 0)]
def loadCell : Bool → List Directive | false => b28 | true => b33
def storeCell : Bool → List Directive | false => b29 | true => b34
def mulLabel : String := NativeRustcVmX64.Vm.EWMul.entryLabel
def cellLabel (second : Bool) : String := if second then label_15 else label_20

abbrev mid (o : Nat) (S : SState) : Prop := MidOk 272 o winSlots S = true
abbrev frameWrites (S : SState) : Prop := ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 224
abbrev writesOnly (S : SState) (os : List Nat) : Prop :=
  ∀ w ∈ S.mem, w.r = 0 ∧ w.n = 8 ∧ w.off ∈ os
abbrev word (S : SState) (r o : Nat) (x : Sym) : Prop :=
  ∀ i < 8, findWrite r (o + i) S.mem = some (x, i)
def atoms (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

end

set_option Elab.async false

sym_block e22 := exec b22 frameS
sym_block e23 := exec b23 weightIn
sym_block e24 := exec b24 tableIn
sym_block e25 := exec b25 frameS
sym_block e26 := exec b26 (scaleIn false)
sym_block e27 := exec b27 frameS
sym_block e28 := exec b28 (cellIn false)
sym_block e29 := exec b29 (cellIn false)
sym_block e30 := exec b30 frameS
sym_block e31 := exec b31 (scaleIn true)
sym_block e32 := exec b32 frameS
sym_block e33 := exec b33 (cellIn true)
sym_block e34 := exec b34 (cellIn true)
sym_block e35 := exec b35 frameS

public section

theorem exit22 : exec b22 frameS = some (after b22 frameS, .cond (.cmp .eq .W64 (.load 0 176 8) (.lit 21)) label_12) :=
  e22.trans (by rw [after_eq e22])
theorem ok22 : let S := after b22 frameS; mid 8 S ∧ S.mem = [] ∧
    S.reg .rax = some (.load 0 176 8) ∧ S.reg .rcx = some (.load 0 128 8) ∧
    S.reg .r15 = some (.load 0 112 8) ∧ S.reg .r12 = some (.load 0 192 8) ∧
    S.reg .r13 = some (.load 0 144 8) ∧ S.reg .rbp = some (.load 0 136 8) ∧
    S.reg .rbx = some (.label ".Lanon.a75d6d9e6a8990b4224ef13f18552af8.1") := by
  dsimp only; rw [after_eq e22]; decide +kernel

theorem exit23 : exec b23 weightIn = some (after b23 weightIn, .call mulLabel) := e23.trans (by rw [after_eq e23]; rfl)
theorem ok23 : let S := after b23 weightIn; mid 0 S ∧ frameWrites S ∧ writesOnly S [0, 32] ∧
    word S 0 32 (.reg .rax) ∧ S.reg .r15 = some (shift6 (.reg .rax)) ∧
    S.reg .rdi = some (.load 0 96 8) ∧ S.reg .rsi = some (.load 0 88 8) ∧
    S.reg .rdx = some (.load 1 0 8) ∧ S.reg .rcx = some (.load 1 8 8) ∧ atoms S [.rbx] = true := by
  dsimp only; rw [after_eq e23]; decide +kernel

@[expose] def sum24 : Sym := .bin .add .W64 (.load 1 16 8) (.load 1 8 8)
theorem exit24 : exec b24 tableIn = some (after b24 tableIn, .cond (.cmp .ult .W64 sum24 (.load 1 8 8)) label_4) :=
  e24.trans (by rw [after_eq e24]; rfl)
theorem ok24 : let S := after b24 tableIn; mid 8 S ∧ S.mem = [] ∧
    S.reg .rax = some sum24 ∧ S.reg .r14 = some (.load 1 8 8) ∧ S.reg .rdx = some (.load 1 16 8) ∧
    S.reg .rsi = some (.reg .rax) ∧ S.reg .r8 = some (.reg .rdx) ∧ atoms S [.rbx, .r15] = true := by
  dsimp only; rw [after_eq e24]; decide +kernel

theorem exit25 : exec b25 frameS = some (after b25 frameS,
    .cond ((SBool.cmp .ult .W64 (.reg .rax) (.lit 64)).not.and
      (SBool.cmp .eq .W64 (.reg .rax) (.lit 64)).not) label_4) := e25.trans (by rw [after_eq e25])
theorem ok25 : let S := after b25 frameS; mid 8 S ∧ S.mem = [] ∧
    atoms S [.r14, .rdx, .rbx, .r15, .rsi, .r8] = true := by
  dsimp only; rw [after_eq e25]; decide +kernel

theorem exit26 : exec b26 (scaleIn false) = some (after b26 (scaleIn false), .call mulLabel) :=
  e26.trans (by rw [after_eq e26]; rfl)
theorem ok26 : let S := after b26 (scaleIn false); mid 0 S ∧ frameWrites S ∧
    writesOnly S [0, 152, 160, 168, 176] ∧ word S 0 152 rowS ∧ word S 0 160 (.reg .r8) ∧
    word S 0 168 (.reg .rsi) ∧ word S 0 176 (.bin .add .W64 (.load 0 32 8) (.lit 1)) ∧
    S.reg .rbx = some (.reg .rdx) ∧ S.reg .r14 = some (.bin .add .W64 (.load 0 48 8) (shift4 (.reg .r14))) ∧
    S.reg .rdi = some (.reg .rsi) ∧ S.reg .rsi = some (.reg .r8) ∧
    S.reg .rdx = some (.loadx 2 0 (slotS 0) 8) ∧ S.reg .rcx = some (.loadx 2 8 (slotS 0) 8) := by
  dsimp only; rw [after_eq e26]; decide +kernel

theorem exit27 : exec b27 frameS = some (after b27 frameS, .fall) := e27.trans (by rw [after_eq e27])
theorem ok27 : let S := after b27 frameS; mid 8 S ∧ frameWrites S ∧ writesOnly S [24] ∧
    word S 0 24 (.reg .rax) ∧ S.reg .r15 = some (.reg .rdx) ∧ S.reg .rcx = some (.lit 0) ∧
    S.reg .rbx = some (.bin .add .W64 (.reg .r14) (shift4 (.reg .rbx))) ∧ atoms S [.r14] = true := by
  dsimp only; rw [after_eq e27]; decide +kernel

@[expose] def secondCond : SBool := .cmp .ult .W64 (.bin .add .W64 (.lit 18446744073709551599) (.load 0 32 8))
  (.lit 18446744073709551614)
theorem exit30 : exec b30 frameS = some (after b30 frameS, .cond secondCond label_16) :=
  e30.trans (by rw [after_eq e30]; rfl)
theorem ok30 : let S := after b30 frameS; mid 8 S ∧ S.mem = [] ∧
    S.reg .rdi = some (.load 0 168 8) ∧ S.reg .rsi = some (.load 0 160 8) := by
  dsimp only; rw [after_eq e30]; decide +kernel

theorem exit31 : exec b31 (scaleIn true) = some (after b31 (scaleIn true), .call mulLabel) :=
  e31.trans (by rw [after_eq e31]; rfl)
theorem ok31 : let S := after b31 (scaleIn true); mid 0 S ∧ frameWrites S ∧ writesOnly S [0] ∧
    S.reg .rbx = some (.load 1 56 8) ∧ S.reg .r15 = some (.load 1 48 8) ∧
    S.reg .rdx = some (.loadx 2 0 (slotS 32) 8) ∧ S.reg .rcx = some (.loadx 2 8 (slotS 32) 8) ∧
    atoms S [.rdi, .rsi] = true := by
  dsimp only; rw [after_eq e31]; decide +kernel

theorem exit32 : exec b32 frameS = some (after b32 frameS, .fall) := e32.trans (by rw [after_eq e32])
theorem ok32 : let S := after b32 frameS; mid 8 S ∧ frameWrites S ∧ writesOnly S [24] ∧ word S 0 24 (.reg .rax) ∧
    S.reg .r13 = some (.load 0 48 8) ∧ S.reg .r14 = some (.reg .rdx) ∧ S.reg .rcx = some (.reg .rbx) ∧
    S.reg .rbx = some (.bin .add .W64 (.load 0 48 8) (shift4 (.reg .r15))) := by
  dsimp only; rw [after_eq e32]; decide +kernel

theorem exit35 : exec b35 frameS = some (after b35 frameS, .jump label_16) := e35.trans (by rw [after_eq e35])
theorem ok35 : let S := after b35 frameS; mid 8 S ∧ S.mem = [] := by
  dsimp only; rw [after_eq e35]; decide +kernel

@[expose] def addCell (r t : Reg64) : Sym := .bin .xor .W64 (.reg r) (.reg t)
@[expose] def loopCond : SBool := (SBool.cmp .eq .W64 (.ptr 1 16) (.reg .rbx)).not

theorem exitLoad (b : Bool) : exec (loadCell b) (cellIn b) = some (after (loadCell b) (cellIn b), .call mulLabel) := by
  cases b
  · exact e28.trans (by simp only [loadCell, after_eq e28]; rfl)
  · exact e33.trans (by simp only [loadCell, after_eq e33]; rfl)

theorem okLoad (b : Bool) : let S := after (loadCell b) (cellIn b); mid 0 S ∧ frameWrites S ∧ writesOnly S [0] ∧
    S.reg .rdi = some (.load 0 24 8) ∧ S.reg .rsi = some (.reg (highReg b)) ∧
    S.reg .rdx = some (.bin .shl .W64 (.lit 1) (.reg .rcx)) ∧ S.reg .rcx = some (.lit 0) ∧
    S.reg (oldLo b) = some (.load 1 0 8) ∧ S.reg (oldHi b) = some (.load 1 8 8) ∧
    S.reg (nextReg b) = some (.bin .add .W64 (.reg .rcx) (.lit 1)) ∧
    S.reg (cellReg b) = some (.ptr 1 0) ∧ atoms S [.rbx, highReg b] = true := by
  cases b
  · dsimp only [loadCell]; rw [after_eq e28]; decide +kernel
  · dsimp only [loadCell]; rw [after_eq e33]; decide +kernel

theorem exitStore (b : Bool) : exec (storeCell b) (cellIn b) = some (after (storeCell b) (cellIn b), .cond loopCond (cellLabel b)) := by
  cases b
  · exact e29.trans (by simp only [storeCell, after_eq e29]; rfl)
  · exact e34.trans (by simp only [storeCell, after_eq e34]; rfl)

theorem okStore (b : Bool) : let S := after (storeCell b) (cellIn b); mid 8 S ∧
    (∀ w ∈ S.mem, w.r = 1 ∧ w.off + w.n ≤ 16) ∧
    word S 1 0 (addCell .rax (oldLo b)) ∧ word S 1 8 (addCell .rdx (oldHi b)) ∧
    S.reg .rcx = some (.reg (nextReg b)) ∧ S.reg (cellReg b) = some (.ptr 1 16) ∧
    atoms S [.rbx, highReg b] = true := by
  cases b
  · dsimp only [storeCell]; rw [after_eq e29]; decide +kernel
  · dsimp only [storeCell]; rw [after_eq e34]; decide +kernel

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen.Windows

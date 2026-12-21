module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.InstanceWeights
public import Bridge.NativeRustcVmX64.Code.Vm.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Powers.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.InstanceWeights
public meta import NativeRustcVmX64.Transcript.Frame

/-! Symbolic blocks of `instance_weights`. The frame starts at the nested call's return slot.
The bit loop uses a fresh 24-byte region for the current power; the outer loop uses a fresh
24-byte region for the weight it writes. -/

namespace NativeRustcVmX64.KeccakGkr.InstanceWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.InstanceWeights NativeRustcVmX64.Transcript

@[expose] public section

abbrev embedL : Label := NativeRustcVmX64.Vm.Symbols.rodata7Label

def slots : Slots := [(1016, .r15), (1008, .r14), (1000, .r13), (992, .r12), (984, .rbx)]

abbrev powOff : Nat := 408
abbrev bufOff : Nat := 16

def proS : SState :=
  (init [1032, 8] [(.rsp, .ptr 0 1024)]
    (aliases := [(.label "memset@GOTPCREL", 1, 0)])).withKnownBytes 1 0 8 (.label "memset")

def powS : SState := init [1032] [(.rsp, .ptr 0 8), (.r15, .ptr 0 powOff)]
def zeroS : SState := init [1032] [(.rsp, .ptr 0 8), (.r13, .label "memset")]
def startS : SState := init [1032] [(.rsp, .ptr 0 8)]
def tailS : SState :=
  (init [1032, 8] [(.rsp, .ptr 0 8)]
    (aliases := [(.label "memcpy@GOTPCREL", 1, 0)])).withKnownBytes 1 0 8 (.label "memcpy")

def regsS : SState := init []
def readS : SState := init [24] [(.r9, .ptr 0 16)]
def maskS : SState := init [128] [(.rcx, .ptr 0 0)] [] [(.reg .r12, 16)]

def weightOffS : Sym := .bin .mul .W64 (.bin .add .W64 (.reg .r12)
  (.bin .mul .W64 (.reg .r12) (.lit 2))) (.lit 8)
def storeS : SState := init [24] [] [] []
  [(.bin .add .W64 (.reg .r14) weightOffS, 0, 0)]

def atoms (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

/-- Registers stable between one weight and the next. -/
def outerRegs : List Reg64 := [.rsp, .rax, .rbx, .rcx, .r14, .rbp]

end

set_option Elab.async false

sym_block e0 := exec b0 proS
sym_block e1 := exec b1 powS
sym_block e2 := exec b2 zeroS
sym_block e3 := exec b3 startS
sym_block e5 := exec b5 storeS
sym_block e6 := exec b6 maskS
sym_block e8 := exec b8 readS
sym_block e9 := exec b9 regsS
sym_block e10 := exec b10 regsS
sym_block e11 := exec b11 regsS
sym_block e12 := exec b12 tailS
sym_block e13 := exec b13 startS

public section

theorem exit_b0 : exec b0 proS = some (after b0 proS, .call "memset") := e0.trans (by rw [after_eq e0])
theorem exit_b1 : exec b1 powS = some (after b1 powS, .call NativeRustcVmX64.Vm.Powers.entryLabel) :=
  e1.trans (by rw [after_eq e1])
theorem exit_b2 : exec b2 zeroS = some (after b2 zeroS, .call "memset") := e2.trans (by rw [after_eq e2])
theorem exit_b3 : exec b3 startS = some (after b3 startS, .jump label_1) := e3.trans (by rw [after_eq e3])
theorem exit_b5 : exec b5 storeS = some (after b5 storeS, .cond
    (.cmp .eq .W64 (.bin .add .W64 (.reg .r12) (.lit 1)) (.lit 16)) label_7) :=
  e5.trans (by rw [after_eq e5])
theorem exit_b6 : exec b6 maskS = some (after b6 maskS, .jump label_2) := e6.trans (by rw [after_eq e6])
theorem exit_b8 : exec b8 readS = some (after b8 readS, .fall) := e8.trans (by rw [after_eq e8])
theorem exit_b9 : exec b9 regsS = some (after b9 regsS, .cond
    (.cmp .eq .W64 (.bin .add .W64 (.reg .r10) (.lit 1)) (.lit 24)) label_6) :=
  e9.trans (by rw [after_eq e9])
theorem exit_b10 : exec b10 regsS = some (after b10 regsS, .cond
    (.cmp .bit .W64 (.reg .r8) (.reg .r10)) label_4) := e10.trans (by rw [after_eq e10])
theorem exit_b11 : exec b11 regsS = some (after b11 regsS, .jump label_5) :=
  e11.trans (by rw [after_eq e11])
theorem exit_b12 : exec b12 tailS = some (after b12 tailS, .call "memcpy") :=
  e12.trans (by rw [after_eq e12])
theorem exit_b13 : exec b13 startS = some (after b13 startS, .ret (.load 0 1024 8)) :=
  e13.trans (by rw [after_eq e13])

theorem ok_b0 : ProOk 1024 0 slots (after b0 proS) = true ∧
    (∀ w ∈ (after b0 proS).mem, w.r = 0 ∧ w.off + w.n ≤ 1024) ∧
    (after b0 proS).reg .rbx = some (.reg .rdi) ∧ (after b0 proS).reg .r14 = some (.reg .rsi) ∧
    (after b0 proS).reg .r15 = some (.ptr 0 powOff) ∧ (after b0 proS).reg .r12 = some (.lit 0) ∧
    (after b0 proS).reg .r13 = some (.label "memset") ∧
    (after b0 proS).reg .rdi = some (.ptr 0 powOff) ∧ (after b0 proS).reg .rsi = some (.lit 0) ∧
    (after b0 proS).reg .rdx = some (.lit 576) := by rw [after_eq e0]; decide +kernel

theorem ok_b1 : MidOk 1024 0 slots (after b1 powS) = true ∧
    (∀ w ∈ (after b1 powS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    atoms (after b1 powS) [.rbx, .r13, .r12] = true ∧
    (after b1 powS).reg .rdi = some (.reg .r14) ∧ (after b1 powS).reg .rsi = some (.ptr 0 powOff) ∧
    (after b1 powS).reg .rdx = some (.lit 24) := by rw [after_eq e1]; decide +kernel

theorem ok_b2 : MidOk 1024 0 slots (after b2 zeroS) = true ∧
    (∀ w ∈ (after b2 zeroS).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    atoms (after b2 zeroS) [.rbx, .r12] = true ∧
    (after b2 zeroS).reg .r14 = some (.ptr 0 24) ∧ (after b2 zeroS).reg .rdi = some (.ptr 0 24) ∧
    (after b2 zeroS).reg .rsi = some (.lit 0) ∧ (after b2 zeroS).reg .rdx = some (.lit 384) ∧
    (∀ i < 8, findWrite 0 (bufOff + i) (after b2 zeroS).mem = some (.lit 16, i)) := by
  rw [after_eq e2]; decide +kernel

theorem ok_b3 : MidOk 1024 8 slots (after b3 startS) = true ∧ (after b3 startS).mem = [] ∧
    atoms (after b3 startS) [.rbx, .r12, .r14] = true ∧
    (after b3 startS).reg .rax = some (.ptr 0 424) ∧ (after b3 startS).reg .rcx = some (.label embedL) := by
  rw [after_eq e3]; decide +kernel

theorem ok_b5 : atoms (after b5 storeS) outerRegs = true ∧
    (after b5 storeS).reg .r12 = some (.bin .add .W64 (.reg .r12) (.lit 1)) ∧
    (∀ w ∈ (after b5 storeS).mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 0 i (after b5 storeS).mem = some (.reg .rdx, i) ∧
      findWrite 0 (8 + i) (after b5 storeS).mem = some (.reg .rsi, i) ∧
      findWrite 0 (16 + i) (after b5 storeS).mem = some (.reg .rdi, i)) := by
  rw [after_eq e5]; decide +kernel

theorem ok_b6 : (after b6 maskS).mem = [] ∧ atoms (after b6 maskS) [.rsp, .rax, .rbx, .r12, .r14, .rbp] = true ∧
    (after b6 maskS).reg .rcx = some (.ptr 0 0) ∧ (after b6 maskS).reg .r9 = some (.reg .rax) ∧
    (after b6 maskS).reg .r10 = some (.lit 0) ∧ (after b6 maskS).reg .rdx = some (.lit 0) ∧
    (after b6 maskS).reg .rsi = some (.lit 0) ∧ (after b6 maskS).reg .rdi = some (.lit 0) ∧
    (after b6 maskS).reg .r8 = some (.loadx 0 0 (.bin .mul .W64 (.reg .r12) (.lit 8)) 8) := by
  rw [after_eq e6]; decide +kernel

@[expose] def bitRegs : List Reg64 := outerRegs ++ [.r12, .r8, .r9, .r10, .rdx, .rsi, .rdi]

theorem ok_b8 : (after b8 readS).mem = [] ∧
    atoms (after b8 readS) [.rsp, .rax, .rbx, .rcx, .r14, .rbp, .r12, .r8, .r10, .rdx, .rsi, .rdi] = true ∧
    (after b8 readS).reg .r9 = some (.ptr 0 16) ∧
    (after b8 readS).reg .r11 = some (.load 0 0 8) ∧ (after b8 readS).reg .r15 = some (.load 0 8 8) ∧
    (after b8 readS).reg .r13 = some (.load 0 16 8) := by rw [after_eq e8]; decide +kernel

theorem ok_b9 : (after b9 regsS).mem = [] ∧ atoms (after b9 regsS) (outerRegs ++ [.r12, .r8]) = true ∧
    (after b9 regsS).reg .r10 = some (.bin .add .W64 (.reg .r10) (.lit 1)) ∧
    (after b9 regsS).reg .r9 = some (.bin .add .W64 (.lit 24) (.reg .r9)) ∧
    (after b9 regsS).reg .rdx = some (.bin .xor .W64 (.reg .rdx) (.reg .r11)) ∧
    (after b9 regsS).reg .rsi = some (.bin .xor .W64 (.reg .rsi) (.reg .r15)) ∧
    (after b9 regsS).reg .rdi = some (.bin .xor .W64 (.reg .rdi) (.reg .r13)) := by
  rw [after_eq e9]; decide +kernel

theorem ok_b10 : (after b10 regsS).mem = [] ∧ atoms (after b10 regsS) allRegs = true := by
  rw [after_eq e10]; decide +kernel

theorem ok_b11 : (after b11 regsS).mem = [] ∧ atoms (after b11 regsS) bitRegs = true ∧
    (after b11 regsS).reg .r11 = some (.lit 0) ∧ (after b11 regsS).reg .r15 = some (.lit 0) ∧
    (after b11 regsS).reg .r13 = some (.lit 0) := by rw [after_eq e11]; decide +kernel

theorem ok_b12 : MidOk 1024 0 slots (after b12 tailS) = true ∧
    (∀ w ∈ (after b12 tailS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b12 tailS).reg .rdi = some (.reg .rbx) ∧ (after b12 tailS).reg .rsi = some (.ptr 0 bufOff) ∧
    (after b12 tailS).reg .rdx = some (.lit 392) := by rw [after_eq e12]; decide +kernel

theorem ok_b13 : EpiOk 1024 slots (after b13 startS) = true ∧ (after b13 startS).mem = [] := by
  rw [after_eq e13]; decide +kernel

end

end NativeRustcVmX64.KeccakGkr.InstanceWeights

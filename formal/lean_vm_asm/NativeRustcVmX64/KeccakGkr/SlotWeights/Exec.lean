module

public import NativeRustcVmX64.Transcript.Frame
public import NativeRustcVmX64.Code.Vm.SlotWeights
public import NativeRustcVmX64.Code.Vm.EqKernel.Names
public import NativeRustcVmX64.Code.Vm.EWMul.Names
public meta import NativeRustcVmX64.Code.Vm.SlotWeights
public meta import NativeRustcVmX64.Transcript.Frame

/-!
# The `slot_weights` blocks

The frame is 192 bytes from the entry's stack pointer to the callee return slot. The additional
symbolic regions are the destination row while zeroing it, and individual elements while loading
or updating them.
-/

namespace NativeRustcVmX64.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.SlotWeights NativeRustcVmX64.Transcript

@[expose] public section

abbrev frameBytes : Nat := 192

def savedSlots : Slots :=
  [(184, .rbp), (176, .r15), (168, .r14), (160, .r13), (152, .r12), (144, .rbx)]

def entryS : SState := init [200] [(.rsp, .ptr 0 192)] [] [] []
def bodyS : SState := init [200] [(.rsp, .ptr 0 8)] [] [] []
def zeroS (n : Nat) : SState :=
  init [200, 1024] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .lit n)] [] [] []
def laneOffsetS : Sym := .bin .shl .W64 (.reg .rbp) (.lit 4)
def slot0S : Sym := .bin .add .W64 (.load 0 16 8) laneOffsetS
def slot1S : Sym := .bin .add .W64 (.load 0 80 8) (.reg .r13)
def weightS : Sym := .bin .add .W64 (.reg .r15) (.reg .rbp)
def rowS : Sym := .bin .add .W64 (.reg .rbx) (.reg .rbp)

def slot0State : SState := init [200, 16] [(.rsp, .ptr 0 8)] [] [] [(slot0S, 1, 0)]
def slot1State : SState := init [200, 16] [(.rsp, .ptr 0 8)] [] [] [(slot1S, 1, 0)]
def loadS : SState := init [200, 16, 16] [(.rsp, .ptr 0 8)] [] [] [(weightS, 1, 8), (rowS, 2, 8)]
def storeS : SState := init [200, 16] [(.rsp, .ptr 0 8)] [] [] [(rowS, 1, 8)]

end

set_option Elab.async false

sym_block e0 := exec b0 entryS
sym_block e1 := exec b1 bodyS
sym_block e2_25 := exec b2 (zeroS 25)
sym_block e2_50 := exec b2 (zeroS 50)
sym_block e3 := exec b3 bodyS
sym_block e6 := exec b6 slot0State
sym_block e7 := exec b7 bodyS
sym_block e8 := exec b8 slot1State
sym_block e9 := exec b9 bodyS
sym_block e10 := exec b10 bodyS
sym_block e11 := exec b11 loadS
sym_block e12 := exec b12 storeS
sym_block e13 := exec b13 bodyS
sym_block e14 := exec b14 bodyS

public section

abbrev WordSet (s : SState) (r o : Nat) (v : Sym) : Prop :=
  ∀ i < 8, findWrite r (o + i) s.mem = some (v, i)

theorem slots_le : ∀ p ∈ savedSlots, p.1 + 8 ≤ frameBytes := by decide +kernel
theorem slots_ge : ∀ p ∈ savedSlots, 144 ≤ p.1 := by decide +kernel

theorem ok_b0 : let s := after b0 entryS
    ProOk frameBytes 0 savedSlots s = true ∧
      (∀ w ∈ s.mem, w.r = 0 ∧ w.off + w.n ≤ frameBytes) ∧
      WordSet s 0 16 (.reg .rcx) ∧ s.reg .rbx = some (.reg .r9) ∧
      s.reg .r14 = some (.reg .r8) ∧ s.reg .r15 = some (.reg .rdx) ∧
      s.reg .rdi = some (.reg .rdi) ∧ s.reg .rsi = some (.reg .rsi) ∧
      s.reg .rdx = some (.ptr 0 24) ∧ s.reg .rcx = some (.lit 2) := by
  rw [after_eq e0]; decide +kernel

theorem exit_b0 : exec b0 entryS = some (after b0 entryS,
    .call NativeRustcVmX64.Vm.EqKernel.entryLabel) := e0.trans (by rw [after_eq e0])

theorem ok_b1 : let s := after b1 bodyS
    MidOk frameBytes 8 savedSlots s = true ∧
      (∀ w ∈ s.mem, w.r = 0 ∧ w.off = 56 ∧ w.n = 8) ∧
      WordSet s 0 56 (.reg .rax) ∧ s.reg .rbx = some (.reg .rbx) ∧
      s.reg .r14 = some (.reg .r14) ∧ s.reg .r15 = some (.reg .r15) := by
  rw [after_eq e1]; decide +kernel

theorem exit_b1 : exec b1 bodyS = some (after b1 bodyS,
    .cond (SBool.cmp .eq .W64 (.reg .rax) (.lit 1)).not NativeRustcVmX64.Vm.SlotWeights.label_9) :=
  e1.trans (by rw [after_eq e1])

theorem ok_b2 {n : Nat} (hn : n = 25 ∨ n = 50) : let s := after b2 (zeroS n)
    MidOk frameBytes 8 savedSlots s = true ∧
      (∀ w ∈ s.mem, (w.r = 0 ∧ 64 ≤ w.off ∧ w.off + w.n ≤ 120) ∨
        w.r = 1 ∧ w.off + w.n ≤ 1024) ∧
      (∀ z < 64, WordSet s 1 (16 * z) (.lit 0) ∧ WordSet s 1 (16 * z + 8) (.lit 0)) ∧
      WordSet s 0 64 (.load 0 48 8) ∧ WordSet s 0 72 (.load 0 40 8) ∧
      WordSet s 0 80 (.bin .add .W64 (.lit 400) (.load 0 16 8)) ∧
      WordSet s 0 88 (.load 0 32 8) ∧ WordSet s 0 96 (.load 0 24 8) ∧
      WordSet s 0 104 (.lit (n - 25)) ∧ WordSet s 0 112 (.lit n) ∧
      s.reg .rbx = some (.ptr 1 0) ∧ s.reg .rbp = some (.lit 0) ∧
      s.reg .r12 = some (.lit 1600) ∧ s.reg .r15 = some (.reg .r15) := by
  rcases hn with rfl | rfl
  · rw [after_eq e2_25]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · rw [after_eq e2_50]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem exit_b2 {n : Nat} (hn : n = 25 ∨ n = 50) :
    exec b2 (zeroS n) = some (after b2 (zeroS n), .fall) := by
  rcases hn with rfl | rfl
  · exact e2_25.trans (by rw [after_eq e2_25])
  · exact e2_50.trans (by rw [after_eq e2_50])

theorem exit_b3 : exec b3 bodyS = some (after b3 bodyS,
    .cond (SBool.cmp .ult .W64 (.load 0 112 8) (.lit 25)).not
      NativeRustcVmX64.Vm.SlotWeights.label_5) := e3.trans (by rw [after_eq e3])

theorem ok_b3 : let s := after b3 bodyS
    MidOk frameBytes 8 savedSlots s = true ∧ s.mem = [] ∧ s.regs = bodyS.regs := by
  rw [after_eq e3]; decide +kernel

theorem ok_b6 : let s := after b6 slot0State
    MidOk frameBytes 0 savedSlots s = true ∧
      (∀ w ∈ s.mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
      s.reg .rdx = some (.load 1 0 8) ∧ s.reg .rcx = some (.load 1 8 8) ∧
      s.reg .rdi = some (.load 0 96 8) ∧ s.reg .rsi = some (.load 0 88 8) ∧
      s.reg .r13 = some laneOffsetS ∧ s.reg .rbx = some (.reg .rbx) ∧
      s.reg .r15 = some (.reg .r15) ∧ s.reg .rbp = some (.reg .rbp) ∧
      s.reg .r12 = some (.reg .r12) := by
  rw [after_eq e6]; decide +kernel

theorem exit_b6 : exec b6 slot0State = some (after b6 slot0State,
    .call NativeRustcVmX64.Vm.EWMul.entryLabel) := e6.trans (by rw [after_eq e6])

theorem ok_b7 : let s := after b7 bodyS
    MidOk frameBytes 8 savedSlots s = true ∧ s.mem = [] ∧
      s.reg .r14 = some (.reg .rax) ∧ s.reg .rsi = some (.reg .rdx) ∧
      s.reg .rbp = some (.reg .rbp) ∧ s.reg .r12 = some (.reg .r12) ∧
      s.reg .r13 = some (.reg .r13) ∧ s.reg .r15 = some (.reg .r15) ∧ s.reg .rbx = some (.reg .rbx) := by
  rw [after_eq e7]; decide +kernel

theorem exit_b7 : exec b7 bodyS = some (after b7 bodyS,
    .cond (SBool.cmp .ult .W64 (.load 0 104 8) (.lit 25))
      NativeRustcVmX64.Vm.SlotWeights.label_7) := e7.trans (by rw [after_eq e7])

theorem ok_b8 : let s := after b8 slot1State
    MidOk frameBytes 0 savedSlots s = true ∧
      (∀ w ∈ s.mem, w.r = 0 ∧ w.off + w.n ≤ 16) ∧ WordSet s 0 8 (.reg .rsi) ∧
      s.reg .rdx = some (.load 1 0 8) ∧ s.reg .rcx = some (.load 1 8 8) ∧
      s.reg .rdi = some (.load 0 72 8) ∧ s.reg .rsi = some (.load 0 64 8) ∧
      s.reg .rbx = some (.reg .rbx) ∧ s.reg .rbp = some (.reg .rbp) ∧
      s.reg .r12 = some (.reg .r12) ∧ s.reg .r14 = some (.reg .r14) ∧
      s.reg .r15 = some (.reg .r15) := by
  rw [after_eq e8]; decide +kernel

theorem exit_b8 : exec b8 slot1State = some (after b8 slot1State,
    .call NativeRustcVmX64.Vm.EWMul.entryLabel) := e8.trans (by rw [after_eq e8])

theorem ok_b9 : let s := after b9 bodyS
    MidOk frameBytes 8 savedSlots s = true ∧ s.mem = [] ∧
      s.reg .r14 = some (.bin .xor .W64 (.reg .r14) (.reg .rax)) ∧
      s.reg .rsi = some (.bin .xor .W64 (.load 0 8 8) (.reg .rdx)) ∧
      s.reg .rbx = some (.reg .rbx) ∧ s.reg .rbp = some (.reg .rbp) ∧
      s.reg .r12 = some (.reg .r12) ∧ s.reg .r15 = some (.reg .r15) := by
  rw [after_eq e9]; decide +kernel

theorem exit_b9 : exec b9 bodyS = some (after b9 bodyS, .fall) :=
  e9.trans (by rw [after_eq e9])

theorem ok_b10 : let s := after b10 bodyS
    MidOk frameBytes 8 savedSlots s = true ∧
      (∀ w ∈ s.mem, w.r = 0 ∧ (w.off + w.n ≤ 16 ∨ 120 ≤ w.off ∧ w.off + w.n ≤ 144)) ∧
      WordSet s 0 8 (.bin .add .W64 (.lit 18446744073709551552) (.reg .r12)) ∧
      WordSet s 0 120 (.bin .add .W64 (.reg .r15) (.lit 1024)) ∧
      WordSet s 0 128 (.bin .add .W64 (.reg .rbp) (.lit 1)) ∧
      WordSet s 0 136 (.reg .r15) ∧
      s.reg .rbp = some (.lit 8) ∧ s.reg .rbx = some (.reg .rbx) ∧
      s.reg .r15 = some (.reg .r15) ∧ s.reg .r14 = some (.reg .r14) ∧ s.reg .rsi = some (.reg .rsi) := by
  rw [after_eq e10]; decide +kernel

theorem exit_b10 : exec b10 bodyS = some (after b10 bodyS, .fall) :=
  e10.trans (by rw [after_eq e10])

theorem ok_b11 : let s := after b11 loadS
    MidOk frameBytes 0 savedSlots s = true ∧
      (∀ w ∈ s.mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
      s.reg .rdx = some (.load 1 0 8) ∧ s.reg .rcx = some (.load 1 8 8) ∧
      s.reg .r13 = some (.load 2 0 8) ∧ s.reg .r15 = some (.load 2 8 8) ∧
      s.reg .rdi = some (.reg .r14) ∧ s.reg .rsi = some (.reg .rsi) ∧ s.reg .r12 = some (.reg .rsi) ∧
      s.reg .rbx = some (.reg .rbx) ∧ s.reg .rbp = some (.reg .rbp) ∧ s.reg .r14 = some (.reg .r14) := by
  rw [after_eq e11]; decide +kernel

theorem exit_b11 : exec b11 loadS = some (after b11 loadS,
    .call NativeRustcVmX64.Vm.EWMul.entryLabel) := e11.trans (by rw [after_eq e11])

@[expose] def newOffsetS : Sym := .bin .add .W64 (.lit 16) (.reg .rbp)

theorem ok_b12 : let s := after b12 storeS
    MidOk frameBytes 8 savedSlots s = true ∧
      (∀ w ∈ s.mem, w.r = 1 ∧ w.off + w.n ≤ 16) ∧
      WordSet s 1 0 (.bin .xor .W64 (.reg .rax) (.reg .r13)) ∧
      WordSet s 1 8 (.bin .xor .W64 (.reg .rdx) (.reg .r15)) ∧
      s.reg .rbp = some newOffsetS ∧ s.reg .rbx = some (.reg .rbx) ∧
      s.reg .r14 = some (.reg .r14) ∧ s.reg .rsi = some (.reg .r12) ∧ s.reg .r15 = some (.load 0 136 8) := by
  rw [after_eq e12]; decide +kernel

theorem exit_b12 : exec b12 storeS = some (after b12 storeS,
    .cond (SBool.cmp .eq .W64 newOffsetS (.lit 1032)).not
      NativeRustcVmX64.Vm.SlotWeights.label_8) := e12.trans (by rw [after_eq e12]; rfl)

@[expose] def moreLanesS : SBool :=
  (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 8 8) (.load 0 8 8)) (.lit 0)).not

theorem ok_b13 : let s := after b13 bodyS
    MidOk frameBytes 8 savedSlots s = true ∧ s.mem = [] ∧
      s.reg .rbp = some (.load 0 128 8) ∧ s.reg .r12 = some (.load 0 8 8) ∧
      s.reg .r15 = some (.load 0 120 8) ∧ s.reg .rbx = some (.reg .rbx) := by
  rw [after_eq e13]; decide +kernel

theorem exit_b13 : exec b13 bodyS = some (after b13 bodyS,
    .cond moreLanesS NativeRustcVmX64.Vm.SlotWeights.label_3) := e13.trans (by rw [after_eq e13]; rfl)

theorem ok_b14 : let s := after b14 bodyS
    EpiOk frameBytes savedSlots s = true ∧ s.mem = [] ∧
      s.reg .rax = some (.bin .merge .W8 (.load 0 56 8) (.bin .and .W8 (.load 0 56 8) (.lit 1))) := by
  rw [after_eq e14]; decide +kernel

theorem exit_b14 : exec b14 bodyS = some (after b14 bodyS, .ret (.load 0 192 8)) :=
  e14.trans (by rw [after_eq e14])

end

end NativeRustcVmX64.KeccakGkr.SlotWeights

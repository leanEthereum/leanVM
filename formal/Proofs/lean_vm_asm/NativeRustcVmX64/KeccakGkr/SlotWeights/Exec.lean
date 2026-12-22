module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.SlotWeights
public import Bridge.NativeRustcVmX64.Code.Vm.EqKernel.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.SlotWeights
public meta import NativeRustcVmX64.Transcript.Frame

/-! Symbolic block certificates for the stack frame and the 24-byte row elements. -/

namespace NativeRustcVmX64.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.SlotWeights NativeRustcVmX64.Transcript

@[expose] public section

abbrev frameBytes : Nat := 352

def savedSlots : Slots :=
  [(344, .rbp), (336, .r15), (328, .r14), (320, .r13), (312, .r12), (304, .rbx)]

def entryS : SState := init [360] [(.rsp, .ptr 0 352)] [] [] []
def bodyS : SState := init [360] [(.rsp, .ptr 0 8)] [] [] []
def zeroS (n : Nat) : SState :=
  init [360, 1536] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .lit n)] [] [] []

abbrev WordSet (s : SState) (r o : Nat) (v : Sym) : Prop :=
  ∀ i < 8, findWrite r (o + i) s.mem = some (v, i)

def eqS : SState := init [360] [(.rsp, .ptr 0 8), (.rsi, .ptr 0 240)] [] [] []
def slot1S : SState := init [360] [(.rsp, .ptr 0 8), (.r12, .ptr 0 8)] [] [] []
def rowAddr : Sym := .bin .add .W64 (.reg .rbx) (.reg .r15)
def cellS : SState := init [360, 24] [(.rsp, .ptr 0 8)] [] [] [(rowAddr, 1, 0)]
def storeS : SState := init [360, 24] [(.rsp, .ptr 0 8)] [] []
  [(.bin .add .W64 (.load 0 32 8) (.reg .r15), 1, 0)]

abbrev regs (s : SState) (rs : List (Reg64 × Sym)) : Prop :=
  ∀ r ∈ rs, s.reg r.1 = some r.2

abbrev unchanged (s : SState) (rs : List Reg64) : Prop :=
  ∀ r ∈ rs, s.reg r = some (.reg r)

abbrev addS (x y : Sym) : Sym := .bin .add .W64 x y
abbrev mulS (x y : Sym) : Sym := .bin .mul .W64 x y
abbrev xorS (x y : Sym) : Sym := .bin .xor .W64 x y
abbrev lane3 : Sym := addS (.reg .rbp) (mulS (.reg .rbp) (.lit 2))
abbrev scale8 (x : Sym) : Sym := mulS x (.lit 8)
abbrev lt25 (o : Nat) : SBool := .cmp .ult .W64 (.load 0 o 8) (.lit 25)
abbrev sliceNe : SBool := (SBool.cmp .eq .W64 (addS (.lit 24) (.reg .r15)) (.lit 1536)).not
abbrev laneNe : SBool := (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 160 8) (.load 0 160 8))
  (.lit 0)).not

end

set_option Elab.async false

sym_block e0 := exec b0 entryS
sym_block e1 := exec b1 bodyS
sym_block e2_25 := exec b2 (zeroS 25)
sym_block e2_50 := exec b2 (zeroS 50)
sym_block e3 := exec b3 eqS
sym_block e6 := exec b6 bodyS
sym_block e7 := exec b7 bodyS
sym_block e8 := exec b8 slot1S
sym_block e9 := exec b9 bodyS
sym_block e10 := exec b10 bodyS
sym_block e11 := exec b11 bodyS
sym_block e12 := exec b12 cellS
sym_block e13 := exec b13 storeS
sym_block e14 := exec b14 bodyS
sym_block e15 := exec b15 bodyS

-- Only the loop's inputs and outputs, not the compiler's other scratch words,
-- have to be exposed by each symbolic certificate.

public section

theorem exit3 : exec b3 eqS = some (after b3 eqS, .cond (lt25 136).not label_5) :=
  e3.trans (by rw [after_eq e3])
theorem ok3 : let s := after b3 eqS
    MidOk frameBytes 8 savedSlots s = true ∧
      (∀ w ∈ s.mem, w.r = 0 ∧ 184 ≤ w.off ∧ w.off + w.n ≤ frameBytes) ∧
      (∀ i < 6, WordSet s 0 (240 + 8 * i) (.load 0 (40 + 8 * i) 8)) ∧
      unchanged s [.rbx, .r13, .r14, .rbp, .r12, .rdx] ∧ s.reg .rsi = some (.ptr 0 240) := by
  rw [after_eq e3]; decide +kernel

theorem exit6 : exec b6 bodyS = some (after b6 bodyS, .call NativeRustcVmX64.Vm.EWMul.entryLabel) :=
  e6.trans (by rw [after_eq e6])
theorem ok6 : let s := after b6 bodyS
    MidOk frameBytes 0 savedSlots s = true ∧ s.mem = [{ r := 0, off := 0, n := 8, v := .retAddr }] ∧
      regs s [(.r15, lane3), (.rdx, addS (.reg .r12) (scale8 lane3)),
        (.r12, .ptr 0 8), (.rdi, .ptr 0 8)] ∧ unchanged s [.rsi, .rbx, .r13, .r14, .rbp] := by
  rw [after_eq e6]; decide +kernel

theorem exit7 : exec b7 bodyS = some (after b7 bodyS, .cond (lt25 104) label_7) :=
  e7.trans (by rw [after_eq e7])
theorem ok7 : let s := after b7 bodyS
    MidOk frameBytes 8 savedSlots s = true ∧ s.mem = [] ∧
      regs s [(.rcx, .load 0 8 8), (.rdi, .load 0 16 8), (.r8, .load 0 24 8)] ∧
      unchanged s [.rbx, .r13, .r14, .rbp, .r15, .r12] := by
  rw [after_eq e7]; decide +kernel

theorem exit8 : exec b8 slot1S = some (after b8 slot1S, .call NativeRustcVmX64.Vm.EWMul.entryLabel) :=
  e8.trans (by rw [after_eq e8])
theorem ok8 : let s := after b8 slot1S
    MidOk frameBytes 0 savedSlots s = true ∧ s.mem = [{ r := 0, off := 0, n := 8, v := .retAddr }] ∧
      regs s [(.rdx, addS (.load 0 96 8) (scale8 (.reg .r15))), (.r15, .reg .rdi),
        (.rdi, .ptr 0 8), (.rsi, .ptr 0 264), (.rbx, .reg .rcx), (.r12, .reg .r8)] ∧
      unchanged s [.r13, .r14, .rbp] := by
  rw [after_eq e8]; decide +kernel

theorem exit9 : exec b9 bodyS = some (after b9 bodyS, .fall) := e9.trans (by rw [after_eq e9])
theorem ok9 : let s := after b9 bodyS
    MidOk frameBytes 8 savedSlots s = true ∧ s.mem = [] ∧
      regs s [(.r8, xorS (.reg .r12) (.load 0 24 8)), (.rdi, xorS (.reg .r15) (.load 0 16 8)),
        (.rcx, xorS (.reg .rbx) (.load 0 8 8)), (.rbx, .load 0 32 8)] ∧
      unchanged s [.r13, .r14, .rbp] := by
  rw [after_eq e9]; decide +kernel

theorem exit10 : exec b10 bodyS = some (after b10 bodyS, .fall) := e10.trans (by rw [after_eq e10])
theorem ok10 : let s := after b10 bodyS
    MidOk frameBytes 8 savedSlots s = true ∧ s.mem = [] ∧
      s.reg .rsi = some (.ptr 0 184) ∧ unchanged s [.rbx, .r13, .r14, .rbp, .rcx, .rdi, .r8] := by
  rw [after_eq e10]; decide +kernel

theorem exit11 : exec b11 bodyS = some (after b11 bodyS, .fall) := e11.trans (by rw [after_eq e11])
theorem ok11 : let s := after b11 bodyS
    MidOk frameBytes 8 savedSlots s = true ∧
      (∀ w ∈ s.mem, w.r = 0 ∧ 144 ≤ w.off ∧ w.off + w.n ≤ 184) ∧
      WordSet s 0 144 (addS (.reg .r13) (.lit 1536)) ∧
      WordSet s 0 160 (addS (.lit (2 ^ 64 - 64)) (.reg .r14)) ∧
      WordSet s 0 152 (addS (.reg .rbp) (.lit 1)) ∧
      WordSet s 0 176 (.reg .r13) ∧ WordSet s 0 168 (.reg .rdi) ∧
      s.reg .r15 = some (.lit 0) ∧ unchanged s [.rbx, .r13, .rcx, .rdi, .r8, .rsi] := by
  rw [after_eq e11]; decide +kernel

theorem exit12 : exec b12 cellS = some (after b12 cellS, .call NativeRustcVmX64.Vm.EWMul.entryLabel) :=
  e12.trans (by rw [after_eq e12])
theorem ok12 : let s := after b12 cellS
    MidOk frameBytes 0 savedSlots s = true ∧
      (∀ w ∈ s.mem, w.r = 0 ∧ w.off + w.n ≤ 208 ∧ (w.off + w.n ≤ 8 ∨ 184 ≤ w.off)) ∧
      WordSet s 0 184 (.reg .rcx) ∧ WordSet s 0 192 (.reg .rdi) ∧ WordSet s 0 200 (.reg .r8) ∧
      regs s [(.rdx, addS (.reg .r15) (.reg .r13)), (.rdi, .ptr 0 8),
        (.r13, .load 1 0 8), (.r14, .load 1 8 8), (.rbp, .load 1 16 8),
        (.rbx, .reg .rcx), (.r12, .reg .r8)] ∧ unchanged s [.rsi, .r15] := by
  rw [after_eq e12]; decide +kernel

theorem exit13 : exec b13 storeS = some (after b13 storeS, .cond sliceNe label_9) :=
  e13.trans (by rw [after_eq e13])
theorem ok13 : let s := after b13 storeS
    MidOk frameBytes 8 savedSlots s = true ∧
      (∀ w ∈ s.mem, w.r = 1 ∧ w.off + w.n ≤ 24) ∧
      WordSet s 1 0 (xorS (.reg .r13) (.load 0 8 8)) ∧
      WordSet s 1 8 (xorS (.reg .r14) (.load 0 16 8)) ∧
      WordSet s 1 16 (xorS (.reg .rbp) (.load 0 24 8)) ∧
      regs s [(.r8, .reg .r12), (.rdi, .load 0 168 8), (.rcx, .reg .rbx),
        (.rbx, .load 0 32 8), (.rsi, .ptr 0 184), (.r13, .load 0 176 8),
        (.r15, addS (.lit 24) (.reg .r15))] := by
  rw [after_eq e13]; decide +kernel

theorem exit14 : exec b14 bodyS = some (after b14 bodyS, .cond laneNe label_3) :=
  e14.trans (by rw [after_eq e14])
theorem ok14 : let s := after b14 bodyS
    MidOk frameBytes 8 savedSlots s = true ∧ s.mem = [] ∧
      regs s [(.rdx, .reg .rsi), (.r13, .load 0 144 8), (.r14, .load 0 160 8),
        (.r12, .load 0 128 8), (.rsi, .ptr 0 240), (.rbp, .load 0 152 8)] ∧
      unchanged s [.rbx] := by
  rw [after_eq e14]; decide +kernel

end

public section

theorem slots_le : ∀ p ∈ savedSlots, p.1 + 8 ≤ frameBytes := by decide +kernel
theorem slots_ge : ∀ p ∈ savedSlots, 304 ≤ p.1 := by decide +kernel

theorem ok_b0 : let s := after b0 entryS
    ProOk frameBytes 0 savedSlots s = true ∧
      (∀ w ∈ s.mem, w.r = 0 ∧ w.off + w.n ≤ frameBytes) ∧
      s.reg .rbx = some (.reg .r9) ∧ s.reg .r14 = some (.reg .r8) ∧
      s.reg .r13 = some (.reg .rdx) ∧ s.reg .r12 = some (.reg .rcx) ∧
      s.reg .rdi = some (.reg .rdi) ∧ s.reg .rsi = some (.reg .rsi) ∧
      s.reg .rdx = some (.ptr 0 40) ∧ s.reg .rcx = some (.lit 2) := by
  rw [after_eq e0]; decide +kernel

theorem exit_b0 : exec b0 entryS = some (after b0 entryS,
    .call NativeRustcVmX64.Vm.EqKernel.entryLabel) := e0.trans (by rw [after_eq e0])

theorem ok_b1 : let s := after b1 bodyS
    MidOk frameBytes 8 savedSlots s = true ∧
      (∀ w ∈ s.mem, w.r = 0 ∧ w.off = 88 ∧ w.n = 8) ∧
      WordSet s 0 88 (.reg .rax) ∧ s.reg .rbx = some (.reg .rbx) ∧
      s.reg .r14 = some (.reg .r14) ∧ s.reg .r13 = some (.reg .r13) ∧
      s.reg .r12 = some (.reg .r12) := by
  rw [after_eq e1]; decide +kernel

theorem exit_b1 : exec b1 bodyS = some (after b1 bodyS,
    .cond (SBool.cmp .eq .W64 (.reg .rax) (.lit 1)).not NativeRustcVmX64.Vm.SlotWeights.label_10) :=
  e1.trans (by rw [after_eq e1])

theorem ok_b2 {n : Nat} (hn : n = 25 ∨ n = 50) : let s := after b2 (zeroS n)
    MidOk frameBytes 8 savedSlots s = true ∧
      (∀ w ∈ s.mem, (w.r = 0 ∧ w.off + w.n ≤ 144 ∧ (w.off + w.n ≤ 40 ∨ 96 ≤ w.off)) ∨
        w.r = 1 ∧ w.off + w.n ≤ 1536) ∧
      (∀ z < 64, WordSet s 1 (24 * z) (.lit 0) ∧ WordSet s 1 (24 * z + 8) (.lit 0) ∧
        WordSet s 1 (24 * z + 16) (.lit 0)) ∧
      WordSet s 0 32 (.ptr 1 0) ∧ WordSet s 0 128 (.reg .r12) ∧
      WordSet s 0 96 (.bin .add .W64 (.reg .r12) (.lit 600)) ∧
      WordSet s 0 136 (.lit n) ∧ WordSet s 0 120 (.lit 0) ∧
      WordSet s 0 104 (.lit (n - 25)) ∧
      s.reg .rbx = some (.ptr 1 0) ∧ s.reg .rbp = some (.lit 0) ∧
      s.reg .r14 = some (.lit 1600) ∧ s.reg .r13 = some (.reg .r13) ∧
      s.reg .r12 = some (.reg .r12) ∧ s.reg .rsi = some (.ptr 0 240) ∧
      s.reg .rdx = some (.ptr 0 184) := by
  rcases hn with rfl | rfl
  · rw [after_eq e2_25]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  · rw [after_eq e2_50]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem exit_b2 {n : Nat} (hn : n = 25 ∨ n = 50) :
    exec b2 (zeroS n) = some (after b2 (zeroS n), .fall) := by
  rcases hn with rfl | rfl
  · exact e2_25.trans (by rw [after_eq e2_25])
  · exact e2_50.trans (by rw [after_eq e2_50])

theorem ok_b15 : let s := after b15 bodyS
    EpiOk frameBytes savedSlots s = true ∧ s.mem = [] ∧
      s.reg .rax = some (.bin .merge .W8 (.load 0 88 8)
        (.bin .and .W8 (.load 0 88 8) (.lit 1))) := by
  rw [after_eq e15]; decide +kernel

theorem exit_b15 : exec b15 bodyS = some (after b15 bodyS, .ret (.load 0 352 8)) :=
  e15.trans (by rw [after_eq e15])

end

end NativeRustcVmX64.KeccakGkr.SlotWeights

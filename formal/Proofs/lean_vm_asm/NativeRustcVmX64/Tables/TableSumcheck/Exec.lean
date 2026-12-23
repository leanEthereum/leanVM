module

public import NativeRustcVmX64.Tables.TableTerms.Body
public import Bridge.NativeRustcVmX64.Code.Vm.TableSumcheck
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SumcheckOfSumcheckPlain.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TableTerms.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TableWeights.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.TableSumcheck
public meta import NativeRustcVmX64.Tables.TableTerms.Body
public meta import NativeRustcVmX64.Transcript.Frame
public meta import NativeRustcVmX64.Transcript.Glue

/-!
# x86-64 table sumcheck blocks

The frame starts 1008 bytes below entry RSP. In the body RSP is at offset 40. The form powers'
and the evaluations' pointers are at 48 and 56. The plain sumcheck and the weights share the
slot at 96; the challenge array starts at 240 and ends at the saved registers (960). The terms
result is at 64; its three pushed arguments are at offsets 8 through 24, above them a padding
word.
-/

namespace NativeRustcVmX64.Tables.TableSumcheck

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TableSumcheck
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Tables.Body

@[expose] public section

def slots : Slots := [(1000, .rbp), (992, .r15), (984, .r14), (976, .r13), (968, .r12), (960, .rbx)]

abbrev csR : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- Unsigned comparison used by `ja` and `cmova`. -/
def gt (a b : Sym) : SBool := .and (.not (.cmp .ult .W64 a b)) (.not (.cmp .eq .W64 a b))
def mx (a b : Sym) : Sym := .ite (gt b a) b a
def hS (i : Nat) : Sym := .load 1 (8 * i) 8
def R13 : Sym := mx (mx (mx (mx (mx (hS 0) (hS 1)) (hS 2)) (hS 3)) (hS 4)) (hS 5)

/-- The prologue's two read-only regions are the heights and the actual loader GOT slot. -/
def entryS : SState :=
  (init [1016, 48, 8] [(.rsp, .ptr 0 1008)] [] []
      [(.reg .rsi, 1, 0), (.gotSlot "memset", 2, 0)]).withKnownBytes 2 0 8
    (.label NativeRustcVmX64.Vm.Memset.entryLabel)
def sF : SState := init [1016] [(.rsp, .ptr 0 40)]
def tS : SState := init [1016] [(.rsp, .ptr 0 8)]
def swapS : SState := init [24, 24] [] [] [] [(.reg .rcx, 0, 16), (.reg .rdx, 1, 16)]
def busS : SState := init [1016, 142424] [(.rsp, .ptr 0 40)] [] [] [(.reg .rbx, 1, 0)]

def c3 : SBool := .not (.cmp .eq .W32 (.load 0 96 4) (.lit 1))
def half : Sym := .bin .shr .W64 (.reg .r13) (.lit 1)
def decRax : Sym := .bin .sub .W64 (.reg .rax) (.lit 1)
def smallPoint : SBool := .cmp .ult .W64 (.load 1 142416 8) (.lit 64)
def termNone : SBool := .cmp .eq .W8 (.load 0 64 1) (.lit 0)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 sF
sym_block run_b2 := exec b2 sF
sym_block run_b3 := exec b3 sF
sym_block run_b4 := exec b4 sF
sym_block run_b5 := exec b5 sF
sym_block run_b6 := exec b6 swapS
sym_block run_b7 := exec b7 busS
sym_block run_b8 := exec b8 sF
sym_block run_b9 := exec b9 tS
sym_block run_b10 := exec b10 sF
sym_block run_b11 := exec b11 sF
sym_block run_b12 := exec b12 sF

public section

theorem exit_b0 : exec b0 entryS = some (after b0 entryS,
    .call NativeRustcVmX64.Vm.Memset.entryLabel) :=
  run_b0.trans (by rw [after_eq run_b0])
theorem ok_b0 : ProOk 1008 32 slots (after b0 entryS) = true ∧ WrOk (after b0 entryS) [] = true ∧
    WordW 0 48 (.reg .rcx) (after b0 entryS) ∧ WordW 0 56 (.reg .r9) (after b0 entryS) ∧
    (after b0 entryS).reg .r13 = some R13 ∧ (after b0 entryS).reg .r12 = some (.lit 0) ∧
    (after b0 entryS).reg .rbp = some (.reg .rdi) ∧ (after b0 entryS).reg .rbx = some (.reg .rdx) ∧
    (after b0 entryS).reg .r15 = some (.reg .rsi) ∧ (after b0 entryS).reg .r14 = some (.reg .r8) ∧
    (after b0 entryS).reg .rdi = some (.ptr 0 240) ∧ (after b0 entryS).reg .rsi = some (.lit 0) ∧
    (after b0 entryS).reg .rdx = some (.lit 720) := by native_decide

theorem exit_b1 : exec b1 sF = some (after b1 sF, .cond (gt (.reg .r13) (.lit 30)) label_8) :=
  run_b1.trans (by rw [after_eq run_b1]; rfl)
theorem ok_b1 : MidOk 1008 40 slots (after b1 sF) = true ∧ (after b1 sF).mem = [] ∧
    Keeps (after b1 sF) csR = true := by native_decide

theorem exit_b2 : exec b2 sF = some (after b2 sF,
    .call NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.entryLabel) :=
  run_b2.trans (by rw [after_eq run_b2])
theorem ok_b2 : MidOk 1008 32 slots (after b2 sF) = true ∧ WrOk (after b2 sF) [] = true ∧
    (∀ w ∈ (after b2 sF).mem, w.r = 0 ∧ w.off + w.n ≤ 40) ∧
    (after b2 sF).reg .rdi = some (.ptr 0 96) ∧ (after b2 sF).reg .rsi = some (.reg .rbp) ∧
    (after b2 sF).reg .rdx = some (.reg .r14) ∧ (after b2 sF).reg .rcx = some (.lit 4) ∧
    (after b2 sF).reg .r8 = some (.ptr 0 240) ∧ (after b2 sF).reg .r9 = some (.reg .r13) ∧
    (after b2 sF).reg .r12 = some (.ptr 0 96) ∧
    Keeps (after b2 sF) [.rbx, .rbp, .r13, .r15] = true := by native_decide

theorem exit_b3 : exec b3 sF = some (after b3 sF, .cond c3 label_7) :=
  run_b3.trans (by rw [after_eq run_b3]; rfl)
theorem ok_b3 : MidOk 1008 40 slots (after b3 sF) = true ∧ (after b3 sF).mem = [] ∧
    Keeps (after b3 sF) csR = true := by native_decide

theorem exit_b4 : exec b4 sF = some (after b4 sF, .cond (.cmp .eq .W64 half (.lit 0)) label_5) :=
  run_b4.trans (by rw [after_eq run_b4]; rfl)
theorem ok_b4 : MidOk 1008 40 slots (after b4 sF) = true ∧ (after b4 sF).mem = [] ∧
    Keeps (after b4 sF) csR = true ∧ (after b4 sF).reg .rax = some half ∧
    (after b4 sF).reg .r9 = some (.reg .r12) := by native_decide

theorem exit_b5 : exec b5 sF = some (after b5 sF, .fall) :=
  run_b5.trans (by rw [after_eq run_b5])

theorem ok_b5 : MidOk 1008 40 slots (after b5 sF) = true ∧ (after b5 sF).mem = [] ∧
    Keeps (after b5 sF) (.rax :: .r9 :: csR) = true ∧
    (after b5 sF).reg .rcx = some (.ptr 0 256) ∧
    (after b5 sF).reg .rdx = some (.bin .add .W64 (.lit 192)
      (.bin .add .W64 (.ptr 0 40) (.bin .mul .W64
        (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r13) (.lit 2))) (.lit 8)))) := by
  native_decide

theorem exit_b6 : exec b6 swapS = some (after b6 swapS,
    .cond (.not (.cmp .eq .W64 decRax (.lit 0))) label_4) :=
  run_b6.trans (by rw [after_eq run_b6]; rfl)
theorem ok_b6 :
    (∀ w ∈ (after b6 swapS).mem, (w.r = 0 ∨ w.r = 1) ∧ w.off + w.n ≤ 24) ∧
    WordW 0 0 (.load 1 0 8) (after b6 swapS) ∧ WordW 0 8 (.load 1 8 8) (after b6 swapS) ∧
    WordW 0 16 (.load 1 16 8) (after b6 swapS) ∧ WordW 1 0 (.load 0 0 8) (after b6 swapS) ∧
    WordW 1 8 (.load 0 8 8) (after b6 swapS) ∧ WordW 1 16 (.load 0 16 8) (after b6 swapS) ∧
    (after b6 swapS).reg .rcx = some (.bin .add .W64 (.lit 24) (.reg .rcx)) ∧
    (after b6 swapS).reg .rdx = some (.bin .add .W64 (.lit 18446744073709551592) (.reg .rdx)) ∧
    (after b6 swapS).reg .rax = some decRax ∧ Keeps (after b6 swapS) [.rsp, .r9] = true ∧
    Keeps (after b6 swapS) csR = true := by native_decide

theorem exit_b7 : exec b7 busS = some (after b7 busS,
    .call NativeRustcVmX64.Vm.TableWeights.entryLabel) :=
  run_b7.trans (by rw [after_eq run_b7])
theorem ok_b7 : MidOk 1008 32 slots (after b7 busS) = true ∧ WrOk (after b7 busS) [] = true ∧
    (∀ w ∈ (after b7 busS).mem, w.r = 0 ∧ w.off + w.n ≤ 48) ∧
    WordW 0 40 (.load 0 104 8) (after b7 busS) ∧
    (after b7 busS).reg .r12 = some (.load 0 112 8) ∧
    (after b7 busS).reg .r14 = some (.load 0 120 8) ∧
    (after b7 busS).reg .rcx = some (.ite smallPoint (.load 1 142416 8) (.lit 0)) ∧
    (after b7 busS).reg .rdx = some (.ite smallPoint (.bin .add .W64 (.reg .rbx) (.lit 142424)) (.lit 8)) ∧
    (after b7 busS).reg .rdi = some (.reg .r9) ∧ (after b7 busS).reg .rsi = some (.reg .r15) ∧
    (after b7 busS).reg .r8 = some (.ptr 0 240) ∧ (after b7 busS).reg .r9 = some (.reg .r13) ∧
    Keeps (after b7 busS) [.rbx, .rbp, .r13, .r15] = true := by native_decide

theorem exit_b8 : exec b8 sF = some (after b8 sF,
    .call NativeRustcVmX64.Vm.TableTerms.entryLabel) :=
  run_b8.trans (by rw [after_eq run_b8])
theorem ok_b8 : MidOk 1008 0 slots (after b8 sF) = true ∧ WrOk (after b8 sF) [] = true ∧
    (∀ w ∈ (after b8 sF).mem, w.r = 0 ∧ w.off + w.n ≤ 40) ∧
    WordW 0 8 (.reg .rbx) (after b8 sF) ∧ WordW 0 16 (.ptr 0 96) (after b8 sF) ∧
    WordW 0 24 (.load 0 56 8) (after b8 sF) ∧
    (after b8 sF).reg .rdi = some (.ptr 0 64) ∧ (after b8 sF).reg .rsi = some (.reg .rbp) ∧
    (after b8 sF).reg .rdx = some (.load 0 48 8) ∧ (after b8 sF).reg .rcx = some (.ptr 0 240) ∧
    (after b8 sF).reg .r8 = some (.reg .r13) ∧ (after b8 sF).reg .r9 = some (.reg .r15) ∧
    Keeps (after b8 sF) csR = true := by native_decide

theorem exit_b9 : exec b9 tS = some (after b9 tS, .cond termNone label_7) :=
  run_b9.trans (by rw [after_eq run_b9]; rfl)
theorem ok_b9 : MidOk 1008 40 slots (after b9 tS) = true ∧ (after b9 tS).mem = [] ∧
    Keeps (after b9 tS) csR = true := by native_decide

@[expose] def chk : Sym := .bin .or .W64 (.bin .xor .W64 (.reg .r14) (.load 0 88 8))
  (.bin .or .W64 (.bin .xor .W64 (.reg .r12) (.load 0 80 8))
    (.bin .xor .W64 (.load 0 40 8) (.load 0 72 8)))

theorem exit_b10 : exec b10 sF = some (after b10 sF, .jump label_8) :=
  run_b10.trans (by rw [after_eq run_b10])
theorem ok_b10 : MidOk 1008 40 slots (after b10 sF) = true ∧ (after b10 sF).mem = [] ∧
    (after b10 sF).reg .r12 = some (.bin .merge .W8
      (.bin .or .W64 (.bin .xor .W64 (.reg .r12) (.load 0 80 8))
        (.bin .xor .W64 (.load 0 40 8) (.load 0 72 8)))
      (.ite (.cmp .eq .W64 chk (.lit 0)) (.lit 1) (.lit 0))) := by native_decide

theorem exit_b11 : exec b11 sF = some (after b11 sF, .fall) :=
  run_b11.trans (by rw [after_eq run_b11])
theorem ok_b11 : MidOk 1008 40 slots (after b11 sF) = true ∧ (after b11 sF).mem = [] ∧
    (after b11 sF).reg .r12 = some (.lit 0) := by native_decide

theorem exit_b12 : exec b12 sF = some (after b12 sF, .ret (.load 0 1008 8)) :=
  run_b12.trans (by rw [after_eq run_b12])
theorem ok_b12 : EpiOk 1008 slots (after b12 sF) = true ∧ (after b12 sF).mem = [] ∧
    (after b12 sF).reg .rax = some (.un .trunc .W32 (.reg .r12)) := by native_decide

end

end NativeRustcVmX64.Tables.TableSumcheck

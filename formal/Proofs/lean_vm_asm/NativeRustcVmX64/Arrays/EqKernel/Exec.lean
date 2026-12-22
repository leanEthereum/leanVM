module

public import NativeRustcVmX64.Arrays.Common
public import Bridge.NativeRustcVmX64.Code.Vm.EqKernel
public meta import Bridge.NativeRustcVmX64.Code.Vm.EqKernel
public meta import NativeRustcVmX64.Arrays.Common

namespace NativeRustcVmX64.Arrays.EqKernel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.EqKernel NativeRustcVmX64.Field

@[expose] public section

/-- Before the prologue, RSP is at the frame's far end; region 1 is `out[0]`. -/
def outS : SState := init [120, 24] [(.rsp, .ptr 0 112)] [] [] [(.reg .r9, 1, 0)]
def regsS : SState := init []
/-- The two elements touched by the stores after `EW::mul`. -/
def storeS : SState := init [120, 24, 24] [(.rsp, .ptr 0 8)] [] []
  [(.reg .r12, 1, 0), (.bin .add .W64 (.reg .r12) (.reg .rbx), 2, 0)]

def slots : List (Nat × Reg64) :=
  [(104, .rbp), (96, .r15), (88, .r14), (80, .r13), (72, .r12), (64, .rbx)]

def pointEnd : Sym := .bin .add .W64 (.reg .rdi)
  (.bin .mul .W64 (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rcx) (.lit 2))) (.lit 8))

def stepPoint : Sym := .bin .add .W64 (.lit 24) (.reg .r13)
def remaining : Sym := .bin .sub .W64 (.reg .r15) (.lit 1)
def halfBytes : Sym := .bin .add .W64 (.bin .mul .W64 (.reg .r14) (.lit 8))
  (.bin .mul .W64 (.bin .mul .W64 (.reg .r14) (.lit 8)) (.lit 2))

end

set_option Elab.async false

sym_block run_b0 := exec b0 regsS
sym_block run_b1 := exec b1 regsS
sym_block run_b2 := exec b2 outS
sym_block run_b3 := exec b3 (after b2 outS)
sym_block run_b5 := exec b5 (midS 112)
sym_block run_b6 := exec b6 regsS
sym_block run_b7 := exec b7 regsS
sym_block run_b8 := exec b8 (midS 112)
sym_block run_b9 := exec b9 (midS 112)
sym_block run_b10 := exec b10 storeS
sym_block run_b11 := exec b11 regsS
sym_block run_b12 := exec b12 (frameS 0)
sym_block run_b1415 := exec (b14 ++ b15) (midS 112)

public theorem b0_facts : keepsAll regsS (after b0 regsS) (.rdi :: calleeRegs) = true ∧
    (after b0 regsS).reg .rax = some (.lit 1) ∧
    (after b0 regsS).reg .rdx = some (.bin .shl .W64 (.lit 1) (.reg .rsi)) ∧
    (after b0 regsS).reg .rcx = some (.reg .rsi) ∧
    (after b0 regsS).reg .r8 = some (.reg .rcx) ∧
    (after b0 regsS).reg .r9 = some (.reg .rdx) := by native_decide

public theorem b1_facts : keepsAll regsS (after b1 regsS) calleeRegs = true ∧
    (after b1 regsS).reg .rax = some (.lit 0) := by native_decide

public theorem b2_facts : keepsRegs outS (after b2 outS) ( .rsp :: .rax :: .rdx :: calleeRegs) = true ∧
    (∀ w ∈ (after b2 outS).mem, w.r = 1 ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 1 (0 + i) (after b2 outS).mem = some (.lit 1, i)) ∧
    (∀ i < 8, findWrite 1 (0 + 8 + i) (after b2 outS).mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 1 (0 + 16 + i) (after b2 outS).mem = some (.lit 0, i)) := by native_decide

public theorem b3_facts : (∀ p ∈ slots, ∀ i < 8,
      findWrite 0 (p.1 + i) (after b3 (after b2 outS)).mem = some (.reg p.2, i)) ∧
    (∀ w ∈ (after b3 (after b2 outS)).mem,
      (w.r = 0 ∧ w.off + w.n ≤ 112) ∨ (w.r = 1 ∧ w.off + w.n ≤ 24)) ∧
    (after b3 (after b2 outS)).reg .rsp = some (.ptr 0 8) ∧
    (after b3 (after b2 outS)).reg .rbp = some (.ptr 0 40) ∧
    (after b3 (after b2 outS)).reg .r13 = some (.reg .rdi) ∧
    (after b3 (after b2 outS)).reg .r14 = some (.lit 1) ∧
    (after b3 (after b2 outS)).reg .r8 = some (.reg .r8) ∧
    (∀ i < 8, findWrite 0 (8 + i) (after b3 (after b2 outS)).mem = some (.reg .rdx, i)) ∧
    (∀ i < 8, findWrite 0 (16 + i) (after b3 (after b2 outS)).mem = some (.reg .r9, i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) (after b3 (after b2 outS)).mem = some (pointEnd, i)) ∧
    (∀ i < 8, findWrite 0 (32 + i) (after b3 (after b2 outS)).mem = some (.reg .r8, i)) ∧
    (∀ i < 8, findWrite 1 (0 + i) (after b3 (after b2 outS)).mem = some (.lit 1, i)) ∧
    (∀ i < 8, findWrite 1 (0 + 8 + i) (after b3 (after b2 outS)).mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 1 (0 + 16 + i) (after b3 (after b2 outS)).mem = some (.lit 0, i)) := by
  native_decide

public theorem b5_facts : keepsAll (midS 112) (after b5 (midS 112)) [.rbp] = true ∧
    (after b5 (midS 112)).reg .r13 = some stepPoint ∧
    (after b5 (midS 112)).reg .r14 = some (.bin .add .W64 (.reg .r14) (.reg .r14)) ∧
    (after b5 (midS 112)).reg .r8 = some (.load 0 32 8) := by native_decide

public theorem b6_facts : keepsAll regsS (after b6 regsS) [.r8, .rbp, .r13, .r14] = true ∧
    (after b6 regsS).reg .r15 = some (.bin .sub .W64 (.reg .r8) (.reg .r14)) := by native_decide

public theorem b7_facts : keepsAll regsS (after b7 regsS) [.rbp, .r13, .r14] = true ∧
    (after b7 regsS).reg .r15 = some (.ite (.not (.cmp .ult .W64 (.reg .r15) (.reg .r14)))
      (.reg .r14) (.reg .r15)) := by native_decide

public theorem b8_facts : keepsAll (midS 112) (after b8 (midS 112)) [.rbp, .r13, .r14, .r15] = true ∧
    (after b8 (midS 112)).reg .rbx = some halfBytes ∧
    (after b8 (midS 112)).reg .r12 = some (.load 0 16 8) := by native_decide

public theorem b9_facts : (after b9 (midS 112)).reg .rsp = some (.ptr 0 0) ∧
    (∀ w ∈ (after b9 (midS 112)).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b9 (midS 112)).reg .rdi = some (.reg .rbp) ∧
    (after b9 (midS 112)).reg .rsi = some (.reg .r12) ∧
    (after b9 (midS 112)).reg .rdx = some (.reg .r13) ∧
    keepsRegs (midS 112) (after b9 (midS 112)) calleeRegs = true := by native_decide

public theorem b10_facts : keepsRegs storeS (after b10 storeS) [.rsp, .rbx, .rbp, .r13, .r14] = true ∧
    (after b10 storeS).reg .r12 = some (.bin .add .W64 (.lit 24) (.reg .r12)) ∧
    (after b10 storeS).reg .r15 = some remaining ∧
    (∀ w ∈ (after b10 storeS).mem, (w.r = 1 ∧ w.off + w.n ≤ 24) ∨ (w.r = 2 ∧ w.off + w.n ≤ 24)) ∧
    (∀ i < 8, findWrite 1 (0 + i) (after b10 storeS).mem =
      some (.bin .xor .W64 (.load 1 0 8) (.load 0 40 8), i)) ∧
    (∀ i < 8, findWrite 1 (0 + 8 + i) (after b10 storeS).mem =
      some (.bin .xor .W64 (.load 1 8 8) (.load 0 48 8), i)) ∧
    (∀ i < 8, findWrite 1 (0 + 16 + i) (after b10 storeS).mem =
      some (.bin .xor .W64 (.load 1 16 8) (.load 0 56 8), i)) ∧
    (∀ i < 8, findWrite 2 (0 + i) (after b10 storeS).mem = some (.load 0 40 8, i)) ∧
    (∀ i < 8, findWrite 2 (0 + 8 + i) (after b10 storeS).mem = some (.load 0 48 8, i)) ∧
    (∀ i < 8, findWrite 2 (0 + 16 + i) (after b10 storeS).mem = some (.load 0 56 8, i)) := by native_decide

public theorem b11_keeps : keepsAll regsS (after b11 regsS) [.rbp, .r13, .r14] = true := by native_decide

public theorem b12_facts : keepsRegs (frameS 0) (after b12 (frameS 0)) (.rax :: .rdx :: calleeRegs) = true ∧
    (after b12 (frameS 0)).mem = [] ∧ (after b12 (frameS 0)).reg .rsp = some (.ptr 0 8) := by native_decide

public theorem b1415_facts : restores slots 112 (after (b14 ++ b15) (midS 112)) = true ∧
    (after (b14 ++ b15) (midS 112)).mem = [] ∧
    (after (b14 ++ b15) (midS 112)).reg .rax = some (.lit 1) ∧
    (after (b14 ++ b15) (midS 112)).reg .rdx = some (.load 0 8 8) := by native_decide

public theorem slots_ok : ∀ p ∈ slots, 64 ≤ p.1 ∧ p.1 + 8 ≤ 112 := by native_decide
public theorem freeRegs_slots : Arrays.freeRegs slots = [] := by native_decide

end NativeRustcVmX64.Arrays.EqKernel

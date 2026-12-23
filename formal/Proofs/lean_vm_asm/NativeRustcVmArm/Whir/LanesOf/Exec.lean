module

public import NativeRustcVmArm.Whir.MathFrame
public import Bridge.NativeRustcVmArm.Code.Vm.LanesOf
public meta import Bridge.NativeRustcVmArm.Code.Vm.LanesOf
public meta import NativeRustcVmArm.Whir.Common
public meta import NativeRustcVmArm.Whir.MathFrame

/-! Symbolic blocks for the cubic row decoder. -/

namespace NativeRustcVmArm.Whir.LanesOf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.LanesOf

@[expose] public section

def regsS : SState := init [] .sp
def tripleS : SState := init [(24, false), (24, false)] .sp
  [(.X9, .ptr 0 16), (.X10, .ptr 1 16)]
def revS : SState := init [(32, false), (96, false)] .sp
  [(.X13, .ptr 0 16), (.X12, .ptr 1 48)]
def rev1S : SState := init [(8, false), (24, false)] .sp
  [(.X9, .ptr 0 0), (.X8, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 regsS
sym_block run_b1 := exec b1 regsS
sym_block run_b2 := exec b2 regsS
sym_block run_b3 := exec b3 tripleS
sym_block run_b4 := exec b4 regsS
sym_block run_b5 := exec b5 regsS
sym_block run_b6 := exec b6 regsS
sym_block run_b7 := exec b7 regsS
sym_block run_b8 := exec b8 revS
sym_block run_b9 := exec b9 regsS
sym_block run_b10 := exec b10 regsS
sym_block run_b11 := exec b11 rev1S
sym_block run_b12 := exec b12 regsS
sym_block run_b13 := exec b13 regsS

public theorem b0_keeps : keepsRegs regsS (after b0 regsS) (freeRegs []) = true ∧
    (after b0 regsS).mem = [] := by native_decide
public theorem b1_keeps : keepsRegs regsS (after b1 regsS) (freeRegs []) = true ∧
    (after b1 regsS).mem = [] := by native_decide
public theorem b2_keeps : keepsRegs regsS (after b2 regsS) (freeRegs []) = true ∧
    (after b2 regsS).mem = [] := by native_decide
public theorem b3_keeps : keepsRegs tripleS (after b3 tripleS) (freeRegs []) = true ∧
    ∀ w ∈ (after b3 tripleS).mem, w.r = 1 ∧ w.off + w.n ≤ 24 := by native_decide
public theorem b4_keeps : keepsRegs regsS (after b4 regsS) (freeRegs []) = true ∧
    (after b4 regsS).mem = [] := by native_decide
public theorem b5_keeps : keepsRegs regsS (after b5 regsS) (freeRegs []) = true ∧
    (after b5 regsS).mem = [] := by native_decide
public theorem b6_keeps : keepsRegs regsS (after b6 regsS) (freeRegs []) = true ∧
    (after b6 regsS).mem = [] := by native_decide
public theorem b7_keeps : keepsRegs regsS (after b7 regsS) (freeRegs []) = true ∧
    (after b7 regsS).mem = [] := by native_decide
public theorem b8_keeps : keepsRegs revS (after b8 revS) (freeRegs []) = true ∧
    ∀ w ∈ (after b8 revS).mem, w.r = 1 ∧ w.off + w.n ≤ 96 := by native_decide
public theorem b9_keeps : keepsRegs regsS (after b9 regsS) (freeRegs []) = true ∧
    (after b9 regsS).mem = [] := by native_decide
public theorem b10_keeps : keepsRegs regsS (after b10 regsS) (freeRegs []) = true ∧
    (after b10 regsS).mem = [] := by native_decide
public theorem b11_keeps : keepsRegs rev1S (after b11 rev1S) (freeRegs []) = true ∧
    ∀ w ∈ (after b11 rev1S).mem, w.r = 1 ∧ w.off + w.n ≤ 24 := by native_decide
public theorem b12_keeps : keepsRegs regsS (after b12 regsS) (freeRegs []) = true ∧
    (after b12 regsS).mem = [] := by native_decide
public theorem b13_keeps : keepsRegs regsS (after b13 regsS) (freeRegs []) = true ∧
    (after b13 regsS).mem = [] := by native_decide

end NativeRustcVmArm.Whir.LanesOf

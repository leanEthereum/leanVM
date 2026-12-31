module

public import NativeRustcVmArm.Whir.MathFrame
public import Bridge.NativeRustcVmArm.Code.Vm.LanesOf
public meta import Bridge.NativeRustcVmArm.Code.Vm.LanesOf
public meta import NativeRustcVmArm.Whir.Common

/-! Symbolic blocks for the cubic row decoder. -/

namespace NativeRustcVmArm.Whir.LanesOf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.LanesOf

@[expose] public section

def regsS : SState := init [] .sp
def tripleS : SState := init [(24, false), (24, false)] .sp
  [(.X9, .ptr 0 16), (.X10, .ptr 1 16)]
def quadS : SState := init [(32, false), (96, false)] .sp
  [(.X9, .ptr 0 16), (.X10, .ptr 1 48)]
def tailS : SState := init [(8, false), (24, false)] .sp
  [(.X9, .ptr 0 0), (.X10, .ptr 1 16)]
/-- The zero fill's lane address, `x3 + x8`. -/
def zeroAddr : Sym := .bin .add .W64 (.reg .X3) (.reg .X8)
def zeroS : SState := init [(24, false)] .sp (aliases := [(zeroAddr, (0, 0))])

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
sym_block run_b8 := exec b8 regsS
sym_block run_b9 := exec b9 quadS
sym_block run_b10 := exec b10 regsS
sym_block run_b11 := exec b11 regsS
sym_block run_b12 := exec b12 tailS
sym_block run_b13 := exec b13 regsS
sym_block run_b14 := exec b14 regsS
sym_block run_b15 := exec b15 regsS
sym_block run_b16 := exec b16 zeroS
sym_block run_b17 := exec b17 regsS

public theorem b0_keeps : keepsRegs regsS (after b0 regsS) (freeRegs []) = true ∧
    (after b0 regsS).mem = [] := by decide +kernel
public theorem b1_keeps : keepsRegs regsS (after b1 regsS) (freeRegs []) = true ∧
    (after b1 regsS).mem = [] := by decide +kernel
public theorem b2_keeps : keepsRegs regsS (after b2 regsS) (freeRegs []) = true ∧
    (after b2 regsS).mem = [] := by decide +kernel
public theorem b3_keeps : keepsRegs tripleS (after b3 tripleS) (freeRegs []) = true ∧
    ∀ w ∈ (after b3 tripleS).mem, w.r = 1 ∧ w.off + w.n ≤ 24 := by decide +kernel
public theorem b4_keeps : keepsRegs regsS (after b4 regsS) (freeRegs []) = true ∧
    (after b4 regsS).mem = [] := by decide +kernel
public theorem b5_keeps : keepsRegs regsS (after b5 regsS) (freeRegs []) = true ∧
    (after b5 regsS).mem = [] := by decide +kernel
public theorem b6_keeps : keepsRegs regsS (after b6 regsS) (freeRegs []) = true ∧
    (after b6 regsS).mem = [] := by decide +kernel
public theorem b7_keeps : keepsRegs regsS (after b7 regsS) (freeRegs []) = true ∧
    (after b7 regsS).mem = [] := by decide +kernel
public theorem b8_keeps : keepsRegs regsS (after b8 regsS) (freeRegs []) = true ∧
    (after b8 regsS).mem = [] := by decide +kernel
public theorem b9_keeps : keepsRegs quadS (after b9 quadS) (freeRegs []) = true ∧
    ∀ w ∈ (after b9 quadS).mem, w.r = 1 ∧ w.off + w.n ≤ 96 := by decide +kernel
public theorem b10_keeps : keepsRegs regsS (after b10 regsS) (freeRegs []) = true ∧
    (after b10 regsS).mem = [] := by decide +kernel
public theorem b11_keeps : keepsRegs regsS (after b11 regsS) (freeRegs []) = true ∧
    (after b11 regsS).mem = [] := by decide +kernel
public theorem b12_keeps : keepsRegs tailS (after b12 tailS) (freeRegs []) = true ∧
    ∀ w ∈ (after b12 tailS).mem, w.r = 1 ∧ w.off + w.n ≤ 24 := by decide +kernel
public theorem b13_keeps : keepsRegs regsS (after b13 regsS) (freeRegs []) = true ∧
    (after b13 regsS).mem = [] := by decide +kernel
public theorem b14_keeps : keepsRegs regsS (after b14 regsS) (freeRegs []) = true ∧
    (after b14 regsS).mem = [] := by decide +kernel
public theorem b15_keeps : keepsRegs regsS (after b15 regsS) (freeRegs []) = true ∧
    (after b15 regsS).mem = [] := by decide +kernel
public theorem b16_keeps : keepsRegs zeroS (after b16 zeroS) (freeRegs []) = true ∧
    ∀ w ∈ (after b16 zeroS).mem, w.r = 0 ∧ w.off + w.n ≤ 24 := by decide +kernel
public theorem b17_keeps : keepsRegs regsS (after b17 regsS) (freeRegs []) = true ∧
    (after b17 regsS).mem = [] := by decide +kernel

end NativeRustcVmArm.Whir.LanesOf

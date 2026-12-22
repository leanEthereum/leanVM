module

public import NativeRustcVmX64.Arrays.Common
public import Bridge.NativeRustcVmX64.Code.Vm.SumE
public meta import Bridge.NativeRustcVmX64.Code.Vm.SumE
public meta import NativeRustcVmX64.Arrays.Common

namespace NativeRustcVmX64.Arrays.SumE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.SumE NativeRustcVmX64.Field

@[expose] public section

abbrev regsS := init []

def pairS : SState := init [48] [(.r11, .ptr 0 40)]

def tailS : SState := init [24] [] [] []
  [(.bin .add .W64 (.reg .rsi) (.bin .mul .W64
    (.bin .add .W64 (.reg .r9) (.bin .mul .W64 (.reg .r9) (.lit 2))) (.lit 8)), 0, 0)]

def outS : SState := init [8, 24] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)]

def tailLoad : List Directive := b8.take 5

def tailReturn : List Directive := b8.drop 5

end

set_option Elab.async false

sym_block run_b0 := exec b0 regsS
sym_block run_b1 := exec b1 regsS
sym_block run_b2 := exec b2 regsS
sym_block run_b3 := exec b3 regsS
sym_block run_b4 := exec b4 outS
sym_block run_b5 := exec b5 regsS
sym_block run_b6 := exec b6 pairS
sym_block run_b7 := exec b7 regsS
sym_block run_tail := exec tailLoad tailS
sym_block run_return := exec tailReturn outS

public theorem b0_keeps : keepsAll regsS (after b0 regsS) (calleeRegs ++ [.rdi, .rsi, .rdx]) = true := by decide +kernel
public theorem b1_keeps : keepsAll regsS (after b1 regsS) (calleeRegs ++ [.rdi, .rsi, .rdx]) = true := by decide +kernel
public theorem b2_keeps : keepsAll regsS (after b2 regsS) (calleeRegs ++ [.rdi, .rsi, .rdx]) = true := by decide +kernel
public theorem b3_keeps : keepsAll regsS (after b3 regsS) (calleeRegs ++ [.rdi, .rsi, .rdx]) = true := by decide +kernel
public theorem b5_keeps : keepsAll regsS (after b5 regsS) (calleeRegs ++ [.rdi, .rsi, .rdx]) = true := by decide +kernel
public theorem b6_keeps : keepsAll pairS (after b6 pairS) (calleeRegs ++ [.rdi, .rsi, .rdx]) = true := by decide +kernel
public theorem b7_keeps : keepsAll regsS (after b7 regsS) (calleeRegs ++ [.rdi, .rsi, .rdx]) = true := by decide +kernel
public theorem tail_keeps : keepsAll tailS (after tailLoad tailS) (calleeRegs ++ [.rdi, .rsi]) = true := by decide +kernel

end NativeRustcVmX64.Arrays.SumE

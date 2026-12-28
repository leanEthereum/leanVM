module

public import NativeRustcVmX64.Arrays.MultilinearEvalBy.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.MultilinearEvalByOfMultilinearEval
public meta import Bridge.NativeRustcVmX64.Code.Vm.MultilinearEvalByOfMultilinearEval
public meta import NativeRustcVmX64.Arrays.MultilinearEvalBy.Frame

/-! Symbolic certificates for the exact ingested x86-64 cubic multilinear stream. -/

namespace NativeRustcVmX64.Arrays.MleOfMultilinearEval
open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval
  NativeRustcVmX64.Field NativeRustcVmX64.Arrays.MleFrame
open NativeVm.Model

@[expose] public section

abbrev entryS := frameS 1760
abbrev mid := midS 1760
abbrev regsS := init []

def valueIndex : Sym := .bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .rdi) (.lit 2))
def valueAddr : Sym := .bin .add .W64 (.reg .rdx) (.bin .mul .W64 valueIndex (.lit 8))

/-- The selected entry is copied to the result, which also holds the carried value. -/
def copyS : SState := init [24, 24] [(.rbx, .ptr 0 0)] (aliases := [(valueAddr, 1, 0)])
def copyZeroPointS : SState := init [24, 24] [(.rbx, .ptr 0 0), (.rdx, .ptr 1 0)]
def outS : SState := init [24] [(.rbx, .ptr 0 0)]
def flagS : SState := init [1] [(.r14, .ptr 0 0)]

/-- The pairing first clears its flag and materializes `1 + point[k]`, then calls the multiplier. -/
def prep : List Directive := b9.take 8
def firstCall : List Directive := b9.drop 8

def prepS : SState := init [112, 1, 24] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.rbp, .ptr 2 0)]
def sumS : SState := init [1768, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
def pushS : SState := init [112, 1, 24, 24]
  [(.rsp, .ptr 0 8), (.r14, .ptr 1 0), (.r15, .ptr 2 0), (.rbx, .ptr 3 0)]

def outEnv (m s : MachineData) := Env.ofMachine s [(out m, 24)]
def copyEnv (m s : MachineData) (i : Nat) := Env.ofMachine s
  [(out m, 24), (atOff (reg m .rdx) (24 * i), 24)]
def sumEnv (m s : MachineData) := Env.ofMachine s [(fb m, 1768), (out m, 24)]
def pushEnv (m s : MachineData) (k : Nat) := Env.ofMachine s
  [(fb m, 112), (flag m k, 1), (pending m k, 24), (out m, 24)]
def prepEnv (m s : MachineData) (k : Nat) := Env.ofMachine s
  [(fb m, 112), (flag m k, 1), (coord m k, 24)]

end

set_option Elab.async false
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
sym_block run_entry := exec b0 entryS
sym_block run_pointTest := exec b1 regsS
sym_block run_setup := exec b2 mid
sym_block run_indexTest := exec b3 regsS
sym_block run_copy := exec b4 copyS
sym_block run_enter := exec b7 mid
sym_block run_flag := exec b8 flagS
sym_block run_prep := exec prep prepS
sym_block run_firstCall := exec firstCall mid
sym_block run_secondCall := exec b10 mid
sym_block run_sum := exec b11 sumS
sym_block run_finishPair := exec b12 regsS
sym_block run_push := exec b14 pushS
sym_block run_finishPush := exec b15 regsS
sym_block run_zeroPointTest := exec b16 regsS
sym_block run_zeroPointCopy := exec b17 copyZeroPointS
sym_block run_zero := exec b18 outS
sym_block run_return := exec b19 mid

end NativeRustcVmX64.Arrays.MleOfMultilinearEval

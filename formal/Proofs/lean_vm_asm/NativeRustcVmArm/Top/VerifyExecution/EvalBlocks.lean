module

public import NativeRustcVmArm.Top.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyExecution
public meta import Bridge.NativeRustcVmArm.Code.Vm.VerifyExecution

/-! Symbolic runs of the bytecode evaluation call, tag check and value comparison. -/

namespace NativeRustcVmArm.Top.VerifyExecution

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Top NativeRustcVmArm.Vm.VerifyExecution

@[expose] public section

/-- The frame and the working area prefix covering the bus's bytecode claim. -/
def evalS : SState := init [(144, true), (151568, false)] (.ptr 0 0) [(.X21, .ptr 1 0)]

/-- The frame and the bus claim prefix, with X22 pointing into the latter. -/
def cmpS : SState := init [(144, true), (151568, false)] (.ptr 0 0) [(.X22, .ptr 1 149928)]

end

sym_block run_evalCall := exec b19 evalS
sym_block run_evalTag := exec b20 cmpS
sym_block run_cmp0 := exec b21 cmpS
sym_block run_cmp1 := exec b22 cmpS
sym_block run_cmp2 := exec b23 cmpS

end NativeRustcVmArm.Top.VerifyExecution

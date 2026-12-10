module

public import NativeRustcVmArm.Top.Frame
public import NativeRustcVmArm.Code.Vm.VerifyExecution
public meta import NativeRustcVmArm.Code.Vm.VerifyExecution

/-! Symbolic runs of the bytecode evaluation call, tag check and value comparison. -/

namespace NativeRustcVmArm.Top.VerifyExecution

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Top NativeRustcVmArm.Vm.VerifyExecution

@[expose] public section

/-- The frame and the working area prefix covering the bus's bytecode claim. -/
def evalS : SState := init [(112, true), (113288, false)] (.ptr 0 0) [(.X20, .ptr 1 0)]

/-- The frame and the bus claim prefix, with X22 pointing into the latter. -/
def cmpS : SState := init [(112, true), (113288, false)] (.ptr 0 0) [(.X22, .ptr 1 110592)]

end

sym_block run_evalCall := exec b20 evalS
sym_block run_evalTag := exec b21 cmpS
sym_block run_evalCmp := exec b22 cmpS

end NativeRustcVmArm.Top.VerifyExecution

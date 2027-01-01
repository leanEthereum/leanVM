module

public import NativeRustcVmArm.Top.Frame
public import Bridge.NativeRustcVmArm.Code.Vm.VerifyExecution
import NativeRustcVm.Top.Work
public meta import Bridge.NativeRustcVmArm.Code.Vm.VerifyExecution

/-! Symbolic runs of the bytecode evaluation call, tag check and value comparison. -/

namespace NativeRustcVmArm.Top.VerifyExecution

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Top NativeRustcVmArm.Vm.VerifyExecution
open NativeRustcVm.Top (workBytecodePointOff workBytecodeValueOff)

@[expose] public section

/-- The frame and the working area prefix covering the bus's bytecode claim. -/
def evalS : SState := init [(144, true), (lit% (workBytecodeValueOff + 24), false)] (.ptr 0 0) [(.X21, .ptr 1 0)]

/-- The multiple of `4096` below the bytecode point, whose address the code keeps in X22. -/
abbrev evalPage : Nat := lit% (workBytecodePointOff / 4096 * 4096)

/-- The frame and the bus claim prefix, with X22 pointing into the latter. -/
def cmpS : SState := init [(144, true), (lit% (workBytecodeValueOff + 24), false)] (.ptr 0 0)
    [(.X22, .ptr 1 lit% evalPage)]

end

sym_block run_evalCall := exec b17 evalS
sym_block run_evalTag := exec b18 cmpS
sym_block run_cmp0 := exec b19 cmpS
sym_block run_cmp1 := exec b20 cmpS
sym_block run_cmp2 := exec b21 cmpS

end NativeRustcVmArm.Top.VerifyExecution

module

public import NativeRustcVmArm.Top.Assembly.Base
public import NativeRustcVmArm.Program.BlockValue
public import NativeRustcVmArm.Program.Evaluate

/-!
# `Program::evaluate`, placed in `leanvm_verify`'s program

The bytecode's multilinear evaluation, instantiated at its place in `Vm.code` with its callees'
instantiated contracts.
-/

namespace NativeRustcVmArm.Assembly

open NativeRustcArm NativeRustcVmArm.Placement

public section

variable [NativeRustcArm.Host] (hP : VmAsm.Statement.Arm.AllPlaced)
include hP

theorem programBlockValue : Spec (Kraken.label! NativeRustcVmArm.Vm.ProgramBlockValue.entryLabel)
    ProgramBlockValuePre ProgramBlockValuePost :=
  Program.BlockValue.programBlockValue_spec (placed_ProgramBlockValue hP) (kmul hP)

theorem programEvaluate : Spec (Kraken.label! NativeRustcVmArm.Vm.ProgramEvaluate.entryLabel)
    ProgramEvaluatePre ProgramEvaluatePost :=
  Program.Evaluate.programEvaluate_spec (placed_ProgramEvaluate hP) (eqKernelScaled hP)
    (eqEvalFn hP) (programBlockValue hP) (ewMul hP)

end

end NativeRustcVmArm.Assembly

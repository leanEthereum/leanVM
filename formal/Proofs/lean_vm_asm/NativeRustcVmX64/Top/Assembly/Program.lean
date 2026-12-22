module

public import NativeRustcVmX64.Top.Assembly.Base
public import NativeRustcVmX64.Program.Evaluate

/-!
# `Program::evaluate`, placed in `leanvm_verify`'s program

The bytecode's multilinear evaluation, instantiated at its place in `Vm.code` with its callees'
instantiated contracts.
-/

namespace NativeRustcVmX64.Assembly

open NativeRustcX64 NativeRustcVmX64.Placement

public section

variable [Host] (hP : VmAsm.Statement.X64.AllPlaced)
include hP

theorem programEvaluate : Spec (Kraken.label! NativeRustcVmX64.Vm.ProgramEvaluate.entryLabel)
    ProgramEvaluatePre ProgramEvaluatePost :=
  Program.Evaluate.programEvaluate_spec (placed_ProgramEvaluate hP) (eqKernelScaled hP)
    (eqEvalFn hP) (programBlockValue hP) (ewMul hP)

end

end NativeRustcVmX64.Assembly

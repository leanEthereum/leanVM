module

public import NativeRustcVmArm.Top.Assembly.Bus
public import NativeRustcVmArm.Top.Assembly.Ring
public import NativeRustcVmArm.Top.Assembly.Tables
public import NativeRustcVmArm.Top.Assembly.Levels
public import NativeRustcVmArm.Top.Assembly.Program
public import NativeRustcVmArm.KeccakGkr.KeccakPhase
public import NativeRustcVmArm.KeccakGkr.VerifyKeccak
public import NativeRustcVmArm.Top.VerifyExecution

/-!
# `verify_execution`, placed in `leanvm_verify`'s program

`verify_execution`'s contract instantiated at its place in `Vm.code` with its callees' instantiated
contracts.
-/

namespace NativeRustcVmArm.Assembly

open NativeRustcArm NativeRustcVmArm.Placement

public section

variable [NativeRustcArm.Host] (hP : VmAsm.Statement.Arm.AllPlaced)
include hP

theorem verifyKeccak : ∀ a s cs inst output, Spec (label NativeRustcVmArm.Vm.VerifyKeccak.entryLabel)
    (VerifyKeccakPre a s cs inst output) (VerifyKeccakPost a s cs inst output) :=
  KeccakGkr.VerifyKeccak.verifyKeccak_spec (placed_VerifyKeccak hP) (bitLength hP) (grind hP)
    (sampleChallenges hP) (readScalar hP) (readScalars hP) (firstClaim hP) (memcpy hP)
    (verifyLayer hP) (keccakOpen hP) (ewMul hP) (bufEW36Extend hP) (pushClaim hP)
    (sumcheckPlain hP) (mleOfMultilinearEval hP) (dot hP)

theorem keccakPhase : ∀ a s cs layout evals, Spec (label NativeRustcVmArm.Vm.KeccakPhase.entryLabel)
    (KeccakPhasePre a s cs layout evals) (KeccakPhasePost a s cs layout evals) :=
  KeccakGkr.KeccakPhase.keccakPhase_spec (placed_KeccakPhase hP) (memcpy hP) (verifyKeccak hP)

theorem verifyExecution : ∀ a s, Spec (label NativeRustcVmArm.Vm.VerifyExecution.entryLabel)
    (VerifyExecutionPre a s) (VerifyExecutionPost a s) :=
  Top.VerifyExecution.verifyExecution_spec (placed_VerifyExecution hP) (readAnnouncedSizes hP)
    (commitStack hP) (readOod hP) (verifyBusBalance hP) (tablePhase hP)
    (tableColumnClaims hP) (publicInputPhase hP) (keccakPhase hP)
    (ringSwitch hP) (verifyStackedOpening hP) (programEvaluate hP)

end

end NativeRustcVmArm.Assembly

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

theorem verifyKeccak : ∀ a s inst values, Spec (Kraken.label! NativeRustcVmArm.Vm.VerifyKeccak.entryLabel)
    (VerifyKeccakPre a s inst values) (VerifyKeccakPost a s inst values) :=
  KeccakGkr.VerifyKeccak.verifyKeccak_spec (placed_VerifyKeccak hP) (memset hP)
    (sampleChallenges hP) (eqKernel hP) (dot hP) (readScalar hP) (firstClaim hP)
    (memcpy hP) (verifyLayer hP) (keccakOpen hP)

theorem keccakPhase : ∀ a s layout evals, Spec (Kraken.label! NativeRustcVmArm.Vm.KeccakPhase.entryLabel)
    (KeccakPhasePre a s layout evals) (KeccakPhasePost a s layout evals) :=
  KeccakGkr.KeccakPhase.keccakPhase_spec (placed_KeccakPhase hP) (verifyKeccak hP)

theorem verifyExecution : ∀ a s, Spec (Kraken.label! NativeRustcVmArm.Vm.VerifyExecution.entryLabel)
    (VerifyExecutionPre a s) (VerifyExecutionPost a s) :=
  Top.VerifyExecution.verifyExecution_spec (placed_VerifyExecution hP) (readAnnouncedSizes hP)
    (commitStack hP) (readOod hP) (verifyBusBalance hP) (tablePhase hP)
    (tableColumnClaims hP) (publicInputPhase hP) (keccakPhase hP)
    (ringSwitch hP) (verifyStackedOpening hP) (programEvaluate hP)

end

end NativeRustcVmArm.Assembly

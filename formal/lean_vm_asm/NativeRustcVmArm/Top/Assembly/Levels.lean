module

public import NativeRustcVmArm.Top.Assembly.Whir
public import NativeRustcVmArm.Top.Assembly.Openings
public import NativeRustcVmArm.Whir.NextLevel
public import NativeRustcVmArm.Whir.FinalLevel
public import NativeRustcVmArm.Whir.WhirLevels
public import NativeRustcVmArm.Whir.VerifyStackedOpening

/-!
# WHIR's levels, placed in `leanvm_verify`'s program

`next_level`, `final_level`, `whir_levels` and `verify_stacked_opening` (the functions that open
Merkle commitments), instantiated at their places in `Vm.code` with their callees' instantiated
contracts.
-/

namespace NativeRustcVmArm.Assembly

open NativeRustcArm NativeRustcVmArm.Placement

public section

variable [NativeRustcArm.Host] (hP : VmAsm.Statement.Arm.AllPlaced)
include hP

theorem nextLevel :
    ∀ a s level w rounds, Spec (label NativeRustcVmArm.Vm.NextLevel.entryLabel) (NextLevelPre a s level w rounds)
      (NextLevelPost a s level w rounds) :=
  Whir.NextLevel.nextLevel_spec (placed_NextLevel hP) (eachRowNext hP) (glueLevel hP)
    (memcpy hP) (powers hP) (squeeze hP) (grind hP) (queryOpenings hP) (readCommitment hP)
    (readScalar hP) (readScalars hP) (sampleChallenges hP) (sampleQueries hP)

theorem finalLevel : ∀ a s level ba b w rounds, Spec (label NativeRustcVmArm.Vm.FinalLevel.entryLabel)
    (FinalLevelPre a s level ba b w rounds) (FinalLevelPost a s level b w rounds) :=
  Whir.FinalLevel.finalLevel_spec (placed_FinalLevel hP) (readScalars hP) (grind hP)
    (sampleQueries hP) (queryOpenings hP) (memcpy hP) (eachRowFinal hP) (sumcheckPlain hP)
    (bufEW30Extend hP) (basisWEval hP) (gluedEval hP) (ewMul hP) (mleOfMultilinearEval hP)

theorem whirLevels : ∀ a s levels ba b claim, Spec (label NativeRustcVmArm.Vm.WhirLevels.entryLabel)
    (WhirLevelsPre a s levels ba b claim) (WhirLevelsPost a s levels b claim) :=
  Whir.WhirLevels.whirLevels_spec (placed_WhirLevels hP) (foldRounds hP) (nextLevel hP)
    (finalLevel hP)

theorem verifyStackedOpening : ∀ a s layout target coefficients point slices cs z value,
    Spec (label NativeRustcVmArm.Vm.VerifyStackedOpening.entryLabel)
      (VerifyStackedOpeningPre a s layout target coefficients point slices cs z value)
      (VerifyStackedOpeningPost a s layout target coefficients point cs z value) :=
  Whir.VerifyStackedOpening.verifyStackedOpening_spec (placed_VerifyStackedOpening hP)
    (squeeze hP) (powers hP) (ewMul hP) (ladder hP) (memcpy hP) (whirLevels hP)

end

end NativeRustcVmArm.Assembly

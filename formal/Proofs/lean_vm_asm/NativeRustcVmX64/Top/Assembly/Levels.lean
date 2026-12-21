module

public import NativeRustcVmX64.Top.Assembly.Whir
public import NativeRustcVmX64.Top.Assembly.Openings
public import NativeRustcVmX64.Whir.NextLevel
public import NativeRustcVmX64.Whir.FinalLevel
public import NativeRustcVmX64.Whir.WhirLevels
public import NativeRustcVmX64.Whir.VerifyStackedOpening

/-!
# WHIR's levels, placed in `leanvm_verify`'s program

`next_level`, `final_level`, `whir_levels` and `verify_stacked_opening` (the functions that open
Merkle commitments), instantiated at their places in `Vm.code` with their callees' instantiated
contracts.
-/

namespace NativeRustcVmX64.Assembly

open NativeRustcX64 NativeRustcVmX64.Placement

public section

variable [Host] (hP : VmAsm.Statement.X64.AllPlaced)
include hP

theorem nextLevel :
    ∀ a s level w alphas, Spec (Kraken.label! NativeRustcVmX64.Vm.NextLevel.entryLabel)
      (NextLevelPre a s level w alphas) (NextLevelPost a s level w alphas) :=
  Whir.Levels.NL.nextLevel_spec (placed_NextLevel hP) (eachRowNext hP) (glueLevel hP)
    (squeeze hP) (grind hP) (queryOpenings hP) (readCommitment hP)
    (readScalar hP) (sampleChallenges hP) (sampleQueries hP)

theorem finalLevel : ∀ a s level ba b w alphas, Spec (Kraken.label! NativeRustcVmX64.Vm.FinalLevel.entryLabel)
    (FinalLevelPre a s level ba b w alphas) (FinalLevelPost a s level b w alphas) :=
  Whir.Levels.FL.finalLevel_spec (placed_FinalLevel hP) (memset hP) (readScalars hP)
    (grind hP) (sampleQueries hP) (queryOpenings hP) (subspaceTable hP) (memcpy hP)
    (eachRowFinal hP) (sumcheckPlain hP) (bufEW30Extend hP) (basisWEval hP) (gluedEval hP)
    (mleOfMultilinearEval hP) (ewMul hP)

theorem whirLevels : ∀ a s levels ba b claim, Spec (Kraken.label! NativeRustcVmX64.Vm.WhirLevels.entryLabel)
    (WhirLevelsPre a s levels ba b claim) (WhirLevelsPost a s levels b claim) :=
  Whir.Levels.WL.whirLevels_spec (placed_WhirLevels hP) (foldRounds hP) (nextLevel hP)
    (finalLevel hP)

theorem verifyStackedOpening : ∀ a s layout target coefficients point slices cs z value,
    Spec (Kraken.label! NativeRustcVmX64.Vm.VerifyStackedOpening.entryLabel)
      (VerifyStackedOpeningPre a s layout target coefficients point slices cs z value)
      (VerifyStackedOpeningPost a s layout target coefficients point cs z value) :=
  Whir.VerifyStackedOpening.verifyStackedOpening_spec (placed_VerifyStackedOpening hP)
    (squeeze hP) (powers hP) (ewMul hP) (ladder hP) (memcpy hP) (whirLevels hP)

end

end NativeRustcVmX64.Assembly

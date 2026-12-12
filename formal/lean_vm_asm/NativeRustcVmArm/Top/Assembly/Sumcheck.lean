module

public import NativeRustcVmArm.Top.Assembly.Base
public import NativeRustcVmArm.Sumcheck.RoundPoly
public import NativeRustcVmArm.Sumcheck.Plain
public import NativeRustcVmArm.Sumcheck.Gkr
public import NativeRustcVmArm.Sumcheck.Layer
public import NativeRustcVmArm.Sumcheck.ClimbLevel
public import NativeRustcVmArm.Sumcheck.InsD
public import NativeRustcVmArm.Sumcheck.RowsLeaf

/-!
# The sumcheck functions and the openings' helpers, placed in `leanvm_verify`'s program

`TState::sumcheck_round_poly`, the sumcheck instances, `ins_d` and `TState::climb_level`,
instantiated at their places in the host with their callees' instantiated
contracts.
-/

namespace NativeRustcVmArm.Assembly

open NativeRustcArm NativeRustcVmArm.Placement

public section

variable [NativeRustcArm.Host] (hP : VmAsm.Statement.Arm.AllPlaced)
include hP

theorem roundPoly : ∀ a s e, Spec (label NativeRustcVmArm.Vm.TStateSumcheckRoundPoly.entryLabel)
    (RoundPolyPre a s e) (RoundPolyPost a s e) :=
  Sumcheck.RoundPoly.roundPoly_spec (placed_TStateSumcheckRoundPoly hP) (readScalar hP)
    (readScalars hP) (sumE hP) (bitLength hP) (grind hP) (ewMul hP)

theorem sumcheckPlain : ∀ a s, Spec (label NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel)
    (SumcheckPlainPre a s) (SumcheckPlainPost a s) :=
  Sumcheck.Plain.sumcheckPlain_spec (placed_SumcheckOfSumcheckPlain hP) (roundPoly hP)
    (squeeze hP) (polyEval hP)

theorem sumcheckGkr : ∀ a s pt n, Spec (label NativeRustcVmArm.Vm.SumcheckOfGkrStep.entryLabel)
    (SumcheckGkrPre a s pt n) (SumcheckGkrPost a s pt n) :=
  Sumcheck.Gkr.sumcheckGkr_spec (placed_SumcheckOfGkrStep hP) (roundPoly hP) (squeeze hP)
    (polyEval hP)

theorem sumcheckLayer : ∀ a s pt, Spec (label NativeRustcVmArm.Vm.SumcheckOfVerifyLayer.entryLabel)
    (SumcheckLayerPre a s pt) (SumcheckLayerPost a s pt) :=
  Sumcheck.Layer.sumcheckLayer_spec (placed_SumcheckOfVerifyLayer hP) (roundPoly hP)
    (squeeze hP) (polyEval hP)

theorem insD : ∀ ps, Spec (label NativeRustcVmArm.Vm.TranscriptInsD.entryLabel)
    (InsDPre ps) (InsDPost ps) :=
  Sumcheck.InsD.insD_spec (placed_TranscriptInsD hP)

theorem rowsLeaf : ∀ a q rows, Spec (label NativeRustcVmArm.Vm.RowsLeaf.entryLabel)
    (RowsLeafPre a q rows) (RowsLeafPost rows) :=
  Sumcheck.RowsLeaf.rowsLeaf_spec (placed_RowsLeaf hP)

theorem climbLevel : ∀ a s ns, Spec (label NativeRustcVmArm.Vm.TStateClimbLevel.entryLabel)
    (ClimbLevelPre a s ns) (ClimbLevelPost a s ns) :=
  Sumcheck.ClimbLevel.climbLevel_spec (placed_TStateClimbLevel hP) (backDigest hP) (hashPair hP)

end

end NativeRustcVmArm.Assembly

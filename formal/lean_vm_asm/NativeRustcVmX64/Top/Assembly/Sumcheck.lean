module

public import NativeRustcVmX64.Top.Assembly.Base
public import NativeRustcVmX64.Sumcheck.RoundPoly
public import NativeRustcVmX64.Sumcheck.Plain
public import NativeRustcVmX64.Sumcheck.Gkr
public import NativeRustcVmX64.Sumcheck.Layer
public import NativeRustcVmX64.Sumcheck.InsD
public import NativeRustcVmX64.Sumcheck.RowsLeaf
public import NativeRustcVmX64.Sumcheck.ClimbLevel

/-!
# The sumcheck functions and the openings' helpers, placed in `leanvm_verify`'s program

`TState::sumcheck_round_poly`, the sumcheck instances, `ins_d`, `Rows::leaf` and
`TState::climb_level`, instantiated at their places in `Vm.code` with their callees' instantiated
contracts.
-/

namespace NativeRustcVmX64.Assembly

open NativeRustcX64 NativeRustcVmX64.Placement

public section

variable [Host] (hP : VmAsm.Statement.X64.AllPlaced)
include hP

theorem roundPoly : ∀ a s e, Spec (label NativeRustcVmX64.Vm.TStateSumcheckRoundPoly.entryLabel)
    (RoundPolyPre a s e) (RoundPolyPost a s e) :=
  Sumcheck.RoundPoly.roundPoly_spec (placed_TStateSumcheckRoundPoly hP) (readScalar hP)
    (readScalars hP) (sumE hP) (bitLength hP) (grind hP) (ewMul hP)

theorem sumcheckPlain : ∀ a s, Spec (label NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.entryLabel)
    (SumcheckPlainPre a s) (SumcheckPlainPost a s) :=
  Sumcheck.Plain.sumcheckPlain_spec (placed_SumcheckOfSumcheckPlain hP) (roundPoly hP)
    (squeeze hP) (polyEval hP)

theorem sumcheckGkr : ∀ a s pt n, Spec (label NativeRustcVmX64.Vm.SumcheckOfGkrStep.entryLabel)
    (SumcheckGkrPre a s pt n) (SumcheckGkrPost a s pt n) :=
  Sumcheck.Gkr.sumcheckGkr_spec (placed_SumcheckOfGkrStep hP) (roundPoly hP) (squeeze hP)
    (polyEval hP)

theorem sumcheckLayer : ∀ a s pt, Spec (label NativeRustcVmX64.Vm.SumcheckOfVerifyLayer.entryLabel)
    (SumcheckLayerPre a s pt) (SumcheckLayerPost a s pt) :=
  Sumcheck.Layer.sumcheckLayer_spec (placed_SumcheckOfVerifyLayer hP) (roundPoly hP)
    (squeeze hP) (polyEval hP)

theorem insD :
    ∀ ps, Spec (label NativeRustcVmX64.Vm.TranscriptInsD.entryLabel) (InsDPre ps) (InsDPost ps) :=
  Sumcheck.InsD.insD_spec (placed_TranscriptInsD hP)

theorem rowsLeaf : ∀ a q rows, Spec (label NativeRustcVmX64.Vm.RowsLeaf.entryLabel)
    (RowsLeafPre a q rows) (RowsLeafPost rows) :=
  Sumcheck.RowsLeaf.rowsLeaf_spec (placed_RowsLeaf hP)

theorem climbLevel : ∀ a s ns, Spec (label NativeRustcVmX64.Vm.TStateClimbLevel.entryLabel)
    (ClimbLevelPre a s ns) (ClimbLevelPost a s ns) :=
  Sumcheck.ClimbLevel.climbLevel_spec (placed_TStateClimbLevel hP) (backDigest hP) (hashPair hP)

end

end NativeRustcVmX64.Assembly

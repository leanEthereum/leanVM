module

public import NativeRustcVmArm.Top.Assembly.Openings
public import NativeRustcVmArm.Sumcheck.RoundPoly
public import NativeRustcVmArm.Sumcheck.Plain
public import NativeRustcVmArm.Sumcheck.Gkr
public import NativeRustcVmArm.Sumcheck.Layer

/-!
# The sumcheck functions, placed in `leanvm_verify`'s program

`TState::sumcheck_round_poly` and the sumcheck instances, instantiated at their places in the
host with their callees' instantiated contracts.
-/

namespace NativeRustcVmArm.Assembly

open NativeRustcArm NativeRustcVmArm.Placement

public section

variable [NativeRustcArm.Host] (hP : VmAsm.Statement.Arm.AllPlaced)
include hP

theorem roundPoly : ∀ a s c e, Spec (Kraken.label! NativeRustcVmArm.Vm.TStateSumcheckRoundPoly.entryLabel)
    (RoundPolyPre a s c e) (RoundPolyPost a s c e) :=
  Sumcheck.RoundPoly.roundPoly_spec (placed_TStateSumcheckRoundPoly hP) (readScalar hP)
    (readScalars hP) (sumE hP) (ewMul hP)

theorem sumcheckPlain : ∀ a s c, Spec (Kraken.label! NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel)
    (SumcheckPlainPre a s c) (SumcheckPlainPost a s c) :=
  Sumcheck.Plain.sumcheckPlain_spec (placed_SumcheckOfSumcheckPlain hP) (roundPoly hP)
    (squeeze hP) (polyEval hP) (memset hP)

theorem sumcheckGkr : ∀ a s c pt, Spec (Kraken.label! NativeRustcVmArm.Vm.SumcheckOfGkrStep.entryLabel)
    (SumcheckGkrPre a s c pt) (SumcheckGkrPost a s c pt) :=
  Sumcheck.Gkr.sumcheckGkr_spec (placed_SumcheckOfGkrStep hP) (memset hP) (roundPoly hP)
    (squeeze hP) (polyEval hP)

theorem sumcheckLayer : ∀ a s c pt, Spec (Kraken.label! NativeRustcVmArm.Vm.SumcheckOfVerifyLayer.entryLabel)
    (SumcheckLayerPre a s c pt) (SumcheckLayerPost a s c pt) :=
  Sumcheck.Layer.sumcheckLayer_spec (placed_SumcheckOfVerifyLayer hP) (memset hP) (roundPoly hP)
    (squeeze hP) (polyEval hP)

end

end NativeRustcVmArm.Assembly

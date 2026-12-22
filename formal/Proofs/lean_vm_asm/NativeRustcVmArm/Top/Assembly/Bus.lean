module

public import NativeRustcVmArm.Top.Assembly.Layout
public import NativeRustcVmArm.Top.Assembly.Sumcheck
public import NativeRustcVmArm.Bus.Fingerprints
public import NativeRustcVmArm.Bus.BlockForm
public import NativeRustcVmArm.Bus.BytecodeShare
public import NativeRustcVmArm.Bus.GkrStep
public import NativeRustcVmArm.Bus.GkrLayers
public import NativeRustcVmArm.Bus.VerifyGkr
public import NativeRustcVmArm.Bus.BusLayout
public import NativeRustcVmArm.Bus.VerifyBusBalance
public import NativeRustcVmArm.Bus.AccumulateSide

/-!
# The bus's functions, placed in `leanvm_verify`'s program

Those of `bus.rs` proved so far, instantiated at their places in `Vm.code` with their callees'
instantiated contracts.
-/

namespace NativeRustcVmArm.Assembly

open NativeRustcArm NativeRustcVmArm.Placement

public section

variable [NativeRustcArm.Host] (hP : VmAsm.Statement.Arm.AllPlaced)
include hP

theorem fingerprints : Spec (Kraken.label! NativeRustcVmArm.Vm.Fingerprints.entryLabel) FingerprintsPre FingerprintsPost :=
  Bus.Fingerprints.fingerprints_spec (placed_Fingerprints hP) (dot hP)

theorem blockForm : Spec (Kraken.label! NativeRustcVmArm.Vm.BlockForm.entryLabel) BlockFormPre BlockFormPost :=
  Bus.BlockForm.blockForm_spec (placed_BlockForm hP) (memcpy hP) (formTerms hP) (formBufAddScaled hP)

theorem bytecodeShare :
    ∀ a s, Spec (Kraken.label! NativeRustcVmArm.Vm.BytecodeShare.entryLabel) (BytecodeSharePre a s) (BytecodeSharePost a s) :=
  fun a _ ↦ Bus.BytecodeShare.bytecodeShare_spec (placed_BytecodeShare hP) (readScalar hP a)
    (memset hP) (sumcheckPlain hP a) (eqKernel hP) (dot hP) (ewMul hP)

theorem gkrStep : ∀ a s g, Spec (Kraken.label! NativeRustcVmArm.Vm.GkrStep.entryLabel) (GkrStepPre a s g) (GkrStepPost a s g) :=
  fun a _ _ ↦ Bus.GkrStep.gkrStep_spec (placed_GkrStep hP)
    (squeeze hP) (polyEval hP) (sumcheckGkr hP a) (memset hP) (readScalars hP a)
    (prodE hP) (sampleChallenges hP a) (mleOfMultilinearEval hP)

theorem gkrLayers :
    ∀ a s g, Spec (Kraken.label! NativeRustcVmArm.Vm.GkrLayers.entryLabel) (GkrLayersPre a s g) (GkrLayersPost a s g) :=
  fun a _ _ ↦ Bus.GkrLayers.gkrLayers_spec (placed_GkrLayers hP) (gkrStep hP a)

theorem verifyGkr : ∀ a s, Spec (Kraken.label! NativeRustcVmArm.Vm.VerifyGkrGrandProducts.entryLabel) (VerifyGkrPre a s) (VerifyGkrPost a s) :=
  fun a _ ↦ Bus.VerifyGkr.verifyGkr_spec (placed_VerifyGkrGrandProducts hP) (readScalar hP a)
    (gkrLayers hP a)

theorem busLayout : ∀ L bl, Spec (Kraken.label! NativeRustcVmArm.Vm.BusLayout.entryLabel) (BusLayoutPre L bl) (BusLayoutPost L bl) :=
  fun _ _ ↦ Bus.BusLayout.busLayout_spec (placed_BusLayout hP) (memset hP) (memcpy hP)
    (stackOffsets hP)

theorem accumulateSide : ∀ L rows bl F SL, Spec (Kraken.label! NativeRustcVmArm.Vm.AccumulateSide.entryLabel)
    (AccumulateSidePre L rows bl F SL) (AccumulateSidePost L rows bl F SL) :=
  fun _ _ _ _ _ ↦ Bus.AccumulateSide.accumulateSide_spec (placed_AccumulateSide hP) (eqEvalFn hP) (ewMul hP)
    (blockForm hP) (formBufAddScaled hP) (paddingWeight hP) (evaluate hP)

theorem verifyBusBalance : ∀ a s L, Spec (Kraken.label! NativeRustcVmArm.Vm.VerifyBusBalance.entryLabel) (VerifyBusBalancePre a s L)
    (VerifyBusBalancePost a s L) :=
  Bus.VerifyBusBalance.verifyBusBalance_spec (placed_VerifyBusBalance hP) (busLayout hP)
    (memcpy hP) (memset hP) (sampleChallenges hP) (squeeze hP) (verifyGkr hP)
    (readScalars hP) (readScalar hP) (pushClaim hP) (bytecodeShare hP)
    (bufEW67Extend hP) (indexMleFrom hP) (kpow hP) (fingerprints hP) (accumulateSide hP) (bufEW63Extend hP)

end

end NativeRustcVmArm.Assembly

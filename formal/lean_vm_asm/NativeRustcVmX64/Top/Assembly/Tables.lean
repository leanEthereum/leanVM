module

public import NativeRustcVmX64.Top.Assembly.Layout
public import NativeRustcVmX64.Top.Assembly.Sumcheck
public import NativeRustcVmX64.Tables.TableWeights
public import NativeRustcVmX64.Tables.ColumnClaims
public import NativeRustcVmX64.Tables.TablePhase
public import NativeRustcVmX64.Tables.PublicInputPhase
public import NativeRustcVmX64.Tables.TableTerms
public import NativeRustcVmX64.Tables.TableSumcheck
public import NativeRustcVmX64.KeccakGkr.KeccakPi
public import NativeRustcVmX64.KeccakGkr.LinearTranspose
public import NativeRustcVmX64.KeccakGkr.InstanceWeights
public import NativeRustcVmX64.KeccakGkr.SlotWeights
public import NativeRustcVmX64.KeccakGkr.FirstClaim
public import NativeRustcVmX64.KeccakGkr.KeccakOpen
public import NativeRustcVmX64.KeccakGkr.VerifyKeccak
public import NativeRustcVmX64.KeccakGkr.VerifyLayer

/-!
# Tables and Keccak helpers, placed in `leanvm_verify`'s program

The functions are instantiated at their places in `Vm.code` with their proved callees.
-/

namespace NativeRustcVmX64.Assembly

open NativeRustcX64 NativeRustcVmX64.Placement

public section

variable [Host] (hP : VmAsm.Statement.X64.AllPlaced)
include hP

theorem tableWeights : Spec (label NativeRustcVmX64.Vm.TableWeights.entryLabel) TableWeightsPre TableWeightsPost :=
  Tables.TableWeights.table_weights_spec (placed_TableWeights hP) (ewMul hP)

theorem publicInputPhase :
    ∀ a s L pub cs, Spec (label NativeRustcVmX64.Vm.PublicInputPhase.entryLabel) (PublicInputPhasePre a s L pub cs)
      (PublicInputPhasePost a s L pub cs) :=
  fun _ _ _ _ _ ↦ Tables.PublicInputPhase.publicInputPhase_spec (placed_PublicInputPhase hP)
    (squeeze hP) (layoutWPlacement hP) (mleOfMultilinearEval hP) (pushClaim hP)

theorem tableColumnClaims : ∀ ev cs, Spec (label NativeRustcVmX64.Vm.TableColumnClaims.entryLabel)
    (TableColumnClaimsPre ev cs) (TableColumnClaimsPost ev cs) :=
  fun _ _ ↦ Tables.ColumnClaims.tableColumnClaims_spec (placed_TableColumnClaims hP)
    (pushClaim hP)

theorem tableTerms : ∀ a s heights forms, Spec (label NativeRustcVmX64.Vm.TableTerms.entryLabel)
    (TableTermsPre a s heights forms) (TableTermsPost a s heights forms) :=
  fun _ _ _ _ ↦ Tables.TableTerms.tableTerms_spec (placed_TableTerms hP) (readScalars hP)
    (constraintsW hP) (dot hP) (evaluate hP) (bufEW30Extend hP) (ewMul hP)

theorem tableSumcheck :
    ∀ a s heights bus, Spec (label NativeRustcVmX64.Vm.TableSumcheck.entryLabel) (TableSumcheckPre a s heights bus)
      (TableSumcheckPost a s heights bus) :=
  fun _ _ _ _ ↦ Tables.TableSumcheck.tableSumcheck_spec (placed_TableSumcheck hP)
    (sumcheckPlain hP) (tableWeights hP) (tableTerms hP)

theorem tablePhase :
    ∀ a s L bus, Spec (label NativeRustcVmX64.Vm.TablePhase.entryLabel) (TablePhasePre a s L bus)
      (TablePhasePost a s L bus) :=
  fun _ _ _ _ ↦ Tables.TablePhase.tablePhase_spec (placed_TablePhase hP) (bitLength hP)
    (grind hP) (squeeze hP) (powers hP) (dot hP) (tableSumcheck hP)

theorem keccakPi : Spec (label NativeRustcVmX64.Vm.KeccakPi.entryLabel) KeccakPiPre KeccakPiPost :=
  KeccakGkr.KeccakPi.keccakPi_spec (placed_KeccakPi hP)

theorem linearTranspose : ∀ ws, Spec (label NativeRustcVmX64.Vm.LinearTranspose.entryLabel)
    (LinearTransposePre ws) (LinearTransposePost ws) :=
  KeccakGkr.LinearTranspose.linearTranspose_spec (placed_LinearTranspose hP) (keccakPi hP)

theorem instanceWeights : Spec (label NativeRustcVmX64.Vm.InstanceWeights.entryLabel) InstanceWeightsPre InstanceWeightsPost :=
  KeccakGkr.InstanceWeights.instanceWeights_spec (placed_InstanceWeights hP) (powers hP) (memcpy hP)

theorem slotWeights : ∀ segment weights slots, Spec (label NativeRustcVmX64.Vm.SlotWeights.entryLabel)
    (SlotWeightsPre segment weights slots) (SlotWeightsPost segment weights slots) := by
  apply KeccakGkr.SlotWeights.slotWeights_spec (placed_SlotWeights hP)
  all_goals first | exact eqKernel hP | exact ewMul hP

theorem firstClaim : ∀ inst segment outputWeights, Spec (label NativeRustcVmX64.Vm.FirstClaim.entryLabel)
    (FirstClaimPre inst segment outputWeights) (FirstClaimPost inst segment outputWeights) := by
  apply KeccakGkr.FirstClaim.firstClaim_spec (placed_FirstClaim hP)
  all_goals first | exact eqKernel hP | exact ewMul hP | exact bufEW30Extend hP | exact memcpy hP

theorem keccakOpen : ∀ a s inst first claim inputWeights,
    Spec (label NativeRustcVmX64.Vm.KeccakOpen.entryLabel)
      (KeccakOpenPre a s inst first claim inputWeights)
      (KeccakOpenPost a s inst first claim inputWeights) := by
  apply KeccakGkr.KeccakOpen.keccakOpen_spec (placed_KeccakOpen hP)
  all_goals first
    | exact bitLength hP
    | exact grind hP
    | exact squeeze hP
    | exact ewMul hP
    | exact sumcheckPlain hP
    | exact readScalars hP
    | exact eqKernel hP
    | exact slotWeights hP
    | exact mleOfMultilinearEval hP
    | exact eqEval hP
    | exact dot hP

theorem verifyLayer : ∀ a s c, Spec (label NativeRustcVmX64.Vm.VerifyLayer.entryLabel) (VerifyLayerPre a s c)
    (VerifyLayerPost a s c) :=
  KeccakGkr.VerifyLayer.verifyLayer_spec (placed_VerifyLayer hP) (bitLength hP)
    (bufEW30Extend hP) (dot hP) (ewMul hP) (eqKernel hP) (eqKernelScaled hP) (scaledFill hP)
    (scaledMul hP) (instanceWeights hP)
    (linearTranspose hP) (memcpy hP) (polyEval hP) (squeeze hP) (sumE hP) (sumcheckPlain hP)
    (sumcheckLayer hP) (grind hP) (readScalars hP)

theorem verifyKeccak : ∀ a s inst values, Spec (label NativeRustcVmX64.Vm.VerifyKeccak.entryLabel)
    (VerifyKeccakPre a s inst values) (VerifyKeccakPost a s inst values) := by
  apply KeccakGkr.VerifyKeccak.verifyKeccak_spec (placed_VerifyKeccak hP)
  all_goals first
    | exact sampleChallenges hP
    | exact eqKernel hP
    | exact dot hP
    | exact bitLength hP
    | exact grind hP
    | exact readScalar hP
    | exact firstClaim hP
    | exact memcpy hP
    | exact verifyLayer hP
    | exact keccakOpen hP

end

end NativeRustcVmX64.Assembly

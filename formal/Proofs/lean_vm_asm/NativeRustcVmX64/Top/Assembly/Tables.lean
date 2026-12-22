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

theorem tableWeights : Spec (Kraken.label! NativeRustcVmX64.Vm.TableWeights.entryLabel) TableWeightsPre TableWeightsPost :=
  Tables.TableWeights.table_weights_spec (placed_TableWeights hP) (ewMul hP) (memcpy hP)

theorem publicInputPhase :
    ∀ a s L pub cs, Spec (Kraken.label! NativeRustcVmX64.Vm.PublicInputPhase.entryLabel) (PublicInputPhasePre a s L pub cs)
      (PublicInputPhasePost a s L pub cs) :=
  fun _ _ _ _ _ ↦ Tables.PublicInputPhase.publicInputPhase_spec (placed_PublicInputPhase hP)
    (squeeze hP) (memset hP) (layoutWPlacement hP) (mleOfMultilinearEval hP) (pushClaim hP)

theorem tableColumnClaims : ∀ ev cs, Spec (Kraken.label! NativeRustcVmX64.Vm.TableColumnClaims.entryLabel)
    (TableColumnClaimsPre ev cs) (TableColumnClaimsPost ev cs) :=
  fun _ _ ↦ Tables.ColumnClaims.tableColumnClaims_spec (placed_TableColumnClaims hP)
    (pushClaim hP)

theorem tableTerms : ∀ a s heights forms, Spec (Kraken.label! NativeRustcVmX64.Vm.TableTerms.entryLabel)
    (TableTermsPre a s heights forms) (TableTermsPost a s heights forms) :=
  fun _ _ _ _ ↦ Tables.TableTerms.tableTerms_spec (placed_TableTerms hP) (readScalars hP)
    (dot hP) (evaluate hP) (bufEW30Extend hP) (ewMul hP)

theorem tableSumcheck :
    ∀ a s heights bus, Spec (Kraken.label! NativeRustcVmX64.Vm.TableSumcheck.entryLabel) (TableSumcheckPre a s heights bus)
      (TableSumcheckPost a s heights bus) :=
  fun _ _ _ _ ↦ Tables.TableSumcheck.tableSumcheck_spec (placed_TableSumcheck hP)
    (memset hP) (sumcheckPlain hP) (tableWeights hP) (tableTerms hP)

theorem tablePhase :
    ∀ a s L bus, Spec (Kraken.label! NativeRustcVmX64.Vm.TablePhase.entryLabel) (TablePhasePre a s L bus)
      (TablePhasePost a s L bus) :=
  fun _ _ _ _ ↦ Tables.TablePhase.tablePhase_spec (placed_TablePhase hP)
    (squeeze hP) (powers hP) (dot hP) (tableSumcheck hP)

theorem keccakPi : Spec (Kraken.label! NativeRustcVmX64.Vm.KeccakPi.entryLabel) KeccakPiPre KeccakPiPost :=
  KeccakGkr.KeccakPi.keccakPi_spec (placed_KeccakPi hP)

theorem linearTranspose : ∀ ws, Spec (Kraken.label! NativeRustcVmX64.Vm.LinearTranspose.entryLabel)
    (LinearTransposePre ws) (LinearTransposePost ws) :=
  KeccakGkr.LinearTranspose.linearTranspose_spec (placed_LinearTranspose hP) (keccakPi hP)

theorem instanceWeights : Spec (Kraken.label! NativeRustcVmX64.Vm.InstanceWeights.entryLabel) InstanceWeightsPre InstanceWeightsPost :=
  KeccakGkr.InstanceWeights.instanceWeights_spec (placed_InstanceWeights hP) (powers hP)
    (memcpy hP) (memset hP)

theorem slotWeights : ∀ segment weights slots, Spec (Kraken.label! NativeRustcVmX64.Vm.SlotWeights.entryLabel)
    (SlotWeightsPre segment weights slots) (SlotWeightsPost segment weights slots) :=
  KeccakGkr.SlotWeights.slotWeights_spec (placed_SlotWeights hP) (eqKernel hP) (ewMul hP)

theorem firstClaim : ∀ inst segment outputWeights, Spec (Kraken.label! NativeRustcVmX64.Vm.FirstClaim.entryLabel)
    (FirstClaimPre inst segment outputWeights) (FirstClaimPost inst segment outputWeights) :=
  KeccakGkr.FirstClaim.firstClaim_spec (placed_FirstClaim hP) (eqKernel hP) (ewMul hP)
    (bufEW30Extend hP) (memcpy hP) (kmul hP) (memset hP)

theorem keccakOpen : ∀ a s inst first claim inputWeights,
    Spec (Kraken.label! NativeRustcVmX64.Vm.KeccakOpen.entryLabel)
      (KeccakOpenPre a s inst first claim inputWeights)
      (KeccakOpenPost a s inst first claim inputWeights) :=
  KeccakGkr.KeccakOpen.keccakOpen_spec (placed_KeccakOpen hP) (squeeze hP) (ewMul hP)
    (sumcheckPlain hP) (readScalars hP) (eqKernel hP) (slotWeights hP) (mleOfMultilinearEval hP)
    (eqEval hP) (dot hP) (kmul hP)

theorem verifyLayer : ∀ a s c, Spec (Kraken.label! NativeRustcVmX64.Vm.VerifyLayer.entryLabel) (VerifyLayerPre a s c)
    (VerifyLayerPost a s c) :=
  KeccakGkr.VerifyLayer.verifyLayer_spec (placed_VerifyLayer hP) (memset hP) (readScalars hP)
    (ewMul hP) (eqKernel hP) (sumE hP) (squeeze hP) (ewSquare hP) (instanceWeights hP)
    (polyEval hP) (sumcheckLayer hP) (sumcheckPlain hP) (dot hP) (linearTranspose hP) (memcpy hP)
    (bufEW30Extend hP)

theorem verifyKeccak : ∀ a s inst values, Spec (Kraken.label! NativeRustcVmX64.Vm.VerifyKeccak.entryLabel)
    (VerifyKeccakPre a s inst values) (VerifyKeccakPost a s inst values) :=
  KeccakGkr.VerifyKeccak.verifyKeccak_spec (placed_VerifyKeccak hP) (memset hP) (sampleChallenges hP)
    (eqKernel hP) (dot hP) (readScalar hP) (firstClaim hP) (memcpy hP) (verifyLayer hP) (keccakOpen hP)

end

end NativeRustcVmX64.Assembly

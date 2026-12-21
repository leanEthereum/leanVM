module

public import NativeRustcVmArm.Top.Assembly.Layout
public import NativeRustcVmArm.Top.Assembly.Sumcheck
public import NativeRustcVmArm.Whir.QueryBits
public import NativeRustcVmArm.Whir.SampleQueries
public import NativeRustcVmArm.Whir.GlueLevel.Spec
public import NativeRustcVmArm.Whir.LanesOf
public import NativeRustcVmArm.Whir.FoldRow
public import NativeRustcVmArm.Whir.NovelEval
public import NativeRustcVmArm.Whir.SubspaceAtTable
public import NativeRustcVmArm.Whir.SubspaceTable
public import NativeRustcVmArm.Whir.EachRowOfFinalLevel.Spec
public import NativeRustcVmArm.Whir.EachRowOfNextLevel.Spec
public import NativeRustcVmArm.Whir.FoldRounds
public import NativeRustcVmArm.Top.Assembly.Ring
public import NativeRustcVmArm.Whir.BasisWEval
public import NativeRustcVmArm.Whir.InducedWeight
public import NativeRustcVmArm.Whir.GluedEval

/-!
# WHIR, placed in `leanvm_verify`'s program

The plain fold sumcheck, row folds, glued claims and basis evaluation, instantiated at their
places in `Vm.code` with their callees' instantiated contracts.
-/

namespace NativeRustcVmArm.Assembly

open NativeRustcArm NativeRustcVmArm.Placement

public section

variable [NativeRustcArm.Host] (hP : VmAsm.Statement.Arm.AllPlaced)
include hP

theorem queryBits : Spec (Kraken.label! NativeRustcVmArm.Vm.QueryBits.entryLabel) QueryBitsPre QueryBitsPost :=
  Whir.QueryBits.queryBits_spec (placed_QueryBits hP)

theorem sampleQueries :
    ∀ a s, Spec (Kraken.label! NativeRustcVmArm.Vm.SampleQueries.entryLabel) (SampleQueriesPre a s) (SampleQueriesPost a s) :=
  Whir.SampleQueries.sampleQueries_spec (placed_SampleQueries hP) (squeeze hP) (queryBits hP)

theorem glueLevel : ∀ s p qs, Spec (Kraken.label! NativeRustcVmArm.Vm.GlueLevel.entryLabel)
    (GlueLevelPre s p qs) (GlueLevelPost s p qs) :=
  Whir.GlueLevel.glueLevel_spec (placed_GlueLevel hP) (ewMul hP) (ewSquare hP)

theorem lanesOf : Spec (Kraken.label! NativeRustcVmArm.Vm.LanesOf.entryLabel) LanesOfPre LanesOfPost :=
  Whir.LanesOf.lanesOf_spec (placed_LanesOf hP)

theorem foldRow : Spec (Kraken.label! NativeRustcVmArm.Vm.FoldRow.entryLabel) FoldRowPre FoldRowPost :=
  Whir.FoldRow.foldRow_spec (placed_FoldRow hP) (ewMul hP)

theorem novelEval : Spec (Kraken.label! NativeRustcVmArm.Vm.NovelEval.entryLabel) NovelEvalPre NovelEvalPost :=
  Whir.NovelEval.novelEval_spec (placed_NovelEval hP) (kmul hP) (memset hP)

theorem subspaceAtTable : Spec (Kraken.label! NativeRustcVmArm.Vm.SubspaceAtTable.entryLabel) SubspaceAtTablePre
    SubspaceAtTablePost :=
  Whir.SubspaceAtTable.subspaceAtTable_spec (placed_SubspaceAtTable hP) (kmul hP) (ksquare hP)
    (memset hP) (memcpy hP)

theorem subspaceTable : Spec (Kraken.label! NativeRustcVmArm.Vm.SubspaceTable.entryLabel) SubspaceTablePre SubspaceTablePost :=
  Whir.SubspaceTable.subspaceTable_spec (placed_SubspaceTable hP) (kmul hP) (ksquare hP)
    (kinv hP) (memset hP) (memcpy hP)

theorem eachRowFinal : ∀ a q rows mu, Spec (Kraken.label! NativeRustcVmArm.Vm.EachRowOfFinalLevel.entryLabel)
    (EachRowFinalPre a q rows mu) (EachRowFinalPost rows mu) :=
  fun a q rows mu ↦ Whir.EachRowOfFinalLevel.eachRowFinal_spec (placed_EachRowOfFinalLevel hP)
    (memset hP) (lanesOf hP) (foldRow hP) (subspaceAtTable hP) (novelEval hP)
    a q rows mu (rowsLeaf hP a q rows)

theorem eachRowNext : ∀ a q rows, Spec (Kraken.label! NativeRustcVmArm.Vm.EachRowOfNextLevel.entryLabel)
    (EachRowNextPre a q rows) (EachRowNextPost rows) :=
  fun a q rows ↦ Whir.EachRowOfNextLevel.eachRowNext_spec (placed_EachRowOfNextLevel hP)
    (memset hP) (lanesOf hP) (foldRow hP) (ewMul hP) a q rows (rowsLeaf hP a q rows)

theorem foldRounds :
    ∀ a s w, Spec (Kraken.label! NativeRustcVmArm.Vm.FoldRounds.entryLabel) (FoldRoundsPre a s w) (FoldRoundsPost a s w) :=
  Whir.FoldRounds.foldRounds_spec (placed_FoldRounds hP) (sumcheckPlain hP)

theorem basisWEval :
    ∀ ba b, Spec (Kraken.label! NativeRustcVmArm.Vm.BasisWEval.entryLabel) (BasisWEvalPre ba b) (BasisWEvalPost b) :=
  Whir.BasisWEval.basisWEval_spec (placed_BasisWEval hP) (layoutWPlacement hP)
    (ringClaimWeight hP) (columnWeight hP) (eqEval hP) (ewMul hP)

theorem inducedWeight : Spec (Kraken.label! NativeRustcVmArm.Vm.InducedWeight.entryLabel) InducedWeightPre InducedWeightPost :=
  Whir.InducedWeight.inducedWeight_spec (placed_InducedWeight hP) (subspaceTable hP)
    (memcpy hP) (subspaceAtTable hP) (kmul hP) (ewMul hP)

theorem gluedEval : ∀ g, Spec (Kraken.label! NativeRustcVmArm.Vm.GluedEval.entryLabel) (GluedEvalPre g) (GluedEvalPost g) :=
  Whir.GluedEval.gluedEval_spec (placed_GluedEval hP) (eqEval hP) (inducedWeight hP) (ewMul hP) (ewSquare hP)

end

end NativeRustcVmArm.Assembly

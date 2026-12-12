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
public import NativeRustcVmArm.Whir.FoldRound
public import NativeRustcVmArm.Whir.FoldRounds
public import NativeRustcVmArm.Top.Assembly.Ring
public import NativeRustcVmArm.Whir.BasisWEval
public import NativeRustcVmArm.Whir.InducedWeight
public import NativeRustcVmArm.Whir.GluedEval

/-!
# WHIR, placed in `leanvm_verify`'s program

`query_bits`, `sample_queries`, `glue_level`, the row folds (`each_row`), the fold rounds, the
basis weights and the glued evaluation, instantiated at their places in `Vm.code` with their callees'
instantiated contracts.
-/

namespace NativeRustcVmArm.Assembly

open NativeRustcArm NativeRustcVmArm.Placement

public section

variable [NativeRustcArm.Host] (hP : VmAsm.Statement.Arm.AllPlaced)
include hP

theorem queryBits : Spec (label NativeRustcVmArm.Vm.QueryBits.entryLabel) QueryBitsPre QueryBitsPost :=
  Whir.QueryBits.queryBits_spec (placed_QueryBits hP)

theorem sampleQueries :
    ∀ a s, Spec (label NativeRustcVmArm.Vm.SampleQueries.entryLabel) (SampleQueriesPre a s) (SampleQueriesPost a s) :=
  Whir.SampleQueries.sampleQueries_spec (placed_SampleQueries hP) (squeeze hP) (queryBits hP)

theorem glueLevel : ∀ s, Spec (label NativeRustcVmArm.Vm.GlueLevel.entryLabel) (GlueLevelPre s) (GlueLevelPost s) :=
  Whir.GlueLevel.glueLevel_spec (placed_GlueLevel hP) (ewMul hP) (ewSquare hP) (bufEW30Extend hP)
    (bufU64x230Extend hP) (bufEW230Extend hP)

theorem lanesOf : Spec (label NativeRustcVmArm.Vm.LanesOf.entryLabel) LanesOfPre LanesOfPost :=
  Whir.LanesOf.lanesOf_spec (placed_LanesOf hP)

theorem foldRow : Spec (label NativeRustcVmArm.Vm.FoldRow.entryLabel) FoldRowPre FoldRowPost :=
  Whir.FoldRow.foldRow_spec (placed_FoldRow hP) (kmul hP) (ewMul hP)

theorem novelEval : Spec (label NativeRustcVmArm.Vm.NovelEval.entryLabel) NovelEvalPre NovelEvalPost :=
  Whir.NovelEval.novelEval_spec (placed_NovelEval hP) (kmul hP) (memset hP)

theorem subspaceAtTable : Spec (label NativeRustcVmArm.Vm.SubspaceAtTable.entryLabel) SubspaceAtTablePre
    SubspaceAtTablePost :=
  Whir.SubspaceAtTable.subspaceAtTable_spec (placed_SubspaceAtTable hP) (kmul hP) (ksquare hP)
    (memset hP) (memcpy hP)

theorem subspaceTable : Spec (label NativeRustcVmArm.Vm.SubspaceTable.entryLabel) SubspaceTablePre SubspaceTablePost :=
  Whir.SubspaceTable.subspaceTable_spec (placed_SubspaceTable hP) (kmul hP) (ksquare hP)
    (kinv hP) (memset hP) (memcpy hP)

theorem eachRowFinal : ∀ a q rows, Spec (label NativeRustcVmArm.Vm.EachRowOfFinalLevel.entryLabel)
    (EachRowFinalPre a q rows) (EachRowFinalPost rows) :=
  fun a q rows ↦ Whir.EachRowOfFinalLevel.eachRowFinal_spec (placed_EachRowOfFinalLevel hP)
    (subspaceTable hP) (memcpy hP) (lanesOf hP) (foldRow hP) (subspaceAtTable hP) (novelEval hP)
    (memset hP) a q rows (rowsLeaf hP a q rows)

theorem eachRowNext : ∀ a q rows, Spec (label NativeRustcVmArm.Vm.EachRowOfNextLevel.entryLabel)
    (EachRowNextPre a q rows) (EachRowNextPost rows) :=
  fun a q rows ↦ Whir.EachRowOfNextLevel.eachRowNext_spec (placed_EachRowOfNextLevel hP)
    (subspaceTable hP) (memcpy hP) (lanesOf hP) (foldRow hP) (subspaceAtTable hP) (novelEval hP)
    (kmul hP) (ewMul hP) (memset hP) a q rows (rowsLeaf hP a q rows)

theorem foldRound :
    ∀ a s w, Spec (label NativeRustcVmArm.Vm.FoldRound.entryLabel) (FoldRoundPre a s w) (FoldRoundPost a s w) :=
  Whir.FoldRound.foldRound_spec (placed_FoldRound hP) (readScalar hP) (grind hP) (squeeze hP)
    (ewMul hP) (ewSquare hP)

theorem foldRounds :
    ∀ a s w, Spec (label NativeRustcVmArm.Vm.FoldRounds.entryLabel) (FoldRoundsPre a s w) (FoldRoundsPost a s w) :=
  Whir.FoldRounds.foldRounds_spec (placed_FoldRounds hP) (foldRound hP)

theorem basisWEval :
    ∀ ba b, Spec (label NativeRustcVmArm.Vm.BasisWEval.entryLabel) (BasisWEvalPre ba b) (BasisWEvalPost b) :=
  Whir.BasisWEval.basisWEval_spec (placed_BasisWEval hP) (layoutWPlacement hP)
    (ringClaimWeight hP) (columnWeight hP) (eqEval hP) (ewMul hP)

theorem inducedWeight : Spec (label NativeRustcVmArm.Vm.InducedWeight.entryLabel) InducedWeightPre InducedWeightPost :=
  Whir.InducedWeight.inducedWeight_spec (placed_InducedWeight hP) (subspaceTable hP)
    (memcpy hP) (subspaceAtTable hP) (kmul hP) (ewMul hP)

theorem gluedEval : ∀ g, Spec (label NativeRustcVmArm.Vm.GluedEval.entryLabel) (GluedEvalPre g) (GluedEvalPost g) :=
  Whir.GluedEval.gluedEval_spec (placed_GluedEval hP) (eqEval hP) (inducedWeight hP)

end

end NativeRustcVmArm.Assembly

module

public import NativeRustcVmX64.Top.Assembly.Layout
public import NativeRustcVmX64.Top.Assembly.Sumcheck
public import NativeRustcVmX64.Whir.QueryBits
public import NativeRustcVmX64.Whir.SampleQueries
public import NativeRustcVmX64.Whir.GlueLevel.Spec
public import NativeRustcVmX64.Whir.LanesOf
public import NativeRustcVmX64.Whir.FoldRow
public import NativeRustcVmX64.Whir.NovelEval
public import NativeRustcVmX64.Whir.SubspaceAtTable
public import NativeRustcVmX64.Whir.SubspaceTable
public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Spec
public import NativeRustcVmX64.Whir.EachRowOfNextLevel.Spec
public import NativeRustcVmX64.Whir.FoldRound
public import NativeRustcVmX64.Whir.FoldRounds
public import NativeRustcVmX64.Top.Assembly.Ring
public import NativeRustcVmX64.Whir.BasisWEval
public import NativeRustcVmX64.Whir.InducedWeight
public import NativeRustcVmX64.Whir.GluedEval

/-!
# WHIR, placed in `leanvm_verify`'s program

`query_bits`, `sample_queries`, `glue_level`, the row folds (`each_row`), the fold rounds, the
basis weights and the glued evaluation, instantiated at their places in `Vm.code` with their callees'
instantiated contracts.
-/

namespace NativeRustcVmX64.Assembly

open NativeRustcX64 NativeRustcVmX64.Placement

public section

variable [Host] (hP : VmAsm.Statement.X64.AllPlaced)
include hP

theorem queryBits : Spec (label NativeRustcVmX64.Vm.QueryBits.entryLabel) QueryBitsPre QueryBitsPost :=
  Whir.QueryBits.queryBits_spec (placed_QueryBits hP)

theorem sampleQueries :
    ∀ a s, Spec (label NativeRustcVmX64.Vm.SampleQueries.entryLabel) (SampleQueriesPre a s) (SampleQueriesPost a s) :=
  Whir.SampleQueries.sampleQueries_spec (placed_SampleQueries hP) (squeeze hP) (queryBits hP)

theorem glueLevel : ∀ s, Spec (label NativeRustcVmX64.Vm.GlueLevel.entryLabel) (GlueLevelPre s) (GlueLevelPost s) :=
  Whir.GlueLevel.glueLevel_spec (placed_GlueLevel hP) (ewMul hP) (ewSquare hP) (bufEW30Extend hP)
    (bufU64x230Extend hP) (bufEW230Extend hP)

theorem lanesOf : Spec (label NativeRustcVmX64.Vm.LanesOf.entryLabel) LanesOfPre LanesOfPost :=
  Whir.LanesOf.lanesOf_spec (placed_LanesOf hP)

theorem foldRow : Spec (label NativeRustcVmX64.Vm.FoldRow.entryLabel) FoldRowPre FoldRowPost :=
  Whir.FoldRow.foldRow_spec (placed_FoldRow hP) (kmul hP) (ewMul hP)

theorem novelEval : Spec (label NativeRustcVmX64.Vm.NovelEval.entryLabel) NovelEvalPre NovelEvalPost :=
  Whir.NovelEval.novelEval_spec (placed_NovelEval hP) (kmul hP) (memset hP)

theorem subspaceAtTable : Spec (label NativeRustcVmX64.Vm.SubspaceAtTable.entryLabel) SubspaceAtTablePre
    SubspaceAtTablePost :=
  Whir.SubspaceAtTable.subspaceAtTable_spec (placed_SubspaceAtTable hP) (kmul hP) (ksquare hP)
    (memset hP) (memcpy hP)

theorem subspaceTable : Spec (label NativeRustcVmX64.Vm.SubspaceTable.entryLabel) SubspaceTablePre SubspaceTablePost :=
  Whir.SubspaceTable.subspaceTable_spec (placed_SubspaceTable hP) (kmul hP) (ksquare hP)
    (kinv hP) (memset hP) (memcpy hP)

theorem eachRowFinal : ∀ a q rows, Spec (label NativeRustcVmX64.Vm.EachRowOfFinalLevel.entryLabel)
    (EachRowFinalPre a q rows) (EachRowFinalPost rows) :=
  fun a q rows ↦ Whir.EachRowOfFinalLevel.eachRowFinal_spec (placed_EachRowOfFinalLevel hP)
    (subspaceTable hP) (memcpy hP) (memset hP) (lanesOf hP) (foldRow hP) (subspaceAtTable hP)
    (novelEval hP) a q rows (rowsLeaf hP a q rows)

theorem eachRowNext : ∀ a q rows, Spec (label NativeRustcVmX64.Vm.EachRowOfNextLevel.entryLabel)
    (EachRowNextPre a q rows) (EachRowNextPost rows) :=
  fun a q rows ↦ Whir.EachRowOfNextLevel.eachRowNext_spec (placed_EachRowOfNextLevel hP)
    (subspaceTable hP) (memcpy hP) (memset hP) (lanesOf hP) (foldRow hP) (subspaceAtTable hP)
    (novelEval hP) (kmul hP) (ewMul hP) a q rows (rowsLeaf hP a q rows)

theorem foldRound :
    ∀ a s w, Spec (label NativeRustcVmX64.Vm.FoldRound.entryLabel) (FoldRoundPre a s w) (FoldRoundPost a s w) :=
  Whir.FoldRound.foldRound_spec (placed_FoldRound hP) (readScalar hP) (grind hP) (squeeze hP)
    (ewMul hP) (ewSquare hP)

theorem foldRounds :
    ∀ a s w, Spec (label NativeRustcVmX64.Vm.FoldRounds.entryLabel) (FoldRoundsPre a s w) (FoldRoundsPost a s w) :=
  Whir.FoldRounds.foldRounds_spec (placed_FoldRounds hP) (foldRound hP)

theorem basisWEval :
    ∀ ba b, Spec (label NativeRustcVmX64.Vm.BasisWEval.entryLabel) (BasisWEvalPre ba b) (BasisWEvalPost b) :=
  Whir.BasisWEval.basisWEval_spec (placed_BasisWEval hP) (layoutWPlacement hP)
    (ringClaimWeight hP) (columnWeight hP) (eqEval hP) (ewMul hP)

theorem inducedWeight : Spec (label NativeRustcVmX64.Vm.InducedWeight.entryLabel) InducedWeightPre InducedWeightPost :=
  Whir.InducedWeight.inducedWeight_spec (placed_InducedWeight hP) (subspaceTable hP)
    (subspaceAtTable hP) (kmul hP) (ewMul hP) (memcpy hP)

theorem gluedEval : ∀ g, Spec (label NativeRustcVmX64.Vm.GluedEval.entryLabel) (GluedEvalPre g) (GluedEvalPost g) :=
  Whir.GluedEval.gluedEval_spec (placed_GluedEval hP) (eqEval hP) (inducedWeight hP)

end

end NativeRustcVmX64.Assembly

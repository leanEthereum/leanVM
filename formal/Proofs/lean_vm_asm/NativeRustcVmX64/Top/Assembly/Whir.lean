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

theorem queryBits : Spec (Kraken.label! NativeRustcVmX64.Vm.QueryBits.entryLabel) QueryBitsPre QueryBitsPost :=
  Whir.QueryBits.queryBits_spec (placed_QueryBits hP)

theorem sampleQueries :
    ∀ a s, Spec (Kraken.label! NativeRustcVmX64.Vm.SampleQueries.entryLabel) (SampleQueriesPre a s) (SampleQueriesPost a s) :=
  Whir.SampleQueries.sampleQueries_spec (placed_SampleQueries hP) (squeeze hP) (queryBits hP)

theorem glueLevel : ∀ s p qs, Spec (Kraken.label! NativeRustcVmX64.Vm.GlueLevel.entryLabel)
    (GlueLevelPre s p qs) (GlueLevelPost s p qs) :=
  Whir.GlueLevel.glueLevel_spec (placed_GlueLevel hP) (ewMul hP) (ewSquare hP)

theorem lanesOf : Spec (Kraken.label! NativeRustcVmX64.Vm.LanesOf.entryLabel) LanesOfPre LanesOfPost :=
  Whir.LanesOf.lanesOf_spec (placed_LanesOf hP)

theorem foldRow : Spec (Kraken.label! NativeRustcVmX64.Vm.FoldRow.entryLabel) FoldRowPre FoldRowPost :=
  Whir.FoldRow.foldRow_spec (placed_FoldRow hP) (ewMul hP)

theorem novelEval : Spec (Kraken.label! NativeRustcVmX64.Vm.NovelEval.entryLabel) NovelEvalPre NovelEvalPost :=
  Whir.NovelEval.novelEval_spec (placed_NovelEval hP) (kmul hP) (memset hP)

theorem subspaceAtTable : Spec (Kraken.label! NativeRustcVmX64.Vm.SubspaceAtTable.entryLabel) SubspaceAtTablePre
    SubspaceAtTablePost :=
  Whir.SubspaceAtTable.subspaceAtTable_spec (placed_SubspaceAtTable hP) (kmul hP) (ksquare hP)
    (memset hP) (memcpy hP)

theorem subspaceTable : Spec (Kraken.label! NativeRustcVmX64.Vm.SubspaceTable.entryLabel)
    (fun m ↦ SubspaceTablePre m ∧ (reg m .rsi).toNat ≤ NativeRustcVm.Whir.stackCap) SubspaceTablePost :=
  Whir.SubspaceTable.subspaceTable_spec (placed_SubspaceTable hP) (kmul hP) (ksquare hP)
    (kinv hP) (memset hP) (memcpy hP)

theorem eachRowFinal : ∀ a q rows mu, Spec (Kraken.label! NativeRustcVmX64.Vm.EachRowOfFinalLevel.entryLabel)
    (EachRowFinalPre a q rows mu) (EachRowFinalPost rows mu) :=
  fun a q rows mu ↦ Whir.EachRowOfFinalLevel.eachRowFinal_spec (placed_EachRowOfFinalLevel hP)
    (memset hP) (lanesOf hP) (foldRow hP) (subspaceAtTable hP) (novelEval hP)
    a q rows mu (rowsLeaf hP a q rows)

theorem eachRowNext : ∀ a q rows, Spec (Kraken.label! NativeRustcVmX64.Vm.EachRowOfNextLevel.entryLabel)
    (EachRowNextPre a q rows) (EachRowNextPost rows) :=
  fun a q rows ↦ Whir.EachRowOfNextLevel.eachRowNext_spec (placed_EachRowOfNextLevel hP)
    (memset hP) (lanesOf hP) (foldRow hP) (ewMul hP) a q rows (rowsLeaf hP a q rows)

theorem foldRounds :
    ∀ a s w, Spec (Kraken.label! NativeRustcVmX64.Vm.FoldRounds.entryLabel) (FoldRoundsPre a s w) (FoldRoundsPost a s w) :=
  Whir.FoldRounds.foldRounds_spec (placed_FoldRounds hP) (sumcheckPlain hP)

theorem basisWEval :
    ∀ ba b, Spec (Kraken.label! NativeRustcVmX64.Vm.BasisWEval.entryLabel) (BasisWEvalPre ba b) (BasisWEvalPost b) :=
  Whir.BasisWEval.basisWEval_spec (placed_BasisWEval hP) (layoutWPlacement hP)
    (ringClaimWeight hP) (columnWeight hP) (eqEval hP) (ewMul hP)

theorem inducedWeight : Spec (Kraken.label! NativeRustcVmX64.Vm.InducedWeight.entryLabel)
    (fun m ↦ InducedWeightPre m ∧ (reg m .rsi).toNat ≤ NativeRustcVm.Whir.stackCap) InducedWeightPost :=
  Whir.InducedWeight.inducedWeight_spec (placed_InducedWeight hP) (subspaceTable hP)
    (subspaceAtTable hP) (kmul hP) (ewMul hP) (memcpy hP)

theorem gluedEval : ∀ g, Spec (Kraken.label! NativeRustcVmX64.Vm.GluedEval.entryLabel) (GluedEvalPre g) (GluedEvalPost g) :=
  Whir.GluedEval.gluedEval_spec (placed_GluedEval hP) (eqEval hP) (inducedWeight hP) (ewMul hP) (ewSquare hP)

end

end NativeRustcVmX64.Assembly

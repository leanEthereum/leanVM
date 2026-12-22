module

public import NativeRustcVmX64.Whir.FinalLevel.Queries
public import NativeRustcVmX64.Whir.FinalLevel.Check
public import NativeRustcVmX64.Whir.FinalLevel.Sum
public import NativeRustcVmX64.Whir.FinalLevel.Glued
public import NativeRustcVmX64.Whir.FinalLevel.End
public import Bridge.NativeRustcVmX64.Code.Vm.BasisWEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.BufEW30Extend.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EachRowOfFinalLevel.Names
public import Bridge.NativeRustcVmX64.Code.Vm.GluedEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SubspaceTable.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateQueryOpenings.Names

namespace NativeRustcVmX64.Whir.Levels.FL

open NativeRustcX64 NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.FinalLevel

public section

variable [Host] {k : Nat}

/-- The final level checks authenticated rows, finishes the plain sumcheck in the alpha suffix,
and compares its claim against the weighted evaluation of the residual polynomial. -/
theorem finalLevel_spec (hp : Placed code k)
    (hset : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hrs : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    (hgr : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateGrind.entryLabel)
      (GrindPre a s) (GrindPost a s))
    (hsq : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SampleQueries.entryLabel)
      (SampleQueriesPre a s) (SampleQueriesPost a s))
    (hqo : ∀ a s Q, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateQueryOpenings.entryLabel)
      (QueryOpeningsPre a s Q) (QueryOpeningsPost a s Q))
    (htab : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SubspaceTable.entryLabel)
      (fun m ↦ SubspaceTablePre m ∧ (reg m .rsi).toNat ≤ stackCap) SubspaceTablePost)
    (hcopy : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hrow : ∀ a q rows mu, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EachRowOfFinalLevel.entryLabel)
      (EachRowFinalPre a q rows mu) (EachRowFinalPost rows mu))
    (hsc : ∀ a s x, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s x) (SumcheckPlainPost a s x))
    (hext : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.BufEW30Extend.entryLabel)
      (BufEWExtendPre 30) (BufEWExtendPost 30))
    (hbw : ∀ ba b, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.BasisWEval.entryLabel)
      (BasisWEvalPre ba b) (BasisWEvalPost b))
    (hge : ∀ g, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.GluedEval.entryLabel)
      (GluedEvalPre g) (GluedEvalPost g))
    (hmle : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    ∀ a s level ba b w alphas, Spec (Kraken.Labels.label! entryLabel)
      (FinalLevelPre a s level ba b w alphas) (FinalLevelPost a s level b w alphas) := by
  intro a s level ba b w alphas m hpre
  have c := Ctx.of_pre hpre
  rw [hp.label NativeRustcVmX64.Vm.FinalLevel.entry_at]
  refine entry hp c hset hrs fun _ _ _ hpc1 hi1 hw1 ht1 ho1 hn1 hf1 hr1 ↦ ?_
  refine queries hp c hgr hsq hpc1 hi1 hw1 ht1 ho1 hn1 hf1 hr1 fun _ _ _ hpc2 hq hr2 ↦ ?_
  refine openAndCheck hp c hqo htab hcopy hrow hpc2 hq hr2 fun _ _ hpc3 hrows hr3 ↦ ?_
  refine sum hp c hsc hpc3 hrows hr3 fun _ _ _ _ hpc4 ht hr4 ↦ ?_
  refine rotateAndGlue hp c hset hext hbw hge hpc4 ht fun _ hpc5 hterm ↦ ?_
  exact finish hp c hmle hmul hpc5 hterm hr4

end
end NativeRustcVmX64.Whir.Levels.FL

/--
info: 'NativeRustcVmX64.Whir.Levels.FL.finalLevel_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms NativeRustcVmX64.Whir.Levels.FL.finalLevel_spec

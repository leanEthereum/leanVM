module

public import NativeRustcVmArm.Whir.FinalLevel.Point
public import NativeRustcVmArm.Whir.FinalLevel.Queries
public import NativeRustcVmArm.Whir.FinalLevel.Rows
public import NativeRustcVmArm.Whir.FinalLevel.Sum

/-! `final_level` reads the residual polynomial, checks the authenticated rows, runs the
plain sumcheck, and compares the final claim with the weighted polynomial evaluation. -/

namespace NativeRustcVmArm.Whir.FinalLevel

open NativeRustcArm NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Whir
open NativeRustcVmArm.Vm.FinalLevel

public section

variable [Host] {k : Nat}

/-- The final level's return value is the verdict of its model run. -/
theorem finalLevel_spec (hp : Placed code k)
    (hmemset : Spec (Kraken.label! NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hrsc : ∀ a s, Spec (Kraken.label! NativeRustcVmArm.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    (hgr : ∀ a s, Spec (Kraken.label! NativeRustcVmArm.Vm.TStateGrind.entryLabel) (GrindPre a s) (GrindPost a s))
    (hsq : ∀ a s, Spec (Kraken.label! NativeRustcVmArm.Vm.SampleQueries.entryLabel)
      (SampleQueriesPre a s) (SampleQueriesPost a s))
    (hqo : ∀ a s Q, Spec (Kraken.label! NativeRustcVmArm.Vm.TStateQueryOpenings.entryLabel)
      (QueryOpeningsPre a s Q) (QueryOpeningsPost a s Q))
    (hmemcpy : Spec (Kraken.label! NativeRustcVmArm.Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (htab : Spec (Kraken.label! NativeRustcVmArm.Vm.SubspaceTable.entryLabel) SubspaceTablePre SubspaceTablePost)
    (hrow : ∀ a q rows mu, Spec (Kraken.label! NativeRustcVmArm.Vm.EachRowOfFinalLevel.entryLabel)
      (EachRowFinalPre a q rows mu) (EachRowFinalPost rows mu))
    (hsc : ∀ a s cc, Spec (Kraken.label! NativeRustcVmArm.Vm.SumcheckOfSumcheckPlain.entryLabel)
      (SumcheckPlainPre a s cc) (SumcheckPlainPost a s cc))
    (hext : Spec (Kraken.label! NativeRustcVmArm.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    (hbw : ∀ ba b, Spec (Kraken.label! NativeRustcVmArm.Vm.BasisWEval.entryLabel) (BasisWEvalPre ba b) (BasisWEvalPost b))
    (hge : ∀ g, Spec (Kraken.label! NativeRustcVmArm.Vm.GluedEval.entryLabel) (GluedEvalPre g) (GluedEvalPost g))
    (hmle : Spec (Kraken.label! NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost)
    (hmul : Spec (Kraken.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost) :
    ∀ a s level ba b w, Spec (Kraken.label! entryLabel) (FinalLevelPre a s level ba b w)
      (FinalLevelPost a s level b w) := by
  intro a s level ba b w m0 h
  have c := Ctx.of_pre h
  rw [hp.label (j := entryOffset) entry_at]
  exact entry hp c hmemset hrsc fun _ _ _ hpc hl hs ha hal hts hro hrun ↦
    queries hp c hgr hsq hpc hl hs ha hal hts hro hrun fun _ _ _ hpc hl hqsetup hq hal hts hro hrun ↦
    rows hp c hqo hmemcpy htab hrow hpc hl hqsetup.1 hqsetup.2 hq hal hts hro hrun
      fun _ _ hpc hl hx29 hal hptr hts hrun ↦
    sum hp c hsc hpc hl hx29 hal hptr hts hrun fun _ _ _ _ hpc hs hts hrun ↦
    point hp c hmemset hext hbw hge hmul hmle hpc hs hts hrun

end

end NativeRustcVmArm.Whir.FinalLevel

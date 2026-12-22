module

public import NativeRustcVmX64.Bus.AccumulateSide.Exit
public import NativeRustcVmX64.Bus.AccumulateSide.Front
public import NativeRustcVmX64.Bus.AccumulateSide.Zero
public import NativeRustcVmX64.Bus.AccumulateSide.TableLoop
public import Bridge.NativeRustcVmX64.Code.Vm.AccumulateSide.Names
public import Bridge.NativeRustcVmX64.Code.Vm.BlockForm.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EqEvalFnOfProgramEvaluate.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Evaluate.Names
public import Bridge.NativeRustcVmX64.Code.Vm.FormBufAddScaled.Names
public import Bridge.NativeRustcVmX64.Code.Vm.PaddingWeight.Names

/-! # `accumulate_side`: entry-to-return contract (x86-64)

The framework loops precede any caller-buffer write. The table loop updates the forms
using the caller's separate scratch buffer; the epilogue writes the tagged total.
-/

namespace NativeRustcVmX64.Bus.AccumulateSide

open NativeRustcX64 NativeRustcVmX64.Transcript NativeRustcVmX64.Vm.AccumulateSide
open NativeVm.Model NativeRustcVm.Bus

public section

variable [Host] {k : Nat}

 theorem accumulateSide_spec (hp : Placed code k)
    (hee : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EqEvalFnOfProgramEvaluate.entryLabel) EqEvalFnOfProgramEvaluatePre EqEvalFnOfProgramEvaluatePost)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hbf : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.BlockForm.entryLabel) BlockFormPre BlockFormPost)
    (has : ∀ f g, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.FormBufAddScaled.entryLabel) (FormBufAddScaledPre f g) (FormBufAddScaledPost f g))
    (hpw : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.PaddingWeight.entryLabel) PaddingWeightPre PaddingWeightPost)
    (hev : ∀ f, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f)) :
    ∀ L rows bl Fm SL, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.AccumulateSide.entryLabel)
      (AccumulateSidePre L rows bl Fm SL) (AccumulateSidePost L rows bl Fm SL) := by
  intro L rows bl Fm SL m0 hpre
  have h := pre_of hpre
  refine Eventually.bind (front hp h hee hmul) fun ⟨d, pc⟩ ⟨hpc, hf⟩ ↦ ?_
  simp only at hpc hf
  subst pc
  refine Eventually.bind (toTables hp h hf) fun ⟨d, pc⟩ ⟨hpc, ht⟩ ↦ ?_
  simp only at hpc ht
  subst pc
  refine Eventually.bind (tableLoop hp h hee hmul hbf has hpw hev (by have := h.blen; omega) ht)
    fun st ⟨hpc, hst⟩ ↦ ?_
  obtain ⟨d, pc⟩ := st
  simp only at hpc hst
  subst hpc
  exact finish hp h hst

end

end NativeRustcVmX64.Bus.AccumulateSide

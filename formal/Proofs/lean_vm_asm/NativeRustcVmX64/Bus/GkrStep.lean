module

public import NativeRustcVmX64.Bus.GkrStep.Sc
public import NativeRustcVmX64.Bus.GkrStep.Ch
public import NativeRustcVmX64.Bus.GkrStep.Pr
public import NativeRustcVmX64.Bus.GkrStep.Tl
public import NativeRustcVmX64.Bus.GkrStep.Cp
public import Bridge.NativeRustcVmX64.Code.Vm.GkrStep.Names
public import Bridge.NativeRustcVmX64.Code.Vm.MultilinearEvalByOfMultilinearEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.PolyEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.ProdE.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SumcheckOfGkrStep.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalars.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateSampleChallenges.Names

/-!
# `gkr_step` on x86-64

The prologue squeezes the combiner and evaluates the starting claim. The sumcheck
and three child reads may reject. The products must agree with the final claim
before the verifier samples coordinates and writes the new values and point.
-/

namespace NativeRustcVmX64.Bus.GkrStep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.GkrStep
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus.Gkr
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Bus

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {k : Nat}

/-- **`gkr_step` meets its contract**, given its callees'. -/
theorem gkrStep_spec (hp : Placed code k)
    (hset : Spec (Kraken.Labels.label! "memset") MemsetPre MemsetPost)
    (hsq : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hpe : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (hsc : ∀ s x pt n, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SumcheckOfGkrStep.entryLabel)
      (SumcheckGkrPre a s x pt n) (SumcheckGkrPost a s x pt n))
    (hrs : ∀ s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateReadScalars.entryLabel) (ReadScalarsPre a s) (ReadScalarsPost a s))
    (hpr : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.ProdE.entryLabel) ProdEPre ProdEPost)
    (hsm : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel) (SampleChallengesPre a s)
      (SampleChallengesPost a s))
    (hmle : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel) MleOfMultilinearEvalPre
      MleOfMultilinearEvalPost) :
    Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.GkrStep.entryLabel) (GkrStepPre a s0 g0) (GkrStepPost a s0 g0) := by
  intro m0 h
  unfold NativeRustcVmX64.Vm.GkrStep.entryLabel
  rw [hp.label NativeRustcVmX64.Vm.GkrStep.entry_at]
  refine pre_spec hp h hsq hpe fun _ atEval ↦ ?_
  refine sc_spec hp h hsc hset (fun _ _ _ _ _ atRead ↦ ?_) atEval
  refine ch_spec hp h hrs (fun _ _ _ _ _ _ _ _ atProducts ↦ ?_) atRead
  refine pr_spec hp h hpr hpe (fun _ _ _ _ _ _ atSample ↦ ?_) atProducts
  exact tl_spec hp h hsm hmle (fun _ _ _ _ _ atCopy ↦ cp_spec hp h atCopy) atSample

end

end NativeRustcVmX64.Bus.GkrStep

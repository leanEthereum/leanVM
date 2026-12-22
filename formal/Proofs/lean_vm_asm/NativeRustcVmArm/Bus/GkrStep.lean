module

public import Bridge.NativeRustcVmArm.Code.Vm.MultilinearEvalByOfMultilinearEval.Names
public import Bridge.NativeRustcVmArm.Code.Vm.ProdE.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalars.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateSampleChallenges.Names
public import NativeRustcVmArm.Bus.GkrStep.Head
public import NativeRustcVmArm.Bus.GkrStep.Tail
public import NativeRustcVmArm.Bus.GkrStep.Finish

/-! `gkr_step`: the combiner and sumcheck, the three children and their product check,
then the new values and the appended point. There is no grinding call. -/

namespace NativeRustcVmArm.Bus.GkrStep

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.GkrStep
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus

public section
variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {k : Nat}

/-- `gkr_step` meets its contract on both supported strides. -/
theorem gkrStep_spec (hp : Placed code k)
    (hsq : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hpe : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (hsc : ∀ s c pt, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.SumcheckOfGkrStep.entryLabel)
      (SumcheckGkrPre a s c pt) (SumcheckGkrPost a s c pt))
    (hms : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hrs : ∀ s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateReadScalars.entryLabel) (ReadScalarsPre a s) (ReadScalarsPost a s))
    (hpr : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.ProdE.entryLabel) ProdEPre ProdEPost)
    (hsm : ∀ s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel) (SampleChallengesPre a s)
      (SampleChallengesPost a s))
    (hmle : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.MultilinearEvalByOfMultilinearEval.entryLabel) MleOfMultilinearEvalPre
      MleOfMultilinearEvalPost) :
    Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.GkrStep.entryLabel) (GkrStepPre a s0 g0) (GkrStepPost a s0 g0) := by
  intro m0 h
  rw [show Kraken.Labels.label! NativeRustcVmArm.Vm.GkrStep.entryLabel = Host.addrOf (k + b0Offset) from
    hp.label (j := entryOffset) entry_at]
  exact head_spec hp h hsq hpe hsc hms fun _ _ _ _ _ hi ↦
    children_spec hp h hrs hpr hpe hsm (fun _ _ _ _ _ _ he ↦ suffix_spec hp h hmle he) hi

end

end NativeRustcVmArm.Bus.GkrStep

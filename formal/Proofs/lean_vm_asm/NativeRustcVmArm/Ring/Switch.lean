module

public import NativeRustcVmArm.Ring.Switch.Tail

/-! `ring_switch` implements the model's target and coefficient map without rejecting. -/

namespace NativeRustcVmArm.Ring.Switch

open NativeRustcArm NativeVm.Model NativeRustcVm.Ring
open NativeRustcVmArm.Vm.RingSwitch

public section

variable [Host] {k : Nat}

/-- `ring_switch`'s machine contract. -/
theorem ringSwitch_spec (hp : Placed code k)
    (hms : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Memset.entryLabel) MemsetPre MemsetPost)
    (hsc : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s))
    (hrc : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.RingCoefficients.entryLabel)
      RingCoefficientsPre RingCoefficientsPost)
    (hrt : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.RingTarget.entryLabel) RingTargetPre RingTargetPost)
    (a : NativeRustcVm.Region) (s : TState) :
    Spec (Kraken.Labels.label! entryLabel) (RingSwitchPre a s) (RingSwitchPost a s) := by
  intro m0 h
  rw [show Kraken.Labels.label! entryLabel = Host.addrOf (k + b0Offset) from hp.label entry_at]
  refine stepEntry hp h hms fun m hG ↦ ?_
  refine stepSample hp h hsc hG fun _ f g _ s2 hrf hrg hG ↦ ?_
  refine stepCoeff hp h hrc hG fun _ hG3 ↦ ?_
  refine stepTarget hp h hrt hG3 fun _ hG4 ↦ ?_
  refine stepExit hp h hG4 hG.fs hG.gs fun st hpc hsv hr ht hs ↦ ?_
  refine ⟨hpc, ⟨_, s2, ringSwitch_some hrf hrg, hr, ht⟩, ?_, hsv⟩
  exact NativeRustcVm.SameOutside.mono hs fun _ hh ↦
    hh.elim (fun hq ↦ .inr (.inr hq)) (fun hq ↦ hq.elim .inl (fun ht ↦ .inr (.inl ht)))

end

end NativeRustcVmArm.Ring.Switch

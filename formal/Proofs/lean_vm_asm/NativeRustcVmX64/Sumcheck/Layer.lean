module

public import NativeRustcVmX64.Sumcheck.Gkr

/-! The layer variant of the x86-64 point-fed sumcheck loop. -/

namespace NativeRustcVmX64.Sumcheck.Layer

open NativeRustcX64 NativeRustcVmX64.Vm.SumcheckOfVerifyLayer
open NativeVm.Model NativeRustcVm.Transcript NativeRustcVmX64.Sumcheck

public section

/-- The layer's pinned sumcheck fixes the round polynomial count at three. -/
theorem sumcheckLayer_spec [Host] {k : Nat} (hp : Placed code k)
    (hrp : ∀ a s c e, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TStateSumcheckRoundPoly.entryLabel)
      (RoundPolyPre a s c e) (RoundPolyPost a s c e))
    (hsq : ∀ sp, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) (SqueezePre sp) (SqueezePost sp))
    (hpe : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (a : NativeRustcVm.Region) (s : TState) (x : EW) (pt : Array EW) :
    Spec (Kraken.Labels.label! entryLabel) (SumcheckLayerPre a s x pt) (SumcheckLayerPost a s x pt) := by
  intro m0 h
  obtain ⟨ha, hg, hc, hlen, hpt, hnw, hpS, hpT, hpSl, hpC, hcA⟩ := h
  exact Point.point_spec (v := .layer) hp hrp hsq hpe
    ⟨⟨hg, le_rfl, by decide, Point.slots_shape, hc⟩,
      ha, rfl, hlen.symm, hpt, hnw, hpS, hpT, hpSl, hpC, hcA, nofun⟩

end
end NativeRustcVmX64.Sumcheck.Layer

module

public import NativeRustcVmX64.Sumcheck.RoundPoly.Entry

/-! # `TState::sumcheck_round_poly` on x86-64 -/

namespace NativeRustcVmX64.Sumcheck.RoundPoly

open NativeRustcX64 NativeRustcVmX64.Vm.TStateSumcheckRoundPoly
open NativeVm.Model NativeRustcVm.Transcript

public section

/-- Read the ordinary or equality round polynomial, returning its success flag in AL. -/
theorem roundPoly_spec [Host] {k : Nat} (hp : Placed code k)
    (hrs : ReadFirstSpec) (hrss : ReadTailSpec) (hsum : SumSpec) (hmul : MulSpec)
    (a : NativeRustcVm.Region) (s : TState) (x : EW) (e : Option EW) :
    Spec (Kraken.Labels.label! entryLabel) (RoundPolyPre a s x e) (RoundPolyPost a s x e) :=
  fun _ h ↦ entry hp h hrs hrss hsum hmul

end
end NativeRustcVmX64.Sumcheck.RoundPoly

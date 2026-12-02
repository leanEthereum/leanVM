module

public import X86.Auto.Split

/-! Frozen tests: a revision of a cut's invariant carried by `StepOk.mono` (`Split.lean`). -/

namespace X86.Auto.Tests.SplitT

open X86.Auto.Split

variable {σ : Type} {tr : σ → (σ → Prop) → Prop} {Q : σ → Prop}

/-- A cut strengthened by a field `E`: same parameters and measure. -/
def strengthen (c : CutP σ) (E : c.P → σ → Prop) : CutP σ := ⟨c.P, c.μ, fun p s => c.inv p s ∧ E p s⟩

/-- A finished step out of `c` holds out of `c` strengthened: no proof reopens. -/
example (c : CutP σ) (ts : List (CutP σ)) (E : c.P → σ → Prop) (h : StepOk tr Q c ts) :
    StepOk tr Q (strengthen c E) ts :=
  h.mono (CutP.Imp.of_inv fun _ _ hs => hs.1) (ImpL.refl ts) fun _ hq => hq

/-- A finished step into `c` holds into `c` weakened. -/
example (a c : CutP σ) (E : c.P → σ → Prop) (h : StepOk tr Q a [strengthen c E]) : StepOk tr Q a [c] :=
  h.mono (CutP.Imp.refl a) ⟨CutP.Imp.of_inv fun _ _ hs => hs.1, trivial⟩ fun _ hq => hq

end X86.Auto.Tests.SplitT

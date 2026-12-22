module

public import ProverAsm.Model.Whir.StackOpen.ProjectSweep
public import ProverAsm.Model.Whir.StackOpen.Transpose
public import ProverAsm.Model.Whir.StackOpen.Weight

/-!
# A range's row

`feedFinish_spec`: the row `finish` returns after the sweeps over the blocks `start..start+len` of
a lane is, per term `t`, `Σ_x word_x·K_t(start·2^lowVars + x)` over the range's words.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.StackOpen

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- **What a range's projection computes**: the row `finish` returns after the sweeps over the
blocks `start..start+len` of a lane, whose words are `words`, is `Σ_x word_x·K_t(start·2^lowVars + x)`
at term `t`. -/
def FeedFinishSpec (T : Terms) : Prop :=
  ∀ (start len : Nat), start + len ≤ T.nBlocks → ∀ (words : Array K),
    words.size = len * 2 ^ T.lowVars → ∀ (repeats : Array Bool),
    RepOk T words (fun h ↦ repeats.getD h false) len →
    (((Projection.new T start len).feed T words repeats).finish T
        (Array.replicate T.nTerms 0)).size = T.nTerms ∧
    ∀ t < T.nTerms, (((Projection.new T start len).feed T words repeats).finish T
        (Array.replicate T.nTerms 0)).getD t 0 =
      sumRange (len * 2 ^ T.lowVars) fun x ↦
        ofK (words.getD x 0) * T.kernel t (start * 2 ^ T.lowVars + x)

end ProverAsm.Model.Whir.StackOpen

end

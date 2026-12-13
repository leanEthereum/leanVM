/-
  Guest.Functions.VerifySub.CompleteB

  What a callee returns, read through a weaker `Out`.
-/

module

public import Guest.CompletenessBounds.Bounded
public import Guest.Functions.VerifySub.Honest.Kids

/-!
# A weaker `Out`

`CompleteAtB.monoOut`, `CompleteAtDTBR.monoOut`: a callee complete with what it returns satisfying `Out` is
complete with any weaker `Out'`.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common Common.Parameters Common.Transcript
open LeanVM.Node LeanVM.Guest.Memory

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **A weaker `Out`.** -/
theorem _root_.LeanVM.Guest.Functions.CompleteAtB.monoOut {k : ℕ} {f : FnId} {Lin : Main.Layout} {args : List E}
    {Out Out' : List E → Main.Layout → Prop} {B : ℕ} (h : CompleteAtB fs cert k f Lin args Out B)
    (hO : ∀ r L, Out r L → Out' r L) : CompleteAtB fs cert k f Lin args Out' B := fun fp =>
  let ⟨n, Lown, rets, Lout, ho, hw, hd, hn, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hO _ _ ho, hw, hd, hn, hr⟩

/-- **A weaker `Out`.** -/
theorem _root_.LeanVM.Guest.Functions.CompleteAtDTBR.monoOut {k : ℕ} {f : FnId} {Lin : Main.Layout} {args : List E}
    {Out Out' : List E → Main.Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtDTBR fs cert k f Lin args Out T B) (hO : ∀ r L, Out r L → Out' r L) :
    CompleteAtDTBR fs cert k f Lin args Out' T B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, hO _ _ ho, hw, hd, hr⟩

end
end LeanVM.Guest.Functions.VerifySub

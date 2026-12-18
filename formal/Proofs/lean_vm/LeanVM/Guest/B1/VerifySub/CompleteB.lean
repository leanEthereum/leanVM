/-
  LeanVM.Guest.B1.VerifySub.CompleteB

  What a callee returns, read through a weaker `Out`.
-/

module

public import LeanVM.Guest.Budget.Bounded
public import LeanVM.Guest.B1.VerifySub.H.Kids

/-!
# A weaker `Out`

`CompleteAtB.monoOut`, `CompleteAtDTBR.monoOut`: a callee complete with what it returns satisfying `Out` is
complete with any weaker `Out'`.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **A weaker `Out`.** -/
theorem _root_.LeanVM.Guest.B1.CompleteAtB.monoOut {k : ℕ} {f : FnId} {Lin : Main.Layout} {args : List E}
    {Out Out' : List E → Main.Layout → Prop} {B : ℕ} (h : CompleteAtB fs cert k f Lin args Out B)
    (hO : ∀ r L, Out r L → Out' r L) : CompleteAtB fs cert k f Lin args Out' B := fun fp =>
  let ⟨n, Lown, rets, Lout, ho, hw, hd, hn, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hO _ _ ho, hw, hd, hn, hr⟩

/-- **A weaker `Out`.** -/
theorem _root_.LeanVM.Guest.B1.CompleteAtDTBR.monoOut {k : ℕ} {f : FnId} {Lin : Main.Layout} {args : List E}
    {Out Out' : List E → Main.Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtDTBR fs cert k f Lin args Out T B) (hO : ∀ r L, Out r L → Out' r L) :
    CompleteAtDTBR fs cert k f Lin args Out' T B := fun fp =>
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, hO _ _ ho, hw, hd, hr⟩

end
end LeanVM.Guest.B1.VerifySub

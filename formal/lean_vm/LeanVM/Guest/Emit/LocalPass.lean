/-
  LeanVM.Guest.Emit.LocalPass

  `RunSound` from the local check, for the functions the verified emitter does not cover.
-/

module

public import LeanVM.Guest.Emit.Spec
public import LeanVM.Guest.Local.FnSound

namespace LeanVM.Guest.Emit

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Check
open LeanVM.Guest.Exec

@[expose] public section

/-- `RunSound` from the local check (`Checked.LocalPassAt j`), for a function the emitter does not cover:
`Sound.lean` reads `RunSound` alone. -/
theorem runSound_of_localPass {j : ℕ} (hj : j < nFns)
    (h : (∃ D, Local.LocalPass D glob (fnOf j) (coreOf j) (certOf j)) ∧ (certOf j).facts.fpOne = (j == 1)) :
    RunSound j := by
  refine ⟨h.2, fun L fp k Prog cert A hfind hpows hκ hfp hcert hC hjt henv hpre hmem hsem hknown hsafe ↦ ?_⟩
  obtain ⟨⟨D, hpass⟩, hfp1⟩ := h
  exact Local.localOk_run (main := (j == 1)) hpass (End.fnOf_mem hj) hfind hpows hκ hfp hcert hC hjt henv
    hpre hmem hsem hknown hfp1.symm hsafe

end
end LeanVM.Guest.Emit

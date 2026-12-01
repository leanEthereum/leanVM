/-
  LeanVM.Guest.Located.Places

  The table of places decodes to the guest world's valuation by places.
-/

module

public import LeanVM.Guest.Located.ReplayUnfolds
public import LeanVM.Guest.Compiled.Cpl.Tables

/-!
# The table of places agrees with the back end's places

`PlacesAgree`: on every value of every function `1 ≤ j < nFns`, the word its place code
(`Sites.cellOf`, row `j` of `Deployed.Places.rows`) names in a frame is the guest world's
valuation by places there. Every value a core function names is `⟨[], 0, k⟩` with `k` below its row
(`Cpl.core_vals`), and the code at `k` reads the back end's place of `⟨[], 0, k⟩` (`Cpl.places_val`),
both from the kernel's check of the codes against the placement (`placesOk`, inside `cplOkAll`).
-/

namespace LeanVM.Guest.Located

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

/-- **The decoder's place codes read the guest world's valuation**, on every value of every
function `1 ≤ j < nFns`. -/
theorem placesAgree : PlacesAgree := by
  intro j h1 h2 κ L fp v hv
  obtain ⟨hvq, hlt⟩ := Compiled.Cpl.core_vals h1 h2 v hv
  have h := Compiled.Cpl.places_val h1 h2 L fp hlt
  rw [Sites.cellOf_eq, Compiled.vf_eq]
  conv_rhs => rw [hvq]
  exact h

end
end LeanVM.Guest.Located

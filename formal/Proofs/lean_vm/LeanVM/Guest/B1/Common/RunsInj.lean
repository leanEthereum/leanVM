/-
  LeanVM.Guest.B1.Common.RunsInj

  The certificates' fact that two frame runs of a function share no cell (`RunsInj`).
-/

module

public import LeanVM.Guest.Memory.LiftPure

/-!
# One value per frame run cell

`RunsInj cert`: two values of a function's `frameAddr` runs in one cell are one value. A module of
its own, so the placed proofs that read it (`opening_queries`, `aggregate_claims`, the arms) share no
other import for it.
-/

namespace LeanVM.Guest.B1

open LeanVM.Guest.Core

@[expose] public section

/-- **One value per cell on the frame runs**: two values of a function's `frameAddr` runs in one
cell, the cells counted from each run's first, are one value. The certificates' fact, as
`Lift.RunsFit` is: two runs of disjoint values are apart. -/
def RunsInj (cert : FnId → V → ℕ) : Prop :=
  ∀ f fn, coreProgram.find? f = some fn → ∀ p r rs p' r' rs',
    Atom.frameAddr p (r :: rs) ∈ Lift.blockAtoms fn.body →
    Atom.frameAddr p' (r' :: rs') ∈ Lift.blockAtoms fn.body →
    ∀ (k : ℕ) (hk : k < (r :: rs).length) (k' : ℕ) (hk' : k' < (r' :: rs').length),
      cert f r + k = cert f r' + k' → (r :: rs)[k] = (r' :: rs')[k']

end
end LeanVM.Guest.B1

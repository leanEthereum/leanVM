/-
  LeanVM.Guest.B1.Common.RunsInj

  The certificates' fact that two frame runs of a function share no cell (`RunsInj`).
-/

module

public import LeanVM.Guest.Memory.LiftPure
public import LeanVM.Core.Memory.Atoms

/-!
# One value per frame run cell

`RunsInj cert`: two values of a function's `frameAddr` runs in one cell are one value. A module of
its own, so the placed proofs that read it (`opening_queries`, `aggregate_claims`, the arms) share no
other import for it.
-/

namespace LeanVM.Guest.B1

open LeanVM.Core.Memory (blockAtoms)
open LeanVM.Core

@[expose] public section

/-- **One value per cell on the frame runs**: two values of a function's `frameAddr` runs in one
cell, the cells counted from each run's first, are one value. The certificates' fact, as
`Lift.RunsFit` is: two runs of disjoint values are apart. -/
def RunsInj (cert : FnId → V → ℕ) : Prop :=
  ∀ f fn, coreProgram.find? f = some fn → ∀ p r rs p' r' rs',
    Atom.frameAddr p (r :: rs) ∈ blockAtoms fn.body →
    Atom.frameAddr p' (r' :: rs') ∈ blockAtoms fn.body →
    ∀ (k : ℕ) (hk : k < (r :: rs).length) (k' : ℕ) (hk' : k' < (r' :: rs').length),
      cert f r + k = cert f r' + k' → (r :: rs)[k] = (r' :: rs')[k']

/-- **Two runs of `n` cells, neither holding the other's first value, lie apart** at cells with one
value each. -/
theorem RunsInj.apart {cert : FnId → V → ℕ} (h : RunsInj cert) {f : FnId} {fn : Fn}
    (hf : coreProgram.find? f = some fn) {p r p' r' : V} {rs rs' : List V} {n : ℕ}
    (ha : Atom.frameAddr p (r :: rs) ∈ blockAtoms fn.body)
    (ha' : Atom.frameAddr p' (r' :: rs') ∈ blockAtoms fn.body)
    (hl : (r :: rs).length = n) (hl' : (r' :: rs').length = n)
    (hd : r' ∉ r :: rs) (hd' : r ∉ r' :: rs') :
    cert f r + n ≤ cert f r' ∨ cert f r' + n ≤ cert f r := by
  by_contra hc
  rcases Nat.le_total (cert f r) (cert f r') with hle | hle
  · have hk : cert f r' - cert f r < (r :: rs).length := by omega
    have e : (r :: rs)[cert f r' - cert f r] = r' :=
      h f fn hf p r rs p' r' rs' ha ha' _ hk 0 (by simp) (by omega)
    exact hd (e ▸ List.getElem_mem hk)
  · have hk : cert f r - cert f r' < (r' :: rs').length := by omega
    have e : (r' :: rs')[cert f r - cert f r'] = r :=
      h f fn hf p' r' rs' p r rs ha' ha _ hk 0 (by simp) (by omega)
    exact hd' (e ▸ List.getElem_mem hk)

end
end LeanVM.Guest.B1

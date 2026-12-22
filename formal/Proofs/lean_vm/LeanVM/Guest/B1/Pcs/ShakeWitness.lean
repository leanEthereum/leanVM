/-
  LeanVM.Guest.B1.Pcs.ShakeWitness

  The witness's readers of a shake frame are the window walk's.
-/

module

public import LeanVM.Guest.B1.Pcs.ShakeFrame
public import LeanVM.Guest.B1.Pcs.Witness

/-!
# The witness's shake frames

`Witness.lean` reads a `shake_window` or `shake_part` frame by `frameSibs`, `frameNodes` and
`frameNodeIn`; the window walk's proofs (`Shake.lean`, `Walk.lean`) are stated on `shakeSibs` and
`shakeNodeIn` (`ShakeFrame.lean`). They read the same cells.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanPcs

@[expose] public section

theorem sibOfCells_eq (c0 c1 c2 : E) : sibOfCells c0 c1 c2 = sibOf c0 c1 c2 := rfl

/-- The witness's siblings of a frame are the walk's. -/
theorem frameSibs_eq (k levels : ℕ) (σ : Val) : frameSibs k levels σ = shakeSibs k levels σ := rfl

/-- The witness's nodes of a frame are the nodes above its levels. -/
theorem frameNodes_eq (k levels : ℕ) (σ : Val) :
    frameNodes k levels σ = (List.range levels).map fun r ↦ shakeNodeAbove k r σ :=
  List.map_congr_left fun r _ ↦ (shakeNodeAbove_eq k r σ).symm

/-- The node the witness reads a frame as starting from is the node entering level `0`. -/
theorem frameNodeIn_eq (k : ℕ) (σ : Val) : frameNodeIn σ = shakeNodeIn k 0 σ :=
  (shakeNodeIn_zero k σ).symm

end
end LeanVM.Guest.B1.Pcs

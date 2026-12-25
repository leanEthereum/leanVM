/-
  LeanVM.Guest.B1.Pcs.ShakeFrame

  The siblings and the nodes a frame of `shake_window` or `shake_part` holds.
-/

module

public import LeanVM.Guest.B1.Pcs.ShakeT
public import LeanVM.Guest.B1.Pcs.Paths

/-!
# A window's frame, read

A call of `shake_window` or `shake_part` returns the address of a run of its frame, and what is
behind a frame's address is not readable from the memory (`Frames.lean`). What a level hinted and
hashed is read off the callee's valuation instead, in the template's numbering (`ShakeT.lean`):

* `sibOf`: a hinted sibling's digest off its three cells (`digestSib`);
* `shakeSibs k levels σ`: every level's hinted sibling;
* `shakeNodeIn k r σ`: the node entering level `r`, and `shakeNodeAbove k r σ`, the node above it,
  off the cells the node lies in (`digestOdd`, `nodeOfCells`).

Definitions only: the witness of a statement reads them (`Witness.lean`), and `Shake.lean` proves
what they are.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1 LeanVM.Guest.Memory
open LeanPcs

@[expose] public section

/-- The digest a hinted sibling's three cells hold: lanes `0, 1` in the first, `4` in the second,
`2, 3` in the third. -/
def sibOf (s0 s1 s2 : E) : Digest320 :=
  #v[(s0.limb 0).lane, (s0.limb 1).lane, (s2.limb 0).lane, (s2.limb 1).lane, (s1.limb 0).lane]

/-- **The siblings a frame holds**: level `r`'s hinted cells read as a digest. -/
def shakeSibs (k levels : ℕ) (σ : Val) : List Digest320 :=
  (List.range levels).map fun r ↦
    sibOf (σ (.n (shC k r))) (σ (.n (shC k r + 1))) (σ (.n (shC k r + 2)))

@[simp] theorem length_shakeSibs (k levels : ℕ) (σ : Val) :
    (shakeSibs k levels σ).length = levels := by
  simp [shakeSibs]

theorem getElem_shakeSibs (k levels : ℕ) (σ : Val) {r : ℕ}
    (hr : r < (shakeSibs k levels σ).length) :
    (shakeSibs k levels σ)[r] =
      sibOf (σ (.n (shC k r))) (σ (.n (shC k r + 1))) (σ (.n (shC k r + 2))) := by
  simp [shakeSibs]

/-- **The node entering level `r`, read off a frame**: the cells loaded through the parameter at
level `0`, else the first three cells the `KECCAK` of the level before wrote. -/
def shakeNodeIn (k r : ℕ) (σ : Val) : Digest320 :=
  nodeOfCells (σ (.n (shNode k r 0))) (σ (.n (shNode k r 1))) (σ (.n (shNode k r 2)))

/-- **The node above level `r`, read off a frame**: the first three cells its `KECCAK` wrote. -/
def shakeNodeAbove (k r : ℕ) (σ : Val) : Digest320 := shakeNodeIn k (r + 1) σ

/-- The node entering level `0` is read off the cells loaded through the parameter. -/
theorem shakeNodeIn_zero (k : ℕ) (σ : Val) :
    shakeNodeIn k 0 σ = nodeOfCells (σ (.n 1)) (σ (.n 2)) (σ (.n 3)) := rfl

/-- The node above level `r` is read off the first three cells its `KECCAK` wrote. -/
theorem shakeNodeAbove_eq (k r : ℕ) (σ : Val) :
    shakeNodeAbove k r σ =
      nodeOfCells (σ (.n (shO k r))) (σ (.n (shO k r + 1))) (σ (.n (shO k r + 2))) := by
  simp [shakeNodeAbove, shakeNodeIn, shNode]

end
end LeanVM.Guest.B1.Pcs

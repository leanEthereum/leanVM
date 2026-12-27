/-
  LeanVM.Guest.B1.LeanPcs.ShakeFrame

  The siblings and the nodes a frame of `shake_window` or `shake_part` holds.
-/

module

public import LeanVM.Guest.B1.LeanPcs.ShakeT
public import LeanVM.Guest.B1.LeanPcs.Paths

/-!
# A window's frame, read

A call of `shake_window` or `shake_part` returns the address of a run of its frame, and what is
behind a frame's address is not readable from the memory (`Frames.lean`). What a level hinted and
hashed is read off the callee's valuation instead, in the template's numbering (`ShakeT.lean`):

* `sibOfCells`: a hinted sibling's digest off its three cells (`digestSib`);
* `frameSibs k levels σ`: every level's hinted sibling;
* `frameNodeIn σ`, `frameNodes k levels σ`: the node the frame starts from and the node above each
  level, off the cells the node lies in (`digestOdd`, `nodeOfCells`);
* `shakeNodeIn k r σ`: the node entering level `r`, which is the one or the other
  (`frameNodeIn_eq`, `frameNodes_eq`).

Definitions only: the witness of a statement reads them (`Witness.lean`), and `Shake.lean` proves
what they are.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open _root_.LeanPcs

@[expose] public section

/-- The digest a hinted sibling's three cells hold (`digestSib`): lanes `0, 1` in the first, `4`
in the second, `2, 3` in the third. -/
def sibOfCells (c0 c1 c2 : E) : Digest320 :=
  #v[c0.c0.lane, c0.c1.lane, c2.c0.lane, c2.c1.lane, c1.c0.lane]

/-- **The siblings a frame holds**, of the first `levels` levels of a `shake_window` or
`shake_part` frame `σ` of order bits `k`: three values a level, from `shC k r`. -/
def frameSibs (k levels : ℕ) (σ : Val) : List Digest320 :=
  (List.range levels).map fun r ↦
    sibOfCells (σ (.n (shC k r))) (σ (.n (shC k r + 1))) (σ (.n (shC k r + 2)))

@[simp] theorem length_frameSibs (k levels : ℕ) (σ : Val) :
    (frameSibs k levels σ).length = levels := by
  simp [frameSibs]

theorem getElem_frameSibs (k levels : ℕ) (σ : Val) {r : ℕ}
    (hr : r < (frameSibs k levels σ).length) :
    (frameSibs k levels σ)[r] =
      sibOfCells (σ (.n (shC k r))) (σ (.n (shC k r + 1))) (σ (.n (shC k r + 2))) := by
  simp [frameSibs]

/-- **The node entering level `r`, read off a frame**: the cells loaded through the parameter at
level `0`, else the first three cells the `KECCAK` of the level before wrote. -/
def shakeNodeIn (k r : ℕ) (σ : Val) : Digest320 :=
  nodeOfCells (σ (.n (shNode k r 0))) (σ (.n (shNode k r 1))) (σ (.n (shNode k r 2)))

/-- The node a frame starts from: the three cells loaded through its parameter. -/
def frameNodeIn (σ : Val) : Digest320 := nodeOfCells (σ (.n 1)) (σ (.n 2)) (σ (.n 3))

/-- The node above each of a frame's first `levels` levels: the first three of the cells its
`KECCAK` writes, from `shO k r`. -/
def frameNodes (k levels : ℕ) (σ : Val) : List Digest320 :=
  (List.range levels).map fun r ↦
    nodeOfCells (σ (.n (shO k r))) (σ (.n (shO k r + 1))) (σ (.n (shO k r + 2)))

/-- The node a frame starts from is the node entering level `0`. -/
theorem frameNodeIn_eq (k : ℕ) (σ : Val) : frameNodeIn σ = shakeNodeIn k 0 σ := rfl

/-- The nodes above a frame's levels are the nodes entering the levels after them. -/
theorem frameNodes_eq (k levels : ℕ) (σ : Val) :
    frameNodes k levels σ = (List.range levels).map fun r ↦ shakeNodeIn k (r + 1) σ :=
  List.map_congr_left fun r _ ↦ by simp [shakeNodeIn, shNode]

end
end LeanVM.Guest.B1.LeanPcs

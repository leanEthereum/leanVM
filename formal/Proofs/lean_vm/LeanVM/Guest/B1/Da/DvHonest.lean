/-
  LeanVM.Guest.B1.Da.DvHonest

  The words an honest run of `da_verify` leaves in its buffers, as functions of the
  cells' symbols and the challenge: each blob's region (its tree over its cells' digests, its
  running sum), the regions' bases, the tree over the blobs' roots.

  `da_verify` checks Benedikt Wagner's LeanDA witnesses (`Da.MatrixWitness.Opens`), as ported here.
-/

module

public import LeanVM.Guest.B1.Da.VerifyMath
public import LeanVM.Guest.B1.Da.AtBase
public import LeanVM.Guest.B1.Da.CellComplete
public import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.B1.Da.LevelsComplete
import LeanVM.Guest.B1.Da.Help
import LeanVM.ToMathlib.Finset
import Mathlib.Data.List.GetD

/-!
# `da_verify`'s honest words

For `r` blobs of cells `syms i h` (`128` symbols each) padded to `2^L`, the challenge `z`:

* `colWs z h`: column `h`'s weights, the dual codeword on the cell `h` (`dualAt z (128 h + e)`);
  `cellDot syms z i h`: cell `(i, h)`'s dot product with them; `runSum syms z i h`: blob `i`'s
  running sum after `h` columns.
* `blobLeaves syms i`: blob `i`'s leaves, its cells' digests; `regionCells syms z i`: its region,
  `DA_REGION` words: the tree over its leaves (`765`), three zeros, the running sums `0 … 128`.
* `rootsCells`: `da_verify`'s buffer of the tree over the blob roots and the padding blobs' roots.
* `runSum_succ`, `runSum_zero`,
  `runSum_full` (orthogonality).
-/

namespace LeanVM.Guest.B1.Da

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest

@[expose] public section

section
variable (r L : ℕ) (syms : ℕ → ℕ → List E) (z : E)

/-- Column `h`'s weights: the dual codeword on the cell `h`. -/
def colWs (h : ℕ) : List E := (List.range 128).map fun e => dualAt z (128 * h + e)

/-- Cell `(i, h)`'s dot product with its column's weights. -/
def cellDot (i h : ℕ) : E :=
  ((List.range LeanDa.cellSymbols).map fun e => (colWs z h).getD e 0 * (syms i h).getD e 0).sum

/-- Blob `i`'s running sum after `h` columns. -/
def runSum (i h : ℕ) : E := ((List.range h).map (cellDot syms z i)).sum

/-- Blob `i`'s leaves: its cells' digests. -/
def blobLeaves (i : ℕ) : List LeanPcs.Digest320 := (List.range 128).map (cellD syms i)

/-- **Blob `i`'s region**: the tree over its leaves, three zeros, its running sums. -/
def regionCells (i : ℕ) : List E :=
  levelCells (blobLeaves syms i) 7 ++ [0, 0, 0] ++ (List.range 129).map (runSum syms z i)

/-- The blob roots and the padding blobs' roots. -/
def rootLeaves : List LeanPcs.Digest320 := (List.range (2 ^ L)).map (blobLeaf r syms)

/-- **The tree over the blob roots**, `6·2^L` words. -/
def rootsCells : List E := levelCells (rootLeaves r L syms) L ++ [0, 0, 0]

end

theorem length_blobLeaves (syms : ℕ → ℕ → List E) (i : ℕ) : (blobLeaves syms i).length = 128 := by
  simp [blobLeaves]

theorem length_regionCells (syms : ℕ → ℕ → List E) (z : E) (i : ℕ) :
    (regionCells syms z i).length = guest_const% DA_REGION := by
  rw [regionCells, List.length_append, List.length_append,
    length_levelCells (by rw [length_blobLeaves]; norm_num)]
  simp

theorem length_rootLeaves (r L : ℕ) (syms : ℕ → ℕ → List E) : (rootLeaves r L syms).length = 2 ^ L := by
  simp [rootLeaves]

theorem length_rootsCells (r L : ℕ) (syms : ℕ → ℕ → List E) : (rootsCells r L syms).length = 6 * 2 ^ L := by
  rw [rootsCells, List.length_append, length_levelCells (length_rootLeaves r L syms)]
  have := Nat.one_le_two_pow (n := L)
  simp only [List.length_cons, List.length_nil]
  omega

/-! ## Reading blocks -/

/-- Word `k` of a buffer read at its base. -/
theorem loadHolds_of_reads {rd : Reader} {p : E} {xs : List E} (h : ReadsAt rd p xs) {k : ℕ}
    (hk : k < xs.length) {v : E} (hv : xs.getD k 0 = v) : LoadHolds rd p k v := by
  rw [← hv, List.getD_eq_getElem _ _ hk]
  exact h k hk

/-! ## The running sums -/

section
variable {syms : ℕ → ℕ → List E} {z : E}

theorem runSum_zero (i : ℕ) : runSum syms z i 0 = 0 := by simp [runSum]

theorem runSum_succ (i h : ℕ) : runSum syms z i (h + 1) = runSum syms z i h + cellDot syms z i h := by
  simp [runSum, List.range_succ]

/-- **A blob orthogonal to the dual codeword has running sum zero after its `128` columns.** -/
theorem runSum_full {i : ℕ}
    (hdot : ∑ h ∈ Finset.range 128, ∑ e ∈ Finset.range 128,
      dualAt z (128 * h + e) * (syms i h).getD e 0 = 0) :
    runSum syms z i 128 = 0 := by
  rw [runSum, ← Finset.sum_range_eq_sum_map_range]
  refine (Finset.sum_congr rfl fun h hh => ?_).trans hdot
  rw [cellDot, ← Finset.sum_range_eq_sum_map_range]
  refine Finset.sum_congr rfl fun e he => ?_
  have he' := Finset.mem_range.mp he
  simp [colWs, List.getD_eq_getElem?_getD, he']

/-- **A cell's check returns its digest's cells and its dot product.** -/
theorem cellRets_eq (i h : ℕ) :
    cellRets (syms i h) (colWs z h) = digestCells1 (cellD syms i h) ++ [cellDot syms z i h] := rfl

/-! ## Words of a region -/

theorem regionCells_leaf {i h j : ℕ} (hh : h < 128) (hj : j < 3) :
    (regionCells syms z i).getD (3 * h + j) 0 = (digestCells1 (cellD syms i h)).getD j 0 := by
  rw [regionCells, List.append_assoc, levelCells_leaf _ _ _ (by rw [length_blobLeaves]; exact hh) hj]
  simp [blobLeaves, hh]

theorem regionCells_sum {i h : ℕ} (hh : h ≤ 128) :
    (regionCells syms z i).getD (guest_const% DA_SUM + h) 0 = runSum syms z i h := by
  have hl := length_levelCells (k := 7) (length_blobLeaves syms i)
  rw [regionCells, List.getD_append_right _ _ _ _ (by simp [hl])]
  simp [hl, List.getD_eq_getElem?_getD, show h < 129 by omega]

end

end
end LeanVM.Guest.B1.Da

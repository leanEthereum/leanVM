module

public import LeanVM.Guest.DecoderTables.Lanes
import LeanVM.Guest.DecoderTables.Locs
import Mathlib.Tactic.NormNum

/-!
# The guest's packed frame cells, checked

Every frame cell of the table `guestLocsList` is below `2^16` (`guestLocsList_lt`,
`guestLocsList_cell_lt`).
-/

namespace LeanVM.Guest.DecoderTables

@[expose] public section

theorem toArray_getD' {α : Type} (l : List α) (j : ℕ) (d : α) :
    l.toArray.getD j d = l.getD j d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- A row of the packed table, as arrays, is its list's. -/
theorem guestLanes_getD (r : ℕ) : guestLanes.getD r #[] = (guestLanesList.getD r []).toArray := by
  rw [guestLanes, guestLocsLit, toArray_getD', List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  cases guestLanesList[r]? <;> rfl

/-- Every frame cell below `2^16`. -/
theorem guestLocsList_cell_lt {r : List ℕ} (hr : r ∈ guestLocsList) {x : ℕ} (hx : x ∈ r) :
    x < 65536 := by
  have h := guestLocsList_lt
  rw [List.all_eq_true] at h
  have h' := h r hr
  rw [List.all_eq_true] at h'
  exact of_decide_eq_true (h' x hx)

end

end LeanVM.Guest.DecoderTables

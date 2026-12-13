module

public import LeanVM.Guest.DecoderTables.Lanes
import LeanVM.Guest.DecoderTables.Locs
import Mathlib.Tactic.NormNum

/-!
# The guest's packed frame cells, checked

`locAt j i` (`Lanes.lean`) is function `j`'s frame cell `i` of the table `guestLocsList`, for every
function `j`: the slots name each function's group and lane (`guestSlots_ok`, by the kernel's
evaluation of the slots and groups, numbers only, one walk of the slots), and every cell is below
`2^16` (`guestLocsList_lt`), so the lane of a packed number is the cell (`packLanes_cell`).
-/

namespace LeanVM.Guest.DecoderTables

@[expose] public section

/-- Each function's slot names a group, whose lane is the function (a linear walk of the slots). -/
theorem guestSlots_ok : guestSlotsList.zipIdx.all (fun p ↦
    1 ≤ p.1 / 4 && (guestLaneGroups.getD (p.1 / 4 - 1) [])[p.1 % 4]? == some p.2) = true := by
  decide +kernel

/-- A slot for every function. -/
theorem guestSlotsList_length : guestSlotsList.length = guestLocsList.length := by decide +kernel

theorem toArray_getD' {α : Type} (l : List α) (j : ℕ) (d : α) :
    l.toArray.getD j d = l.getD j d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

/-- A row of the packed table, as arrays, is its list's. -/
theorem guestLanes_getD (r : ℕ) : guestLanes.getD r #[] = (guestLanesList.getD r []).toArray := by
  rw [guestLanes, guestLocsLit, toArray_getD', List.getD_eq_getElem?_getD,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  cases guestLanesList[r]? <;> rfl

/-- An entry of the packed table is its list's. -/
theorem guestLanes_entry (r i : ℕ) :
    (guestLanes.getD r #[]).getD i 0 = (guestLanesList.getD r []).getD i 0 := by
  rw [guestLanes_getD]; exact toArray_getD' _ _ _

/-- Group `g`'s row of the packed table. -/
theorem guestLanesList_group (g : ℕ) : guestLanesList.getD (g + 1) [] =
    packLanes ((guestLaneGroups.getD g []).map fun j ↦ guestLocsList.getD j []) := by
  rw [guestLanesList, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getD_eq_getElem?_getD (l := guestLaneGroups)]
  cases guestLaneGroups[g]? <;> rfl

/-- Every frame cell below `2^16`. -/
theorem guestLocsList_cell_lt {r : List ℕ} (hr : r ∈ guestLocsList) {x : ℕ} (hx : x ∈ r) :
    x < 65536 := by
  have h := guestLocsList_lt
  rw [List.all_eq_true] at h
  have h' := h r hr
  rw [List.all_eq_true] at h'
  exact of_decide_eq_true (h' x hx)

/-- The rows of a group: its functions' cells, each below `2^16`. -/
theorem group_rows_lt (g : List ℕ) :
    ∀ r ∈ g.map (fun j ↦ guestLocsList.getD j []), ∀ x ∈ r, x < 65536 := by
  intro r hr x hx
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hr
  rcases getD_mem_or_nil guestLocsList j with h | h
  · exact guestLocsList_cell_lt h hx
  · rw [h] at hx; simp at hx

end

end LeanVM.Guest.DecoderTables

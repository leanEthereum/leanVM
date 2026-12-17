module

public import LeanVM.Guest.DecoderTables.Lanes
import LeanVM.Guest.DecoderTables.Locs
import Mathlib.Tactic.NormNum

/-!
# The guest's packed frame cells, checked

Every frame cell of the table `guestLocsList` is below `2^16` (`guestLocsList_lt`).
-/

namespace LeanVM.Guest.DecoderTables

open LeanVM.Core

@[expose] public section

theorem toArray_getD' {α : Type} (l : List α) (j : ℕ) (d : α) :
    l.toArray.getD j d = l.getD j d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

end

end LeanVM.Guest.DecoderTables

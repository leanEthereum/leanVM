/-
  LeanVM.Guest.Compiled.DecoderTables

  The decoder's literal table of return counts is the back end's input's.
-/

module

public import LeanVM.Guest.Compiled.Facts
public import LeanVM.Guest.DecoderTables.GuestTables

/-!
# The decoder's table of the back end's input

`DecoderTables.guestRetCounts` holds each function's number of return words. The kernel compares
the table, past `__jump_tables`, with the back end's input (`GuestData.guestInfo`)
(`retCounts_list`), which gives it for every function `1 ≤ j < nFns` (`guestRetCounts_eq`).
-/

namespace LeanVM.Guest

open LeanVM.Core LeanVM.Compiler LeanVM.Guest.Compiled LeanVM.Guest.DecoderTables

@[expose] public section

theorem retCounts_list : guestRetCountsList.tail = GuestData.guestInfo.map (·.2.2.1) := by
  decide +kernel

theorem getD_toArray_succ {α : Type} (l : List α) (i : ℕ) (d : α) :
    l.toArray.getD (i + 1) d = l.tail.getD i d := by
  cases l <;> simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem infoOf_getElem {i : ℕ} (hi : i + 1 < nFns) :
    ∃ hg : i < GuestData.guestInfo.length, infoOf (i + 1) = GuestData.guestInfo[i]'hg := by
  have hg : i < GuestData.guestInfo.length := by
    rw [GuestData.guestInfo_length]
    have := coreProgram_length_succ
    rw [coreProgram_length] at this
    omega
  refine ⟨hg, ?_⟩
  unfold infoOf
  rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hg]

/-- **The decoder's return counts** are the back end's input's. -/
theorem guestRetCounts_eq : ∀ j, 1 ≤ j → j < nFns → guestRetCounts.getD j 0 = (infoOf j).2.2.1 := by
  intro j h1 h2
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨hg, e⟩ := infoOf_getElem h2
  rw [guestRetCounts, getD_toArray_succ, retCounts_list,
    List.getD_eq_getElem _ _ (by simp [hg]), List.getElem_map, e]

end
end LeanVM.Guest

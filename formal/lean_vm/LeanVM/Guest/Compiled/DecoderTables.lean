/-
  LeanVM.Guest.Compiled.DecoderTables

  The decoder's literal tables of return counts and self cells are the back end's input's.
-/

module

public import LeanVM.Guest.Compiled.Facts
public import LeanVM.Guest.DecoderTables.GuestTables
import LeanVM.ToMathlib.List

/-!
# The decoder's tables of the back end's input

`DecoderTables.guestRetCounts` holds each function's number of return words, and
`DecoderTables.guestSelfCells` each function's self cell: `2 +` its number of arguments for a
registered loop helper (a loop helper whose loop entry says its frames are reserved in one run,
`registered_iff`), `0` for another. The kernel compares both tables, past `__jump_tables`, with
the core program and the back end's input (`GuestData.guestInfo`) side by side (`retCounts_list`,
`selfCells_list`), which gives them for every function `1 ≤ j < nFns` (`guestRetCounts_eq`,
`guestSelfCells_eq`).
-/

namespace LeanVM.Guest

open LeanVM.Core LeanVM.Compiler LeanVM.Guest.Compiled LeanVM.Guest.DecoderTables

@[expose] public section

theorem retCounts_list : guestRetCountsList.tail = GuestData.guestInfo.map (·.2.2.1) := by
  decide +kernel

theorem selfCells_list : guestSelfCellsList.tail = (coreProgram.zip GuestData.guestInfo).map
    fun p => if p.1.loop && p.2.2.2.2.1.1 then 2 + p.1.params.length else 0 := by
  decide +kernel

theorem coreOf_info {i : ℕ} (hi : i + 1 < nFns) :
    ∃ (hc : i < coreProgram.length) (hg : i < GuestData.guestInfo.length),
      coreOf (i + 1) = coreProgram[i]'hc ∧ infoOf (i + 1) = GuestData.guestInfo[i]'hg := by
  have hc : i < coreProgram.length := by have := coreProgram_length_succ; omega
  have hg : i < GuestData.guestInfo.length := by
    rw [GuestData.guestInfo_length]; rw [coreProgram_length] at hc; exact hc
  refine ⟨hc, hg, ?_, ?_⟩
  · rw [coreOf_eq (by omega) hi]
    simp only [Nat.add_sub_cancel]
  · unfold infoOf
    rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hg]

/-- **The decoder's self cells** are the back end's input's: past the arguments for a registered
loop helper, `0` for another function. -/
theorem guestSelfCells_eq : ∀ j, 1 ≤ j → j < nFns → guestSelfCells.getD j 0 =
    if (coreOf j).loop && (infoOf j).2.2.2.1.1 then 2 + (coreOf j).params.length else 0 := by
  intro j h1 h2
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨hc, hg, e1, e2⟩ := coreOf_info h2
  have hz : i < ((coreProgram.zip GuestData.guestInfo).map
      fun p => if p.1.loop && p.2.2.2.2.1.1 then 2 + p.1.params.length else 0).length := by
    simp [hc, hg]
  rw [List.getD_toArray, show guestSelfCellsList.getD (i + 1) 0 = guestSelfCellsList.tail.getD i 0 by
    cases guestSelfCellsList <;> simp, selfCells_list, List.getD_eq_getElem _ _ hz, List.getElem_map,
    List.getElem_zip, e1, e2]

/-- **The decoder's return counts** are the back end's input's. -/
theorem guestRetCounts_eq : ∀ j, 1 ≤ j → j < nFns → guestRetCounts.getD j 0 = (infoOf j).2.2.1 := by
  intro j h1 h2
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨-, hg, -, e2⟩ := coreOf_info h2
  rw [List.getD_toArray, show guestRetCountsList.getD (i + 1) 0 = guestRetCountsList.tail.getD i 0 by
    cases guestRetCountsList <;> simp, retCounts_list, List.getD_eq_getElem _ _ (by simp [hg]),
    List.getElem_map, e2]

end
end LeanVM.Guest

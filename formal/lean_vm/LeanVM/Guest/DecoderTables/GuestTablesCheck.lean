module

public import LeanVM.Guest.DecoderTables.GuestTables
public import LeanVM.Guest.CoreData
import all LeanVM.Guest.Data.Functions
import LeanVM.ToMathlib.List

/-!
# The guest decoder's tables, checked

The entry pcs and argument counts of `GuestTables.lean` are the guest's: for every function
`j < nFns`, `(fnOf j).entryPc` and `(coreOf j).params.length` (`0` for `__jump_tables`), each one
equality of lists the kernel evaluates. The return counts and the self cells are the back end's
input's (`Guest/Compiled/DecoderTables.lean`).
-/

namespace LeanVM.Guest.DecoderTables

open LeanVM.Guest

@[expose] public section

theorem listElementOrDefault_eq_getD {α : Type} (l : List α) (j : ℕ) (d : α) :
    listElementOrDefault l j d = l.getD j d := by
  induction l generalizing j with
  | nil => rfl
  | cons a l ih => cases j <;> simp [listElementOrDefault, ih]

theorem getD_map_eq {α β : Type} (f : α → β) (l : List α) (j : ℕ) (d : α) (e : β) (h : e = f d) :
    (l.map f).getD j e = f (listElementOrDefault l j d) := by
  subst h
  simp [List.getD_eq_getElem?_getD, listElementOrDefault_eq_getD]

theorem guestEntriesList_eq : guestEntriesList = Data.functions.map (·.entryPc) := by
  decide +kernel

theorem guestArgCountsList_eq : guestArgCountsList = 0 :: coreProgram.map (·.params.length) := by
  decide +kernel

/-- **Function `j`'s entry pc.** -/
theorem guestEntries_fnOf (j : ℕ) : guestEntries.getD j 0 = (fnOf j).entryPc := by
  rw [List.getD_toArray, guestEntriesList_eq, getD_map_eq (d := default) (e := 0)] <;> rfl

/-- **Function `j`'s number of arguments**, `1 ≤ j`. -/
theorem guestArgCounts_coreOf {j : ℕ} (hj : 1 ≤ j) :
    guestArgCounts.getD j 0 = (coreOf j).params.length := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [List.getD_toArray, guestArgCountsList_eq, List.getD_cons_succ,
    getD_map_eq (d := default) (e := 0)] <;> rfl

end
end LeanVM.Guest.DecoderTables

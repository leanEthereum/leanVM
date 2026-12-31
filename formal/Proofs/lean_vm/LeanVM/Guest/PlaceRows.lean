/-
  LeanVM.Guest.PlaceRows

  The rows of the decoder's table of place codes, as a packed table reads them.
-/

module

public import LeanVM.Compiler.PlaceTable
public import LeanVM.Guest.DecoderTables.GuestPlaces

/-!
# A function's places are the decoder's

The decoder's table lists the code of each value's place, function by function, in runs (`DecoderTables.guestPlacesRuns`), which the kernel joins once each (`flatR`). The placed functions' tables (`PlaceTable`) hold the same codes, packed: `isRow_of_eq` asks the kernel for the equation of one table with the table of its row (`PlaceTable.ofRow`), and gives every lookup (`PlaceTable.IsRow`).
-/

namespace LeanVM.Guest

open LeanVM.Core LeanVM.Compiler

@[expose] public section

/-- The codes of the places of `guestTraced`'s entry `j`. -/
noncomputable def rowOf (j : ℕ) : List ℕ := flatR (DecoderTables.guestPlacesRuns.getD (j + 1) [])

/-- Whether `c` is below `2^40`, and `r`. A definition of its own, unfolded at each number: the kernel's recursion does
not deepen along the row. -/
noncomputable def smallStep (c : ℕ) (r : Bool) : Bool :=
  Bool.rec (motive := fun _ => Bool) false r (Nat.blt c 1099511627776)

/-- Every number is below `2^40`, and `r`. -/
noncomputable def smallR (row : List ℕ) (r : Bool) : Bool :=
  List.rec (motive := fun _ => Bool) r (fun c _ r => smallStep c r) row

theorem smallStep_iff (c : ℕ) (r : Bool) : smallStep c r = true ↔ c < 2 ^ 40 ∧ r = true := by
  unfold smallStep
  cases h : Nat.blt c 1099511627776 with
  | false =>
      refine ⟨fun h => (Bool.false_ne_true h).elim, fun hc => ?_⟩
      have := Nat.blt_eq.mpr hc.1
      exact absurd (h.symm.trans this) Bool.false_ne_true
  | true => exact ⟨fun hr => ⟨Nat.blt_eq.mp h, hr⟩, And.right⟩

theorem smallR_iff (r : Bool) : ∀ row : List ℕ, smallR row r = true ↔ (∀ c ∈ row, c < 2 ^ 40) ∧ r = true
  | [] => by simp [smallR]
  | c :: row => by
      rw [show smallR (c :: row) r = smallStep c (smallR row r) from rfl, smallStep_iff, smallR_iff r row,
        List.forall_mem_cons, and_assoc]

/-- Every number of every row is below `2^40`. -/
noncomputable def rowsSmall (rows : List (List ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun row _ r => smallR row r) rows

theorem rowsSmall_get : ∀ (rows : List (List ℕ)), rowsSmall rows = true → ∀ row ∈ rows, ∀ c ∈ row, c < 2 ^ 40
  | [], _, _, h => absurd h List.not_mem_nil
  | row :: rows, h, r, hr => by
      have h' := (smallR_iff (rowsSmall rows) row).mp h
      rcases List.mem_cons.mp hr with rfl | hr
      · exact h'.1
      · exact rowsSmall_get rows h'.2 r hr

theorem rows_small : rowsSmall (flatR DecoderTables.guestPlacesRuns) = true := by
  decide +kernel

theorem rowOf_small (j : ℕ) : ∀ c ∈ rowOf j, c < 2 ^ 40 := by
  intro c hc
  unfold rowOf at hc
  rw [flatR_eq, List.getD_eq_getElem?_getD] at hc
  cases h : DecoderTables.guestPlacesRuns[j + 1]? with
  | none => rw [h] at hc; exact absurd hc List.not_mem_nil
  | some runs =>
      rw [h] at hc
      obtain ⟨run, hrun, hc⟩ := List.mem_flatten.mp hc
      refine rowsSmall_get _ rows_small run ?_ c hc
      rw [flatR_eq]
      exact List.mem_flatten.mpr ⟨runs, List.mem_of_getElem? h, hrun⟩

/-- **The table of entry `j`'s row has the row's places.** -/
theorem isRow_of_eq {t : PlaceTable} {j n N : ℕ} (hl : PlaceTable.lenR (rowOf j) = N) (hn : Nat.ble N (Nat.mul 64 n) = true)
    (ht : t = .ofRow n (rowOf j)) : t.IsRow (rowOf j) :=
  PlaceTable.isRow_of ht (by rw [← PlaceTable.lenR_eq, hl]; exact Nat.le_of_ble_eq_true hn) (rowOf_small j)

end
end LeanVM.Guest

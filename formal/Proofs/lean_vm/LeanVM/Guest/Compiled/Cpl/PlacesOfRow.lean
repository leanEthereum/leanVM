/-
  LeanVM.Guest.Compiled.Cpl.PlacesOfRow

  The places of a packed table equal to the decoder's row are the row's codes.
-/

module

public import LeanVM.Guest.Compiled.Cpl.At
public import LeanVM.Guest.PlaceRows
import LeanVM.Guest.DecodeR.Cells

/-!
# The decoder's places from the packed table

The decoder reads a function's places in a row of codes (`placesRow`), and the checks in a packed table (`PlaceTable`).
`rowOf_eq`: the row read from its runs is that row. `placesAre_of_isRow`: a table that is the row (`IsRow`) gives the
places the row says (`PlacesAre`), if every value the core function names is below the row's length.
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Core

@[expose] public section

/-- **The row of runs is the decoder's row** (`placesRow`). -/
theorem rowOf_eq (j : ℕ) : rowOf j = placesRow j := by
  rw [rowOf, placesRow, DecoderTables.guestPlacesList, flatR_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases DecoderTables.guestPlacesRuns[j + 1]? <;> rfl

/-- Every place a code below `2^40` gives has the code. -/
theorem codeOf_unpackLoc (c : ℕ) : codeOf (unpackLoc c) = some c := by
  have hs : Nat.shiftRight c 20 = c / 2 ^ 20 := Nat.shiftRight_eq_div_pow c 20
  have hm : Nat.land c 1048575 = c % 2 ^ 20 := Nat.and_two_pow_sub_one_eq_mod c 20
  unfold unpackLoc
  rw [hs, hm]
  cases h : c / 2 ^ 20 with
  | zero =>
      have hc : c < 2 ^ 20 := by omega
      cases c with
      | zero => rfl
      | succ c => simp only [codeOf]; rw [ite_eq_left ⟨Nat.succ_pos c, hc⟩]
  | succ e =>
      simp only [codeOf, Nat.mod_lt c (show 0 < 2 ^ 20 by decide), ↓reduceIte, Option.some.injEq]
      omega

/-- **The places of a table that is the decoder's row are the row's codes** (`PlacesAre`): the core function's values
are all that is left to check. -/
theorem placesAre_of_isRow {f : Fn} {t : PlaceTable} {row : List ℕ} (ht : t.IsRow row)
    (h : valsBelow f row.length = true) : PlacesAre f t.locs row := by
  simp only [valsBelow, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Nat.blt_eq, List.isEmpty_iff] at h
  refine ⟨fun v l hl => ?_, fun k hk => ?_, fun v hv => ?_⟩
  · rw [PlaceTable.locs_get] at hl
    by_contra hne
    rw [PlaceTable.places_of_ne fun k e => hne (by rw [e])] at hl
    cases hl
  · rw [PlaceTable.locs_get, PlaceTable.places_n, PlaceTable.find_eq, ht.code, codeOf_unpackLoc,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  · obtain ⟨⟨hp, ht⟩, hi⟩ := h v hv
    obtain ⟨p, t, i⟩ := v
    change p = [] at hp
    change t = 0 at ht
    subst hp ht
    exact ⟨rfl, hi⟩

end
end LeanVM.Guest.Compiled.Cpl

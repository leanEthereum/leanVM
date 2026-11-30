module

public import LeanVM.Guest.DecoderTables.Entries
public import LeanVM.Guest.Fast.PreSig
import all LeanVM.Protocol.Extraction.Fast.SortedMap

/-!
# The guest's tables, their largest entries, by evaluation

The largest entry pc (below `2^19`), argument count (`56`, `main_loop2`'s) and return count (`10`)
of the guest's tables (`GuestTables.lean`, literals of the decoder program), and how often an entry
pc repeats (never: they increase, a linear check); the frame cells' bound is
`Decoder.guestLocsList_lt` (`Locs.lean`). From them, read at any index: `entry_lt`, `argCount_le`,
`retCount_le`. And the pc table's functions at a pc code (`pcFold_getD`, `pcCode`).
-/

namespace LeanVM.Ram.Lang.Bounds

open LeanVM.Ram.Lang.Decoder LeanVM.Guest LeanVM.Guest.Located LeanVM.Extraction.Fast
open LeanVM.Parameters

public section

/-- Every entry pc is below `2^19`. -/
theorem guestEntriesList_lt : guestEntriesList.all (· < 2 ^ 19) = true := by decide +kernel

/-- Every argument count is at most `56`. -/
theorem guestArgCountsList_le : guestArgCountsList.all (· ≤ 56) = true := by decide +kernel

/-- Every return count is at most `10`. -/
theorem guestRetCountsList_le : guestRetCountsList.all (· ≤ 10) = true := by decide +kernel

/-- The entry pcs increase, a linear check (the quadratic count of each peaked over `12 GB`). -/
theorem guestEntriesList_chain : guestEntriesList.IsChain (· < ·) := by decide +kernel

/-- An entry pc is the entry of at most two functions (of one: they increase). -/
theorem guestEntriesList_count : guestEntriesList.all (fun e ↦ guestEntriesList.count e ≤ 2) =
    true := by
  have hp : guestEntriesList.Pairwise (· < ·) :=
    List.isChain_iff_pairwise.mp guestEntriesList_chain
  have hn : guestEntriesList.Nodup := hp.imp Nat.ne_of_lt
  rw [List.all_eq_true]
  intro e _
  have := List.nodup_iff_count_le_one.mp hn e
  exact decide_eq_true (by omega)

/-! ## At any index -/

theorem toArray_getD_le_of_all {l : List ℕ} {B : ℕ} (h : l.all (· ≤ B) = true) (j : ℕ) :
    l.toArray.getD j 0 ≤ B := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  rw [List.all_eq_true] at h
  cases hj : l[j]? with
  | none => simp
  | some x =>
    simp only [Option.getD_some]
    exact of_decide_eq_true (h x (List.mem_of_getElem? hj))

theorem argCount_le (j : ℕ) : guestArgCounts.getD j 0 ≤ 56 :=
  toArray_getD_le_of_all guestArgCountsList_le j

theorem retCount_le (j : ℕ) : guestRetCounts.getD j 0 ≤ 10 :=
  toArray_getD_le_of_all guestRetCountsList_le j

theorem entry_lt (j : ℕ) : guestEntries.getD j 0 < 2 ^ 19 := by
  have h := guestEntriesList_lt
  rw [List.all_eq_true] at h
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  cases hj : guestEntriesList[j]? with
  | none => simp
  | some x =>
    simp only [Option.getD_some]
    exact of_decide_eq_true (h x (List.mem_of_getElem? hj))

theorem guestEntries_getD (j : ℕ) : guestEntries.getD j 0 = guestEntriesList.getD j 0 := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

theorem range_countP_getD (e : ℕ) : ∀ l : List ℕ,
    (List.range l.length).countP (fun j ↦ decide (l.getD j 0 = e)) = l.count e
  | [] => by simp
  | a :: l => by
    rw [List.length_cons, List.range_succ_eq_map, List.countP_cons, List.countP_map,
      List.count_cons]
    have := range_countP_getD e l
    simp only [Function.comp_def, List.getD_cons_succ, List.getD_cons_zero] at this ⊢
    rw [this]
    by_cases h : a = e <;> simp [h]

/-! ## The pc table -/

/-- The code of function `j`'s entry pc. -/
@[expose] def pcCode (j : ℕ) : ℕ := laneCode (addressOfIndex (guestEntries.getD j 0))

theorem addEntry_eq (m : SortedMap ℕ (List ℕ)) (j : ℕ) :
    addEntry m j = m.insert (pcCode j) (j :: m.getD (pcCode j) []) := rfl

/-- The functions the fold files at pc code `k`: those whose entry has that code, latest first. -/
theorem pcFold_getD : ∀ (l : List ℕ) (m : SortedMap ℕ (List ℕ)) (k : ℕ),
    (l.foldl addEntry m).getD k [] =
      (l.filter fun j ↦ decide (pcCode j = k)).reverse ++ m.getD k []
  | [], m, k => by simp
  | j :: l, m, k => by
    rw [List.foldl_cons, pcFold_getD l _ k, addEntry_eq, SortedMap.getD_insert]
    by_cases h : pcCode j = k
    · subst h
      simp
    · simp [h]

/-! ## The preconditions' known words -/

open LeanVM.Guest.Exec LeanVM.Guest.Fast in
/-- The exponent of a known word (`Sym`): `0` for `zero`. -/
@[expose] def symExp : Sym → ℕ
  | .zero => 0
  | .gp e => e
  | .fpg e => e

end

end LeanVM.Ram.Lang.Bounds

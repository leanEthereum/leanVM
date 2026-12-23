module

public import ProverAsm.Model.Gkr.Products.Runs

/-!
# Rows written run by run, and windows of rows

The rows `LayerState.rowsOfRuns` writes are the range's rows in order when a covered row's identity form is
its ordinary form (`rowsOfRuns_toList`); windows of a range, concatenated, are the range
(`windows_range'`); and rows of four values, concatenated, are a table read by `i / 4` and
`i % 4` (`flatMap_rows4`).
-/

@[expose] public section

namespace ProverAsm.Model.Gkr

open LeanVM.Parameters LeanVM.Prover

theorem getD_fullT (v : Array E) (n : Nat) {i : Nat} (hi : i < 4 * n) (d : E) :
    (fullT v n).getD i d = v.getD i 1 := by
  simp [fullT, Array.getD_eq_getD_getElem?, hi]

theorem size_fullT (v : Array E) (n : Nat) : (fullT v n).size = 4 * n := by simp [fullT]

theorem getD_ge {v : Array E} {i : Nat} (h : v.size ≤ i) (d : E) : v.getD i d = d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

theorem foldl_append_toList {α : Type} (g : α → Array E) : ∀ (l : List α) (a : Array E),
    (l.foldl (fun acc x ↦ acc ++ g x) a).toList = a.toList ++ l.flatMap fun x ↦ (g x).toList
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, foldl_append_toList g l, Array.toList_append, List.flatMap_cons,
      List.append_assoc]

private theorem foldl_runs_toList (f : Nat → Bool → Array E) :
    ∀ (L : List ((Nat × Nat) × Bool)) (a : Array E),
      (L.foldl (fun acc run ↦
        (List.range' run.1.1 (run.1.2 - run.1.1)).foldl (fun acc row ↦ acc ++ f row run.2) acc) a).toList =
        a.toList ++ (runRows L).flatMap fun x ↦ (f x.1 x.2).toList
  | [], a => by simp [runRows]
  | run :: L, a => by
    rw [List.foldl_cons, foldl_runs_toList f L, foldl_append_toList, runRows_cons,
      List.flatMap_append, List.flatMap_map, List.append_assoc]

/-- **The rows written run by run are the range's rows in order**, when a covered row of the
range is the same either way. -/
theorem rowsOfRuns_toList (f : Nat → Bool → Array E) {ones : List (Nat × Nat)} (hs : Sorted ones)
    (lo hi : Nat) (hf : ∀ row, lo ≤ row → row < hi → Covered ones row → f row true = f row false) :
    (LayerState.rowsOfRuns f (lo, hi) ones).toList =
      (List.range' lo (hi - lo)).flatMap fun row ↦ (f row false).toList := by
  obtain ⟨h1, h2⟩ := runs_rows hs lo hi
  rw [LayerState.rowsOfRuns, foldl_runs_toList, Array.toList_empty, List.nil_append, ← h1, List.flatMap_map]
  apply List.flatMap_congr
  intro x hx
  cases hx2 : x.2
  · rfl
  · have hmem : x.1 ∈ List.range' lo (hi - lo) := h1 ▸ List.mem_map_of_mem hx
    rw [List.mem_range'_1] at hmem
    rw [hf x.1 hmem.1 (by omega) (h2 x hx hx2)]

/-- **The rows written run by run** are the range's rows in order, each in its form for whether a
run of `ones` holds it. -/
theorem rowsOfRuns_flags (f : Nat → Bool → Array E) {ones : List (Nat × Nat)} (hs : Sorted ones)
    (lo hi : Nat) :
    (LayerState.rowsOfRuns f (lo, hi) ones).toList =
      (List.range' lo (hi - lo)).flatMap fun row ↦ (f row (decide (Covered ones row))).toList := by
  rw [LayerState.rowsOfRuns, foldl_runs_toList, Array.toList_empty, List.nil_append, runs_flags hs,
    List.flatMap_map]

/-- **`fold_scalar`'s window's rows**: row `row` of `base .. base + n` folded, or the identity when
a run of `identity` holds it. -/
theorem foldedRows_flags (v : Array E) (r : E) {identity : List (Nat × Nat)} (hs : Sorted identity)
    (base n : Nat) :
    (LayerState.foldedRows v r identity base n).toList =
      (List.range' base n).flatMap fun row ↦
        (LayerState.foldRow v r row (decide (Covered identity row))).toList := by
  rw [LayerState.foldedRows, rowsOfRuns_flags _ hs, Nat.add_sub_cancel_left]

/-- **Windows of a range, concatenated, are the range.** -/
theorem windows_range' (N R : Nat) (hR : 0 < R) :
    (List.range ((N + R - 1) / R)).flatMap
      (fun index ↦ List.range' (index * R) (min (index * R + R) N - index * R)) =
      List.range' 0 N := by
  have key : ∀ k, (List.range k).flatMap
      (fun index ↦ List.range' (index * R) (min (index * R + R) N - index * R)) =
      List.range' 0 (min (k * R) N) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton]
      by_cases hk : N ≤ k * R
      · rw [show min (k * R + R) N - k * R = 0 by omega, List.range'_zero, List.append_nil]
        congr 1; rw [Nat.succ_mul]; omega
      · have hsplit := range'_split (a := 0) (b := k * R) (c := min (k * R + R) N) (by omega)
          (by omega)
        simp only [Nat.sub_zero] at hsplit
        rw [show min (k * R) N = k * R by omega, hsplit]
        congr 1; rw [Nat.succ_mul]
  rw [key]
  congr 1
  have h1 := Nat.div_add_mod (N + R - 1) R
  have h2 := Nat.mod_lt (N + R - 1) hR
  rw [Nat.mul_comm] at h1
  have : N ≤ (N + R - 1) / R * R := by omega
  omega

/-- **Rows of four values, concatenated**, are the table whose entry `i` is row `s + i / 4`'s
value `i % 4`. -/
theorem flatMap_rows4' (w : Nat → Nat → E) (s : Nat) : ∀ m,
    (List.range' s m).flatMap (fun row ↦ [w row 0, w row 1, w row 2, w row 3]) =
      (List.range (4 * m)).map fun i ↦ w (s + i / 4) (i % 4)
  | 0 => by simp
  | m + 1 => by
    rw [List.range'_concat, List.flatMap_append, flatMap_rows4' w s m, List.flatMap_singleton,
      show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by omega, List.range_succ, List.range_succ,
      List.range_succ, List.range_succ]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]
    congr 1
    simp only [Nat.one_mul]
    refine List.cons_eq_cons.mpr ⟨by congr 1 <;> omega, List.cons_eq_cons.mpr ⟨by congr 1 <;> omega,
      List.cons_eq_cons.mpr ⟨by congr 1 <;> omega, List.cons_eq_cons.mpr ⟨by congr 1 <;> omega, rfl⟩⟩⟩⟩

/-- `flatMap_rows4'` from row `0`. -/
theorem flatMap_rows4 (w : Nat → Nat → E) (m : Nat) :
    (List.range' 0 m).flatMap (fun row ↦ [w row 0, w row 1, w row 2, w row 3]) =
      (List.range (4 * m)).map fun i ↦ w (i / 4) (i % 4) := by
  rw [flatMap_rows4']; simp

/-- Entry `4k + c` of rows of four values from row `s`. -/
theorem getElem_flatMap_rows4 (w : Nat → Nat → E) (s m : Nat) {k c : Nat} (hk : k < m) (hc : c < 4)
    (d : E) :
    ((List.range' s m).flatMap fun row ↦ [w row 0, w row 1, w row 2, w row 3]).getD (4 * k + c) d =
      w (s + k) c := by
  rw [flatMap_rows4', List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (by omega), Option.map_some, Option.getD_some]
  congr 2 <;> omega

end ProverAsm.Model.Gkr

end

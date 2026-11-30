module

public import X86Bridge.BatchSumsEq

/-!
# `bytecodeSums`' loops in closed form

`formal/`'s `bytecodeSums` (`FvEntry.Batch`) writes its nonzero branch as two loops over arrays. Here: `bytecodeSums_nz`
turns them into folds (`rowAdd`, `addAt`), and `bytecodeSums_getD` reads entry `t < block` off them, the sum over the
populated rows `r ∈ [lo, hi)` of `eq[r] · ofK(table[r · block + t])`; `bytecodeSums_size`: `block` entries.
-/

@[expose] public section

namespace X86Bridge.BatchSums

open LeanVM.Parameters LeanVM.Protocol.Verifier
open LeanVM.FvEntry.Batch (block blockVars bytecodeRows bytecodeSums)

/-- The inner loop: entry `low < n` gains `g low`. -/
def addAt (g : Nat → E) (n : Nat) (s : Array E) : Array E :=
  (List.range n).foldl (fun s low => s.modify low (· + g low)) s

/-- The outer loop's body at row `r`. -/
def rowAdd (table : Array K) (eq : Array E) (s : Array E) (r : Nat) : Array E :=
  addAt (fun low => eq.getD r 0 * ofK (table.getD (r * block + low) 0)) block s

theorem bytecodeSums_nz (table : Array K) (point : List E) (h : ¬point.all (· = 0) = true) :
    bytecodeSums table point =
      (List.range' (bytecodeRows table.size).1 ((bytecodeRows table.size).2 - (bytecodeRows table.size).1)).foldl
        (rowAdd table (eqKernel (point.drop blockVars)).toArray) (Array.replicate block 0) := by
  unfold bytecodeSums
  simp only [h, Bool.false_eq_true, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range',
    List.forIn_pure_yield_eq_foldl, pure_bind, bind_pure, Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one, ← List.range_eq_range', Id.run_pure]
  rfl

theorem bytecodeSums_zero (table : Array K) (point : List E) (h : point.all (· = 0) = true) :
    bytecodeSums table point = (table.extract 0 block).map ofK := by
  unfold bytecodeSums
  simp only [h, ↓reduceIte]
  rfl

theorem addAt_size (g : Nat → E) : ∀ (n : Nat) (s : Array E), (addAt g n s).size = s.size
  | 0, _ => rfl
  | n + 1, s => by
    unfold addAt at *
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.size_modify]
    exact addAt_size g n s

theorem addAt_getD (g : Nat → E) : ∀ (n : Nat) (s : Array E) {t : Nat}, t < s.size →
    (addAt g n s).getD t 0 = s.getD t 0 + if t < n then g t else 0
  | 0, s, t, _ => by
    rw [ite_eq_right (Nat.not_lt_zero t), add_zero]
    rfl
  | n + 1, s, t, ht => by
    have ih := addAt_getD g n s ht
    have hs := addAt_size g n s
    unfold addAt at *
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
    rw [Array.getD_eq_getD_getElem? (xs := List.foldl _ s _)] at ih
    obtain ⟨x, hx⟩ : ∃ x, (List.foldl (fun s low => s.modify low fun x => x + g low) s (List.range n))[t]? = some x :=
      ⟨_, Array.getElem?_eq_getElem (by omega)⟩
    rw [hx, Option.getD_some] at ih
    rw [hx, ih]
    by_cases hn : n = t
    · rw [ite_eq_left hn, Option.map_some, Option.getD_some, ite_eq_right (by omega), ite_eq_left (by omega),
        add_zero, hn]
    · rw [ite_eq_right hn, Option.getD_some]
      by_cases ht : t < n
      · rw [ite_eq_left ht, ite_eq_left (by omega)]
      · rw [ite_eq_right ht, ite_eq_right (by omega)]

/-- **The rows' loop**: entry `t` gains row `r`'s term for each `r` of `L`. -/
theorem rows_getD (table : Array K) (eq : Array E) {t : Nat} (ht : t < block) : ∀ (L : List Nat) (s : Array E),
    s.size = block → (L.foldl (rowAdd table eq) s).size = block ∧
      (L.foldl (rowAdd table eq) s).getD t 0 =
        s.getD t 0 + (L.map fun r => eq.getD r 0 * ofK (table.getD (r * block + t) 0)).sum
  | [], s, hs => ⟨hs, by rw [List.foldl_nil, List.map_nil, List.sum_nil, add_zero]⟩
  | r :: L, s, hs => by
    have hs' : (rowAdd table eq s r).size = block := by rw [rowAdd, addAt_size, hs]
    obtain ⟨h1, h2⟩ := rows_getD table eq ht L (rowAdd table eq s r) hs'
    rw [List.foldl_cons]
    refine ⟨h1, ?_⟩
    rw [h2, rowAdd, addAt_getD _ _ _ (by omega), ite_eq_left ht, List.map_cons, List.sum_cons,
      add_assoc]

theorem replicate_getD {t : Nat} (ht : t < block) : (Array.replicate block (0 : E)).getD t 0 = 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, ite_eq_left ht]
  rfl

/-- **Entry `t` of `bytecodeSums`**, a nonzero point: the populated rows' terms. -/
theorem bytecodeSums_getD (table : Array K) (point : List E) (h : ¬point.all (· = 0) = true) {t : Nat}
    (ht : t < block) :
    (bytecodeSums table point).getD t 0 =
      ((List.range' (bytecodeRows table.size).1 ((bytecodeRows table.size).2 - (bytecodeRows table.size).1)).map
        fun r => (eqKernel (point.drop blockVars)).toArray.getD r 0 * ofK (table.getD (r * block + t) 0)).sum := by
  rw [bytecodeSums_nz table point h, (rows_getD _ _ ht _ _ Array.size_replicate).2, replicate_getD ht, zero_add]

/-- **`bytecodeSums` has `block` entries**, given a table of at least `block`. -/
theorem bytecodeSums_size (table : Array K) (point : List E) (hb : block ≤ table.size) :
    (bytecodeSums table point).size = block := by
  by_cases h : point.all (· = 0) = true
  · rw [bytecodeSums_zero table point h, Array.size_map, Array.size_extract]
    omega
  · rw [bytecodeSums_nz table point h]
    exact (rows_getD (t := 0) _ _ (by decide) _ _ Array.size_replicate).1

/-- An array as its entries. -/
theorem toList_getD (a : Array E) {n : Nat} (hn : a.size = n) : a.toList = (List.range n).map fun t => a.getD t 0 := by
  refine List.ext_getElem (by simp [hn]) fun k h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, Array.getElem_toList, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by simpa using h1)]
  rfl

end X86Bridge.BatchSums

end

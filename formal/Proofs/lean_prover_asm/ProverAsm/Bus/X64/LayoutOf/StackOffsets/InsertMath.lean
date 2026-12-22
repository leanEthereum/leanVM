module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Order

/-!
# `insertion_sort_shift_left`'s step, on lists

Step `i` of the insertion sort takes `tmp = L[i]` out and shifts the larger elements before it one
place right, a hole moving left (`holeAt L h i y`: `L` with the hole at `h` holding `y`, the
elements `L[h..i)` one place right); it ends with `tmp` in the hole (`holeAt L q i L[i]`). The result
is a permutation of `L` (`holeAt_perm`) whose first `i + 1` elements are sorted when the first `i`
of `L` were (`holeAt_sorted`). `KeyLt` is `stack_offsets`' closure as `is_less`.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

/-- `is_less(a, b)` of `stack_offsets`' key `(Reverse(sizes[i]), i)`: `a`'s key below `b`'s. -/
def KeyLt (sizes : List Nat) (a b : Nat) : Prop :=
  sizes.getD b 0 < sizes.getD a 0 ∨ sizes.getD a 0 = sizes.getD b 0 ∧ a < b

instance (sizes : List Nat) : DecidableRel (KeyLt sizes) := fun a b ↦
  inferInstanceAs (Decidable (sizes.getD b 0 < sizes.getD a 0 ∨ sizes.getD a 0 = sizes.getD b 0 ∧ a < b))

theorem keyLe_of_lt {sizes : List Nat} {a b : Nat} (h : KeyLt sizes a b) : KeyLe sizes a b := by
  unfold KeyLt KeyLe at *; omega

theorem keyLe_of_not_lt {sizes : List Nat} {a b : Nat} (h : ¬KeyLt sizes a b) : KeyLe sizes b a := by
  unfold KeyLt KeyLe at *; omega

/-- `L` with a hole at `h` holding `y`, and `L[h..i)` one place right, up to `i`. -/
def holeAt (L : List Nat) (h i y : Nat) : List Nat :=
  L.take h ++ y :: ((L.drop h).take (i - h) ++ L.drop (i + 1))

variable {L : List Nat} {h i y : Nat}

theorem getD_eq {L : List Nat} {r : Nat} (h : r < L.length) : L.getD r 0 = L[r] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- `L` itself: the hole at `i` holding `L[i]`. -/
theorem holeAt_self (hi : i < L.length) : holeAt L i i (L.getD i 0) = L := by
  unfold holeAt
  rw [Nat.sub_self, List.take_zero, List.nil_append, getD_eq hi,
    ← List.drop_eq_getElem_cons hi, List.take_append_drop]

/-- The hole's length. -/
theorem holeAt_length (hh : h ≤ i) (hi : i < L.length) : (holeAt L h i y).length = L.length := by
  unfold holeAt
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

/-- A word stored in the hole. -/
theorem holeAt_set (hh : h ≤ i) (hi : i < L.length) (y' : Nat) :
    (holeAt L h i y).set h y' = holeAt L h i y' := by
  unfold holeAt
  rw [List.set_append_right _ _ (by simp only [List.length_take]; omega)]
  simp only [List.length_take, show min h L.length = h by omega, Nat.sub_self, List.set_cons_zero]

/-- **The hole one place left**: `L[h - 1]` stored in it, the hole now at `h - 1`. -/
theorem holeAt_shift (hh0 : 0 < h) (hh : h ≤ i) (hi : i < L.length) :
    holeAt L h i (L.getD (h - 1) 0) = holeAt L (h - 1) i (L.getD (h - 1) 0) := by
  unfold holeAt
  obtain ⟨h, rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [getD_eq (by omega), List.take_succ_eq_append_getElem (by omega),
    List.append_assoc, List.singleton_append, show i - h = (i - (h + 1)) + 1 by omega,
    List.drop_eq_getElem_cons (by omega : h < L.length), List.take_succ_cons, List.cons_append]

/-- A word before the hole. -/
theorem holeAt_get_lt {r : Nat} (hr : r < h) (hh : h ≤ i) (hi : i < L.length) :
    (holeAt L h i y).getD r 0 = L.getD r 0 := by
  unfold holeAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
    List.getElem?_take_of_lt hr, ← List.getD_eq_getElem?_getD]

/-- A word after the step's range. -/
theorem holeAt_get_gt {r : Nat} (hr : i < r) (hh : h ≤ i) (hi : i < L.length) :
    (holeAt L h i y).getD r 0 = L.getD r 0 := by
  unfold holeAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_take, show min h L.length = h by omega]
  rw [show r - h = (r - h - 1) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by simp; omega)]
  simp only [List.length_take, List.length_drop, show min (i - h) (L.length - h) = i - h by omega,
    List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  congr 1
  omega

/-- **The step's result is a permutation.** -/
theorem holeAt_perm (hh : h ≤ i) (hi : i < L.length) : (holeAt L h i (L.getD i 0)).Perm L := by
  have hL : L = L.take h ++ ((L.drop h).take (i - h) ++ L.getD i 0 :: L.drop (i + 1)) := by
    conv_lhs => rw [← List.take_append_drop h L]
    congr 1
    conv_lhs => rw [← List.take_append_drop (i - h) (L.drop h)]
    congr 1
    rw [List.drop_drop, show h + (i - h) = i by omega, getD_eq hi,
      List.drop_eq_getElem_cons hi]
  show List.Perm (L.take h ++ L.getD i 0 :: ((L.drop h).take (i - h) ++ L.drop (i + 1))) L
  refine (List.Perm.append_left _ List.perm_middle.symm).trans ?_
  rw [← hL]

/-- **The step's result is sorted up to `i`**: `L[i]` not below `L[h - 1]` and below `L[h..i)`. -/
theorem holeAt_sorted {sizes : List Nat} (hh : h ≤ i) (hi : i < L.length)
    (hs : (L.take i).Pairwise (KeyLe sizes))
    (hlo : 0 < h → ¬KeyLt sizes (L.getD i 0) (L.getD (h - 1) 0))
    (hhi : ∀ r, h ≤ r → r < i → KeyLt sizes (L.getD i 0) (L.getD r 0)) :
    ((holeAt L h i (L.getD i 0)).take (i + 1)).Pairwise (KeyLe sizes) := by
  have hlen := holeAt_length (y := L.getD i 0) hh hi
  rw [List.pairwise_iff_getElem] at hs ⊢
  intro a b ha hb hab
  simp only [List.length_take] at ha hb hs
  rw [List.getElem_take, List.getElem_take]
  -- the words of the result, by position
  have hget : ∀ r (hr : r < (holeAt L h i (L.getD i 0)).length), r ≤ i →
      (holeAt L h i (L.getD i 0))[r] =
        if r < h then L.getD r 0 else if r = h then L.getD i 0 else L.getD (r - 1) 0 := by
    intro r hr hri
    rw [← getD_eq hr]
    unfold holeAt
    rw [List.getD_eq_getElem?_getD]
    by_cases h1 : r < h
    · simp only [h1, ↓reduceIte]
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt h1,
        ← List.getD_eq_getElem?_getD]
    · simp only [h1, ↓reduceIte]
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_take, show min h L.length = h by omega]
      by_cases h2 : r = h
      · subst h2; simp only [↓reduceIte, Nat.sub_self]; rfl
      · simp only [h2, ↓reduceIte]
        rw [show r - h = (r - h - 1) + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt (by omega),
          List.getElem?_drop, ← List.getD_eq_getElem?_getD]
        congr 1; omega
  have hL : ∀ r s, r < s → s < i → KeyLe sizes (L.getD r 0) (L.getD s 0) := fun r s hrs hs' => by
    have := hs r s (by omega) (by omega) hrs
    rw [List.getElem_take, List.getElem_take] at this
    rw [getD_eq (by omega : r < L.length), getD_eq (by omega : s < L.length)]
    exact this
  rw [hget a (by omega) (by omega), hget b (by omega) (by omega)]
  split_ifs with h1 h2 h3 h4 h5 h6 <;> try omega
  · exact hL a b hab (by omega)
  · -- before the hole, then `L[i]`
    rcases Nat.lt_or_eq_of_le (show a ≤ h - 1 by omega) with h' | h'
    · exact keyLe_trans sizes (hL a (h - 1) h' (by omega)) (keyLe_of_not_lt (hlo (by omega)))
    · rw [h']; exact keyLe_of_not_lt (hlo (by omega))
  · -- before the hole, then a shifted word
    exact hL a (b - 1) (by omega) (by omega)
  · -- `L[i]`, then a shifted word
    exact keyLe_of_lt (hhi (b - 1) (by omega) (by omega))
  · -- two shifted words
    exact hL (a - 1) (b - 1) (by omega) (by omega)

end ProverAsm.Bus.X64.LayoutOf.StackOffsets

end

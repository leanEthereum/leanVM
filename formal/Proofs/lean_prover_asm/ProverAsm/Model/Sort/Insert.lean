module

public import ProverAsm.Model.Sort.Order

/-!
# `insertion_sort_shift_left`'s step, on lists

Step `i` of the insertion sort takes `tmp = L[i]` out and shifts the elements before it that `tmp` is below one place
right, a hole moving left (`holeAt L h i y`: `L` with the hole at `h` holding `y`, the elements `L[h..i)` one place
right); it ends with `tmp` in the hole (`holeAt L q i L[i]`). The result is a permutation of `L` (`holeAt_perm`) whose
first `i + 1` elements are sorted by a transitive `R` when the first `i` of `L` were, `L[h - 1]` is `R`-below `tmp`
and `tmp` below `L[h..i)` (`holeAt_sorted`). Elements are read with `getD` and the type's `default`.
-/

@[expose] public section

namespace ProverAsm.Model.Sort

variable {α : Type}

/-- `L` with a hole at `h` holding `y`, and `L[h..i)` one place right, up to `i`. -/
def holeAt (L : List α) (h i : Nat) (y : α) : List α :=
  L.take h ++ y :: ((L.drop h).take (i - h) ++ L.drop (i + 1))

variable {L : List α} {h i : Nat} {y : α}

theorem getD_eq [Inhabited α] {L : List α} {r : Nat} (h : r < L.length) : L.getD r default = L[r] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- `L` itself: the hole at `i` holding `L[i]`. -/
theorem holeAt_self [Inhabited α] (hi : i < L.length) : holeAt L i i (L.getD i default) = L := by
  unfold holeAt
  rw [Nat.sub_self, List.take_zero, List.nil_append, getD_eq hi,
    ← List.drop_eq_getElem_cons hi, List.take_append_drop]

/-- The hole's length. -/
theorem holeAt_length (hh : h ≤ i) (hi : i < L.length) : (holeAt L h i y).length = L.length := by
  unfold holeAt
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]
  omega

/-- An element stored in the hole. -/
theorem holeAt_set (hh : h ≤ i) (hi : i < L.length) (y' : α) :
    (holeAt L h i y).set h y' = holeAt L h i y' := by
  unfold holeAt
  rw [List.set_append_right _ _ (by simp only [List.length_take]; omega)]
  simp only [List.length_take, show min h L.length = h by omega, Nat.sub_self, List.set_cons_zero]

/-- **The hole one place left**: `L[h - 1]` stored in it, the hole now at `h - 1`. -/
theorem holeAt_shift [Inhabited α] (hh0 : 0 < h) (hh : h ≤ i) (hi : i < L.length) :
    holeAt L h i (L.getD (h - 1) default) = holeAt L (h - 1) i (L.getD (h - 1) default) := by
  unfold holeAt
  obtain ⟨h, rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [getD_eq (by omega), List.take_succ_eq_append_getElem (by omega),
    List.append_assoc, List.singleton_append, show i - h = (i - (h + 1)) + 1 by omega,
    List.drop_eq_getElem_cons (by omega : h < L.length), List.take_succ_cons, List.cons_append]

/-- An element before the hole. -/
theorem holeAt_get_lt [Inhabited α] {r : Nat} (hr : r < h) (hh : h ≤ i) (hi : i < L.length) :
    (holeAt L h i y).getD r default = L.getD r default := by
  unfold holeAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega),
    List.getElem?_take_of_lt hr, ← List.getD_eq_getElem?_getD]

/-- An element after the step's range. -/
theorem holeAt_get_gt [Inhabited α] {r : Nat} (hr : i < r) (hh : h ≤ i) (hi : i < L.length) :
    (holeAt L h i y).getD r default = L.getD r default := by
  unfold holeAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_take, show min h L.length = h by omega]
  rw [show r - h = (r - h - 1) + 1 by omega, List.getElem?_cons_succ,
    List.getElem?_append_right (by simp; omega)]
  simp only [List.length_take, List.length_drop, show min (i - h) (L.length - h) = i - h by omega,
    List.getElem?_drop, ← List.getD_eq_getElem?_getD]
  congr 1
  omega

/-- The step's elements by position, up to `i`: before the hole `L`'s, the hole `y`, after it the shifted ones. -/
theorem holeAt_get_le [Inhabited α] {r : Nat} (hr : r ≤ i) (hh : h ≤ i) (hi : i < L.length) :
    (holeAt L h i y).getD r default =
      if r < h then L.getD r default else if r = h then y else L.getD (r - 1) default := by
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

/-- **The step's result is a permutation.** -/
theorem holeAt_perm [Inhabited α] (hh : h ≤ i) (hi : i < L.length) : (holeAt L h i (L.getD i default)).Perm L := by
  have hd : (L.drop h).drop (i - h) = L.getD i default :: L.drop (i + 1) := by
    rw [List.drop_drop, show h + (i - h) = i by omega, getD_eq hi, List.drop_eq_getElem_cons hi]
  have hL : L = L.take h ++ ((L.drop h).take (i - h) ++ L.getD i default :: L.drop (i + 1)) :=
    (List.take_append_drop h L).symm.trans
      (congrArg (L.take h ++ ·) ((List.take_append_drop (i - h) (L.drop h)).symm.trans (by rw [hd])))
  show List.Perm (L.take h ++ L.getD i default :: ((L.drop h).take (i - h) ++ L.drop (i + 1))) L
  refine (List.Perm.append_left _ List.perm_middle.symm).trans ?_
  rw [← hL]

/-- **The step's result is sorted up to `i`**: `L[h - 1]` `R`-below `L[i]`, `L[i]` below `L[h..i)`. -/
theorem holeAt_sorted [Inhabited α] {R : α → α → Prop} (htrans : ∀ {a b c}, R a b → R b c → R a c) (hh : h ≤ i)
    (hi : i < L.length) (hs : (L.take i).Pairwise R)
    (hlo : 0 < h → R (L.getD (h - 1) default) (L.getD i default))
    (hhi : ∀ r, h ≤ r → r < i → R (L.getD i default) (L.getD r default)) :
    ((holeAt L h i (L.getD i default)).take (i + 1)).Pairwise R := by
  have hlen := holeAt_length (y := L.getD i default) hh hi
  rw [List.pairwise_iff_getElem] at hs ⊢
  intro a b ha hb hab
  simp only [List.length_take] at ha hb hs
  rw [List.getElem_take, List.getElem_take, ← getD_eq (by omega), ← getD_eq (by omega),
    holeAt_get_le (by omega) hh hi, holeAt_get_le (by omega) hh hi]
  have hL : ∀ r s, r < s → s < i → R (L.getD r default) (L.getD s default) := fun r s hrs hs' => by
    have := hs r s (by omega) (by omega) hrs
    rw [List.getElem_take, List.getElem_take] at this
    rw [getD_eq (by omega : r < L.length), getD_eq (by omega : s < L.length)]
    exact this
  by_cases hb1 : b < h
  · rw [ite_eq_left (by omega : a < h), ite_eq_left hb1]; exact hL a b hab (by omega)
  by_cases hb2 : b = h
  · -- before the hole, then `L[i]`
    rw [ite_eq_left (by omega : a < h), ite_eq_right hb1, ite_eq_left hb2]
    rcases Nat.lt_or_eq_of_le (show a ≤ h - 1 by omega) with h' | h'
    · exact htrans (hL a (h - 1) h' (by omega)) (hlo (by omega))
    · rw [h']; exact hlo (by omega)
  rw [ite_eq_right hb1, ite_eq_right hb2]
  by_cases ha1 : a < h
  · -- before the hole, then a shifted element
    rw [ite_eq_left ha1]; exact hL a (b - 1) (by omega) (by omega)
  by_cases ha2 : a = h
  · -- `L[i]`, then a shifted element
    rw [ite_eq_right ha1, ite_eq_left ha2]; exact hhi (b - 1) (by omega) (by omega)
  · -- two shifted elements
    rw [ite_eq_right ha1, ite_eq_right ha2]; exact hL (a - 1) (b - 1) (by omega) (by omega)

/-! ## A stable insertion sort's step

The input `ps` sorted by a strict order `T` (a stable sort's elements in their positions' order); after step `i` the
first `i` elements are a permutation of `ps`' first `i`, sorted by `KeyTie key T` (`Order`), and the rest are `ps`'.
The step moves `L[i]` (`ps[i]`) before the elements whose key is above its and after those whose key is not. -/

theorem keyTie_trans {key : α → Nat} {T : α → α → Prop} (hT : ∀ {a b c}, T a b → T b c → T a c) {a b c : α}
    (h1 : KeyTie key T a b) (h2 : KeyTie key T b c) : KeyTie key T a c := by
  unfold KeyTie at *
  rcases h1 with h1 | ⟨h1, t1⟩ <;> rcases h2 with h2 | ⟨h2, t2⟩
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr ⟨by omega, hT t1 t2⟩

/-- The step's first `i + 1` elements and the rest. -/
theorem holeAt_take_drop [Inhabited α] (hh : h ≤ i) (hi : i < L.length) :
    (holeAt L h i y).take (i + 1) = L.take h ++ y :: (L.drop h).take (i - h) ∧
      (holeAt L h i y).drop (i + 1) = L.drop (i + 1) := by
  have hl : (L.take h ++ y :: (L.drop h).take (i - h)).length = i + 1 := by
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop]; omega
  unfold holeAt
  rw [← List.cons_append, ← List.append_assoc]
  exact ⟨List.take_left' hl, List.drop_left' hl⟩

/-- `L[i]` is `ps[i]` when `L`'s elements from `i` are `ps`'. -/
theorem getD_of_drop [Inhabited α] {ps L : List α} (hi : i < L.length) (hpi : i < ps.length)
    (hdrop : L.drop i = ps.drop i) : L.getD i default = ps[i] := by
  have h1 : (L.drop i)[0]? = (ps.drop i)[0]? := by rw [hdrop]
  rw [List.getElem?_drop, List.getElem?_drop, Nat.add_zero, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hpi, Option.some.injEq] at h1
  rw [getD_eq hi, h1]

/-- **An insertion step**: `tmp` in the hole, the first `i + 1` elements a permutation of `ps`' first `i + 1` and the
rest `ps`', when the first `i` were a permutation of `ps`' and the rest `ps`'. -/
theorem holeAt_next [Inhabited α] {ps L : List α} (hlen : L.length = ps.length) (hi : i < L.length)
    (hdrop : L.drop i = ps.drop i) (hperm : (L.take i).Perm (ps.take i)) (hh : h ≤ i) :
    (holeAt L h i (L.getD i default)).drop (i + 1) = ps.drop (i + 1) ∧
      ((holeAt L h i (L.getD i default)).take (i + 1)).Perm (ps.take (i + 1)) ∧
      (holeAt L h i (L.getD i default)).length = ps.length := by
  obtain ⟨htk, hdr⟩ := holeAt_take_drop (y := L.getD i default) hh hi
  have hpi : i < ps.length := by omega
  have hLi := getD_of_drop hi hpi hdrop
  have hPs : ps.take (i + 1) = ps.take i ++ [ps[i]] := List.take_succ_eq_append_getElem hpi
  refine ⟨by rw [hdr, ← List.drop_drop, hdrop, List.drop_drop], ?_, by rw [holeAt_length hh hi, hlen]⟩
  rw [htk, hPs, ← hLi]
  have hL : L.take i = L.take h ++ (L.drop h).take (i - h) := by
    rw [← List.take_add, Nat.add_sub_cancel' hh]
  refine List.perm_middle.trans ?_
  rw [← hL]
  exact ((List.perm_cons _).2 hperm).trans (List.perm_append_singleton _ _).symm

/-- **A stable insertion step**: the step's result is as before, one element further. -/
theorem holeAt_stable [Inhabited α] {key : α → Nat} {T : α → α → Prop} (hT : ∀ {a b c}, T a b → T b c → T a c)
    {ps L : List α} (hps : ps.Pairwise T) (hlen : L.length = ps.length) (hi : i < L.length)
    (hdrop : L.drop i = ps.drop i) (hperm : (L.take i).Perm (ps.take i)) (hs : (L.take i).Pairwise (KeyTie key T))
    (hh : h ≤ i) (hlo : 0 < h → key (L.getD (h - 1) default) ≤ key (L.getD i default))
    (hhi : ∀ r, h ≤ r → r < i → key (L.getD i default) < key (L.getD r default)) :
    (holeAt L h i (L.getD i default)).drop (i + 1) = ps.drop (i + 1) ∧
      ((holeAt L h i (L.getD i default)).take (i + 1)).Perm (ps.take (i + 1)) ∧
      ((holeAt L h i (L.getD i default)).take (i + 1)).Pairwise (KeyTie key T) ∧
      (holeAt L h i (L.getD i default)).length = ps.length := by
  obtain ⟨hd, hp, hl⟩ := holeAt_next hlen hi hdrop hperm hh
  have hpi : i < ps.length := by omega
  -- `L[i]` is `ps[i]`, after every element of `L`'s first `i`
  have hLi := getD_of_drop hi hpi hdrop
  have hPs : ps.take (i + 1) = ps.take i ++ [ps[i]] := List.take_succ_eq_append_getElem hpi
  have hbelow : ∀ x ∈ L.take i, T x (L.getD i default) := by
    intro x hx
    rw [hLi]
    have h1 : (ps.take i ++ [ps[i]]).Pairwise T := hPs ▸ hps.sublist (List.take_sublist _ _)
    exact (List.pairwise_append.1 h1).2.2 x (hperm.subset hx) _ (List.mem_singleton_self _)
  refine ⟨hd, hp, holeAt_sorted (fun h1 h2 ↦ @keyTie_trans _ key T @hT _ _ _ h1 h2) hh hi hs (fun hh0 ↦ ?_)
    (fun r hr1 hr2 ↦ .inl (hhi r hr1 hr2)), hl⟩
  rcases Nat.lt_or_eq_of_le (hlo hh0) with hlt | heq
  · exact .inl hlt
  · refine .inr ⟨heq, hbelow _ ?_⟩
    rw [getD_eq (by omega)]
    exact List.mem_iff_getElem.2 ⟨h - 1, by simp; omega, by simp⟩

/-- The first element alone is sorted. -/
theorem pairwise_take_one {R : α → α → Prop} (l : List α) : (l.take 1).Pairwise R := by
  cases l with
  | nil => exact .nil
  | cons a l => simp

end ProverAsm.Model.Sort

end

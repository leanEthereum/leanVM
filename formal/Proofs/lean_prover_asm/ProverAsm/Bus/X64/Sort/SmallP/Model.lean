module

public import ProverAsm.Model.Sort.Merge
public import ProverAsm.Model.Sort.Insert
public import ProverAsm.Bus.X64.Sort.Sort8K.Model

/-!
# `small_sort_general`, on lists

`small_sort_general(v)` of `n ≤ 32` elements ordered by a key (`key`), `h = n / 2`: the scratch's halves `[0, h)` and
`[h, n)` presorted (`sort4_stable` of `v`'s first four of each half from `8` elements, `sort4M`; else their first
element copied), each extended by `insert_tail` (`Model.Sort.holeAt`), then `bidirectional_merge` of the halves into
`v`. Every monomorph whose `is_less` compares keys is an instance.

The merge over tags: the scratch `L`'s left half the tags below `h` (`lT`), the right half from `h` (`rT`); the stable
merge `mT key L h` of them by the elements' order (`tle`), the output `out key L h` their elements. On sorted halves
it is a sorted permutation of `L` (`out_perm`, `out_sorted`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.Sort.SmallP

open ProverAsm.Model.Sort

variable {α : Type} [Inhabited α] (key : α → Nat)

/-- The order, decided. -/
def leB (x y : α) : Bool := decide (key x ≤ key y)

/-- `is_less`: by the key. -/
def ltB (x y : α) : Bool := decide (key x < key y)

omit [Inhabited α] in
theorem ltOf : Sort8K.LtOf (ltB key) (fun x y => key x ≤ key y) where
  lt_iff x y := by unfold ltB; simp only [decide_eq_true_eq]; omega
  total x y := Nat.le_total _ _
  trans h1 h2 := Nat.le_trans h1 h2

omit [Inhabited α] in
theorem ltB_eq (x y : α) : ltB key y x = !leB key x y := by
  unfold ltB leB
  by_cases h : key x ≤ key y
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

/-! ## The merge over tags -/

/-- The left half's tags. -/
def lT (h : Nat) : List Nat := List.range h

/-- The right half's tags. -/
def rT (h n : Nat) : List Nat := List.range' h (n - h)

/-- Two tags' order: their elements'. -/
def tle (L : List α) (i j : Nat) : Bool := leB key (L.getD i default) (L.getD j default)

/-- The merge's tags. -/
def mT (L : List α) (h : Nat) : List Nat := (lT h).merge (rT h L.length) (tle key L)

/-- The merge's output. -/
def out (L : List α) (h : Nat) : List α := (mT key L h).map (L.getD · default)

theorem tle_trans (L : List α) (i j k : Nat) (h1 : tle key L i j) (h2 : tle key L j k) : tle key L i k := by
  unfold tle leB at *; simp only [decide_eq_true_eq] at *; omega

theorem tle_total (L : List α) (i j : Nat) : tle key L i j || tle key L j i := by
  unfold tle leB; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega

theorem lT_lt {h x : Nat} (hx : x ∈ lT h) : x < h := List.mem_range.mp hx

theorem rT_ge {h n x : Nat} (hx : x ∈ rT h n) : h ≤ x := (List.mem_range'_1.mp hx).1

theorem lT_get {h a : Nat} (ha : a < (lT h).length) : (lT h)[a] = a := List.getElem_range _

theorem rT_get {h n b : Nat} (hb : b < (rT h n).length) : (rT h n)[b] = h + b := by
  simp [rT]

theorem lT_length (h : Nat) : (lT h).length = h := List.length_range

theorem rT_length (h n : Nat) : (rT h n).length = n - h := List.length_range'

theorem map_getD_range (L : List α) : (List.range L.length).map (L.getD · default) = L := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range]
  exact getD_eq h2

/-- **The output is a permutation of the scratch.** -/
theorem out_perm {L : List α} {h : Nat} (hh : h ≤ L.length) : (out key L h).Perm L := by
  have hp : (mT key L h).Perm (List.range L.length) := by
    refine (List.merge_perm_append _).trans ?_
    have := List.range'_append_1 (s := 0) (m := h) (n := L.length - h)
    rw [Nat.zero_add, Nat.add_sub_cancel' hh] at this
    rw [lT, rT, List.range_eq_range', List.range_eq_range', this]
  have := hp.map (L.getD · default)
  rwa [map_getD_range] at this

/-- **The output is sorted** when the halves are. -/
theorem out_sorted {L : List α} {h : Nat} (hh : h ≤ L.length) (hl : (L.take h).Pairwise fun x y => key x ≤ key y)
    (hr : (L.drop h).Pairwise fun x y => key x ≤ key y) :
    (out key L h).Pairwise fun x y => key x ≤ key y := by
  have hl' : (lT h).Pairwise (tle key L · ·) := by
    rw [List.pairwise_iff_getElem] at hl ⊢
    intro i j hi hj hij
    rw [lT_get, lT_get]
    rw [lT_length] at hi hj
    have := hl i j (by simp; omega) (by simp; omega) hij
    simp only [List.getElem_take] at this
    unfold tle leB
    rw [getD_eq (by omega), getD_eq (by omega)]
    exact decide_eq_true this
  have hr' : (rT h L.length).Pairwise (tle key L · ·) := by
    rw [List.pairwise_iff_getElem] at hr ⊢
    intro i j hi hj hij
    rw [rT_get, rT_get]
    rw [rT_length] at hi hj
    have := hr i j (by simp; omega) (by simp; omega) hij
    simp only [List.getElem_drop] at this
    unfold tle leB
    rw [getD_eq (by omega), getD_eq (by omega)]
    exact decide_eq_true this
  have hm := List.pairwise_merge (tle_trans key L) (tle_total key L) _ _ hl' hr'
  refine List.pairwise_map.mpr (hm.imp fun {i j} e => ?_)
  unfold tle leB at e
  exact of_decide_eq_true e

/-- The left half's count in a merge of parts of the halves. -/
theorem count_parts (L : List α) {h n : Nat} (l r : List Nat) (hl : l.Sublist (lT h)) (hr : r.Sublist (rT h n)) :
    (l.merge r (tle key L)).countP (fun x => decide (x < h)) = l.length :=
  count_merge (fun _ hx => lT_lt (hl.subset hx)) fun _ hx => rT_ge (hr.subset hx)

/-- The left half's count in the merge: `h`. -/
theorem count_mT (L : List α) (h : Nat) : (mT key L h).countP (fun x => decide (x < h)) = h := by
  rw [mT, count_parts key L _ _ (List.Sublist.refl _) (List.Sublist.refl _), lT_length]

/-- **Where the ends are**: the front at `M.drop i` with `a` of the left half taken, the back at `M.take j` with `p`
of it left, `i ≤ j`: `p` is `a` plus the left half's count in `M[i..j)`. -/
theorem count_between {L : List α} {h i j a b p q : Nat} (hij : i ≤ j)
    (hD : (mT key L h).drop i = ((lT h).drop a).merge ((rT h L.length).drop b) (tle key L))
    (hT : (mT key L h).take j = ((lT h).take p).merge ((rT h L.length).take q) (tle key L)) (ha : a ≤ h) (hp : p ≤ h) :
    p = a + (((mT key L h).drop i).take (j - i)).countP (fun x => decide (x < h)) := by
  have hall := count_mT key L h
  have hd : ((mT key L h).drop i).countP (fun x => decide (x < h)) = h - a := by
    rw [hD, count_parts key L _ _ (List.drop_sublist _ _) (List.drop_sublist _ _), List.length_drop, lT_length]
  have ht : ((mT key L h).take j).countP (fun x => decide (x < h)) = p := by
    rw [hT, count_parts key L _ _ (List.take_sublist _ _) (List.take_sublist _ _), List.length_take, lT_length]
    omega
  have e1 := congrArg (List.countP (fun x => decide (x < h))) (List.take_append_drop i (mT key L h))
  have e2 := congrArg (List.countP (fun x => decide (x < h))) (List.take_add (l := mT key L h) (i := i) (j := j - i))
  rw [Nat.add_sub_cancel' hij] at e2
  rw [List.countP_append] at e1 e2
  omega

/-- **The ends meet**: where the front and the back stand at one place, their counts agree. -/
theorem meet {L : List α} {h i a b p q : Nat}
    (hD : (mT key L h).drop i = ((lT h).drop a).merge ((rT h L.length).drop b) (tle key L))
    (hT : (mT key L h).take i = ((lT h).take p).merge ((rT h L.length).take q) (tle key L)) (ha : a ≤ h) (hp : p ≤ h) :
    p = a := by
  have := count_between key (Nat.le_refl i) hD hT ha hp
  rw [Nat.sub_self, List.take_zero, List.countP_nil, Nat.add_zero] at this
  exact this

/-- **The last element, for an odd length**: the front's next is the left half's when its count is below the back's,
else the right half's. -/
theorem odd_next {L : List α} {h i a b p q : Nat}
    (hD : (mT key L h).drop i = ((lT h).drop a).merge ((rT h L.length).drop b) (tle key L))
    (hT : (mT key L h).take (i + 1) = ((lT h).take p).merge ((rT h L.length).take q) (tle key L)) (ha : a ≤ h)
    (hp : p ≤ h) (hi : i < (mT key L h).length) :
    (a < p → a < h ∧ (mT key L h)[i] = a ∧ (mT key L h).drop (i + 1) =
      ((lT h).drop (a + 1)).merge ((rT h L.length).drop b) (tle key L)) ∧
    (¬a < p → b < L.length - h ∧ (mT key L h)[i] = h + b ∧ (mT key L h).drop (i + 1) =
      ((lT h).drop a).merge ((rT h L.length).drop (b + 1)) (tle key L)) := by
  have hc := count_between key (Nat.le_succ i) hD hT ha hp
  rw [show i.succ - i = 1 by omega, List.drop_eq_getElem_cons hi, List.take_succ_cons, List.take_zero,
    List.countP_singleton] at hc
  rcases Nat.lt_or_ge a (lT h).length with ha' | ha'
  · rcases Nat.lt_or_ge b (rT h L.length).length with hb' | hb'
    · obtain ⟨_, h1, h2⟩ := merge_front hD ha' hb'
      cases hc' : tle key L (lT h)[a] (rT h L.length)[b]
      · rw [hc'] at h1 h2
        simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
        rw [rT_get] at h1
        rw [h1] at hc
        rw [rT_length] at hb'
        simp only [show ¬h + b < h by omega, decide_false, Bool.false_eq_true, ↓reduceIte] at hc
        exact ⟨fun h' => absurd h' (by omega), fun _ => ⟨hb', h1, h2⟩⟩
      · rw [hc'] at h1 h2
        simp only [↓reduceIte] at h1 h2
        rw [lT_get] at h1
        rw [h1] at hc
        rw [lT_length] at ha'
        simp only [ha', decide_true, ↓reduceIte] at hc
        exact ⟨fun _ => ⟨ha', h1, h2⟩, fun h' => absurd (by omega) h'⟩
    · obtain ⟨_, h1, h2⟩ := merge_front_left hD ha' hb'
      rw [lT_get] at h1
      rw [h1] at hc
      rw [lT_length] at ha'
      simp only [ha', decide_true, ↓reduceIte] at hc
      exact ⟨fun _ => ⟨ha', h1, h2⟩, fun h' => absurd (by omega) h'⟩
  · rcases Nat.lt_or_ge b (rT h L.length).length with hb' | hb'
    · obtain ⟨_, h1, h2⟩ := merge_front_right hD ha' hb'
      rw [rT_get] at h1
      rw [h1] at hc
      rw [rT_length] at hb'
      simp only [show ¬h + b < h by omega, decide_false, Bool.false_eq_true, ↓reduceIte] at hc
      exact ⟨fun h' => absurd h' (by omega), fun _ => ⟨hb', h1, h2⟩⟩
    · rw [List.drop_eq_nil_of_le ha', List.drop_eq_nil_of_le hb', List.nil_merge] at hD
      have := congrArg List.length hD
      simp only [List.length_drop, List.length_nil] at this
      omega

end ProverAsm.Bus.X64.Sort.SmallP

end

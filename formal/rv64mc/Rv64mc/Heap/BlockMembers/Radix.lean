/-
  Rv64mc.Heap.BlockMembers.Radix

  `group_by_word`'s eight `counting_sort` passes sort the pairs by word (a least-significant-byte radix sort), so its
  groups are exactly the block's distinct nonzero words. On the Model's mirrors (`Model.countingSortRust`,
  `Model.groupByWordRust`).

  The placement lemmas (`cntK` to `place_spec`) are `Model/Bytecode.lean`'s, which are private there, restated here:
  this is their one copy outside the Model (the Model, which phase P does not edit, keeps its private originals).

  ## Main results

  * `countingSort_sorted`: a counting sort by `key` of a list sorted by `g < M` is sorted by `key * M + g`
  * `sortPasses_sorted`, `sortPasses_sorted_word`: after the eight passes the pairs are sorted by word (which
    `Heap/Classes.lean`'s `groupByWord_length` uses)
-/

import Rv64mc.Model.Bytecode

namespace Rv64mc.Heap.Radix

open Rv64mc.Model

section CountingSort

variable {α : Type} (key : α → ℕ)

def cntK (l : List α) (k : ℕ) : ℕ := l.countP fun x ↦ key x = k

def belowK (l : List α) (k : ℕ) : ℕ := l.countP fun x ↦ key x < k

theorem belowK_succ (l : List α) (k : ℕ) :
    belowK key l (k + 1) = belowK key l k + cntK key l k := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [belowK, cntK, List.countP_cons] at ih ⊢
    rw [ih]
    by_cases h1 : key x < k
    · simp [h1, show key x < k + 1 by omega, show key x ≠ k by omega]; omega
    · by_cases h2 : key x = k
      · simp [h2]; omega
      · simp [h1, h2, show ¬ key x < k + 1 by omega]

theorem belowK_mono (l : List α) {k k' : ℕ} (h : k ≤ k') :
    belowK key l k ≤ belowK key l k' :=
  List.countP_mono_left fun x _ hx ↦ by simp only [decide_eq_true_eq] at hx ⊢; omega

theorem belowK_all (l : List α) (keys : ℕ) (h : ∀ x ∈ l, key x < keys) :
    belowK key l keys = l.length := by
  rw [belowK, List.countP_eq_length]
  intro x hx
  simpa using h x hx

theorem counts_spec (keys : ℕ) : ∀ (P : List α) (init : List ℕ),
    (∀ x ∈ P, key x < keys) → init.length = keys + 1 →
    (P.foldl (fun st item ↦ st.set (key item + 1) (st.getD (key item + 1) 0 + 1)) init).length =
        keys + 1 ∧
      ∀ k, (P.foldl (fun st item ↦ st.set (key item + 1) (st.getD (key item + 1) 0 + 1))
        init).getD k 0 = init.getD k 0 + if k = 0 then 0 else cntK key P (k - 1)
  | [], init, _, hl => ⟨hl, fun k ↦ by split <;> simp [cntK]⟩
  | x :: P, init, hP, hl => by
    have hx := hP x (by simp)
    obtain ⟨h1, h2⟩ := counts_spec keys P (init.set (key x + 1) (init.getD (key x + 1) 0 + 1))
      (fun y hy ↦ hP y (by simp [hy])) (by rw [List.length_set, hl])
    refine ⟨h1, fun k ↦ ?_⟩
    rw [List.foldl_cons, h2, getD_set]
    simp only [cntK, List.countP_cons]
    by_cases hk : key x + 1 = k
    · subst hk
      simp [hl, hx]
      omega
    · simp only [hk, false_and, ↓reduceIte]
      split
      · rfl
      · simp only [decide_eq_true_eq, show ¬ key x = k - 1 by omega, ↓reduceIte, add_zero]

theorem starts_spec (items : List α) (keys : ℕ) (counts : List ℕ)
    (hc : counts.length = keys + 1) (h0 : counts.getD 0 0 = 0)
    (hk : ∀ k, 1 ≤ k → counts.getD k 0 = cntK key items (k - 1)) :
    ∀ m ≤ keys, ((List.range' 1 m).foldl (fun st k ↦
        st.set k (st.getD k 0 + st.getD (k - 1) 0)) counts).length = keys + 1 ∧
      (∀ k ≤ m, ((List.range' 1 m).foldl (fun st k ↦
        st.set k (st.getD k 0 + st.getD (k - 1) 0)) counts).getD k 0 = belowK key items k) ∧
      ∀ k, m < k → ((List.range' 1 m).foldl (fun st k ↦
        st.set k (st.getD k 0 + st.getD (k - 1) 0)) counts).getD k 0 = counts.getD k 0
  | 0, _ => ⟨hc, fun k hk0 ↦ by
      rw [show k = 0 by omega, show (List.range' 1 0) = [] from rfl, List.foldl_nil, h0]
      simp [belowK],
    fun k _ ↦ rfl⟩
  | m + 1, hm => by
    obtain ⟨h1, h2, h3⟩ := starts_spec items keys counts hc h0 hk m (by omega)
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.one_mul]
    refine ⟨by rw [List.length_set, h1], fun k hk' ↦ ?_, fun k hk' ↦ ?_⟩
    · rw [getD_set, h1]
      by_cases hk2 : 1 + m = k
      · subst hk2
        rw [ite_eq_left ⟨rfl, by omega⟩, h3 _ (by omega), hk _ (by omega),
          show 1 + m - 1 = m by omega, h2 m le_rfl, show 1 + m = m + 1 by omega, belowK_succ]
        omega
      · rw [ite_eq_right (by omega), h2 k (by omega)]
    · rw [getD_set, ite_eq_right (by omega), h3 k (by omega)]

theorem cntK_take_le (items : List α) {i j : ℕ} (h : i ≤ j) (k : ℕ) :
    cntK key (items.take i) k ≤ cntK key (items.take j) k :=
  (List.take_sublist_take_left h).countP_le

theorem cntK_take_le_all (items : List α) (i k : ℕ) :
    cntK key (items.take i) k ≤ cntK key items k :=
  (List.take_sublist i items).countP_le

variable [Inhabited α]

/-- Where the counting sort puts item `i`: past every item of a smaller key and every earlier one
of its key. -/
def posK (items : List α) (i : ℕ) : ℕ :=
  belowK key items (key (items.getD i default)) +
    cntK key (items.take i) (key (items.getD i default))

theorem cntK_take_succ (items : List α) {i : ℕ} (hi : i < items.length) (k : ℕ) :
    cntK key (items.take (i + 1)) k =
      cntK key (items.take i) k + if key (items.getD i default) = k then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, cntK, List.countP_append,
    List.countP_singleton, ← cntK, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
    Option.getD_some]
  simp

theorem posK_lt (items : List α) (keys : ℕ) (h : ∀ x ∈ items, key x < keys) {i : ℕ}
    (hi : i < items.length) : posK key items i < items.length := by
  have hx : key (items.getD i default) < keys := h _ (by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.getElem_mem hi)
  have h1 := cntK_take_succ key items hi (key (items.getD i default))
  have h2 := cntK_take_le_all key items (i + 1) (key (items.getD i default))
  have h3 := belowK_succ key items (key (items.getD i default))
  have h4 := belowK_mono key items (show key (items.getD i default) + 1 ≤ keys by omega)
  rw [belowK_all key items keys h] at h4
  simp only [↓reduceIte] at h1
  unfold posK
  omega

theorem posK_le_of_lt (items : List α) {i i' : ℕ} (hi : i < items.length)
    (hk : key (items.getD i default) < key (items.getD i' default)) :
    posK key items i < posK key items i' := by
  have h1 := cntK_take_succ key items hi (key (items.getD i default))
  have h2 := cntK_take_le_all key items (i + 1) (key (items.getD i default))
  have h3 := belowK_succ key items (key (items.getD i default))
  have h4 := belowK_mono key items (show key (items.getD i default) + 1 ≤
    key (items.getD i' default) by omega)
  simp only [↓reduceIte] at h1
  unfold posK
  omega

theorem posK_injective (items : List α) {i i' : ℕ} (hi : i < items.length)
    (hi' : i' < items.length) (h : posK key items i = posK key items i') : i = i' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · by_cases hk : key (items.getD i default) = key (items.getD i' default)
    · have h1 := cntK_take_succ key items hi (key (items.getD i default))
      have h2 := cntK_take_le key items (show i + 1 ≤ i' by omega) (key (items.getD i default))
      simp only [↓reduceIte] at h1
      unfold posK at h
      rw [← hk] at h
      omega
    · rcases Nat.lt_or_gt_of_ne hk with hk | hk
      · exact absurd h (posK_le_of_lt key items hi hk).ne
      · exact absurd h (posK_le_of_lt key items hi' hk).ne'
  · by_cases hk : key (items.getD i default) = key (items.getD i' default)
    · have h1 := cntK_take_succ key items hi' (key (items.getD i' default))
      have h2 := cntK_take_le key items (show i' + 1 ≤ i by omega) (key (items.getD i' default))
      simp only [↓reduceIte] at h1
      unfold posK at h
      rw [hk] at h
      omega
    · rcases Nat.lt_or_gt_of_ne hk with hk | hk
      · exact absurd h (posK_le_of_lt key items hi hk).ne
      · exact absurd h (posK_le_of_lt key items hi' hk).ne'

theorem place_spec (items : List α) (keys : ℕ) (h : ∀ x ∈ items, key x < keys)
    (starts : List ℕ) (hs : starts.length = keys + 1)
    (hst : ∀ k ≤ keys, starts.getD k 0 = belowK key items k) :
    ∀ j ≤ items.length,
      let R := (items.take j).foldl (fun (acc : List α × List ℕ) item ↦
        (acc.1.set (acc.2.getD (key item) 0) item,
          acc.2.set (key item) (acc.2.getD (key item) 0 + 1))) (items, starts)
      R.1.length = items.length ∧ R.2.length = keys + 1 ∧
        (∀ k < keys + 1, R.2.getD k 0 = belowK key items k + cntK key (items.take j) k) ∧
        (∀ i < j, R.1.getD (posK key items i) default = items.getD i default)
  | 0, _ => ⟨rfl, hs, fun k hk ↦ by
      rw [List.take_zero, List.foldl_nil]
      show starts.getD k 0 = _
      rw [hst k (by omega)]
      simp [cntK], fun i hi ↦ by omega⟩
  | j + 1, hj => by
    obtain ⟨h1, h2, h3, h4⟩ := place_spec items keys h starts hs hst j (by omega)
    have hjl : j < items.length := by omega
    have hx : items.getD j default ∈ items := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
      exact List.getElem_mem hjl
    have hkx := h _ hx
    rw [List.take_add_one, List.getElem?_eq_getElem hjl, Option.toList_some, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    have hgx : items[j] = items.getD j default := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjl, Option.getD_some]
    rw [hgx]
    generalize hR : (items.take j).foldl (fun (acc : List α × List ℕ) item ↦
        (acc.1.set (acc.2.getD (key item) 0) item,
          acc.2.set (key item) (acc.2.getD (key item) 0 + 1))) (items, starts) = R at h1 h2 h3 h4
    have hpos : R.2.getD (key (items.getD j default)) 0 = posK key items j := by
      rw [h3 _ (by omega)]
      rfl
    refine ⟨by rw [List.length_set, h1], by rw [List.length_set, h2], fun k hk ↦ ?_,
      fun i hi ↦ ?_⟩
    · have hc : cntK key (items.take j ++ [items.getD j default]) k =
          cntK key (items.take j) k + if key (items.getD j default) = k then 1 else 0 := by
        simp [cntK, List.countP_append]
      rw [getD_set, h2, hc]
      by_cases hkk : key (items.getD j default) = k
      · subst hkk
        rw [ite_eq_left ⟨rfl, by omega⟩, h3 _ hk, ite_eq_left rfl]
        omega
      · rw [ite_eq_right (fun e ↦ hkk e.1), h3 k hk, ite_eq_right hkk, add_zero]
    · rw [getD_set, hpos, h1]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left ⟨rfl, posK_lt key items keys h hjl⟩]
      · rw [ite_eq_right (fun e ↦ hij (posK_injective key items hjl (by omega) e.1).symm),
          h4 i (by omega)]

end CountingSort

/-! ## A counting sort is a stable sort -/

section Sorted

variable {α : Type} [Inhabited α] (key : α → ℕ)

/-- The counting sort puts item `i` at `posK i`. -/
theorem countingSort_place (items : List α) (keys : ℕ) (h : ∀ x ∈ items, key x < keys) :
    (countingSortRust items keys key).length = items.length ∧
      ∀ i < items.length, (countingSortRust items keys key).getD (posK key items i) default =
        items.getD i default := by
  obtain ⟨hc1, hc2⟩ := counts_spec key keys items (List.replicate (keys + 1) 0) h (by simp)
  obtain ⟨hs1, hs2, -⟩ := starts_spec key items keys _ hc1
    (by rw [hc2]; simp) (fun k hk ↦ by
      rw [hc2, ite_eq_right (show k ≠ 0 by omega), List.getD_eq_getElem?_getD,
        List.getElem?_replicate]
      split <;> simp)
    keys le_rfl
  unfold countingSortRust
  dsimp only
  generalize (List.range' 1 keys).foldl (fun st k ↦ st.set k (st.getD k 0 + st.getD (k - 1) 0))
    (items.foldl (fun starts item ↦ starts.set (key item + 1) (starts.getD (key item + 1) 0 + 1))
      (List.replicate (keys + 1) 0)) = starts at hs1 hs2 ⊢
  obtain ⟨h1, -, -, h4⟩ := place_spec key items keys h starts hs1 hs2 items.length le_rfl
  rw [List.take_length] at h1 h4
  exact ⟨h1, h4⟩

/-- Of two items of one key, the earlier goes first. -/
theorem posK_lt_same (items : List α) {i i' : ℕ} (hi' : i' < items.length) (hlt : i < i')
    (hk : key (items.getD i default) = key (items.getD i' default)) : posK key items i < posK key items i' := by
  have h1 := cntK_take_succ key items (show i < items.length by omega) (key (items.getD i default))
  have h2 := cntK_take_le key items (show i + 1 ≤ i' by omega) (key (items.getD i default))
  simp only [↓reduceIte] at h1
  unfold posK
  rw [← hk]
  omega

theorem posK_surj (items : List α) (keys : ℕ) (h : ∀ x ∈ items, key x < keys) {p : ℕ}
    (hp : p < items.length) : ∃ i < items.length, posK key items i = p := by
  let f : Fin items.length → Fin items.length :=
    fun i ↦ ⟨posK key items i, posK_lt key items keys h i.isLt⟩
  have hf : Function.Injective f := fun a b hab ↦
    Fin.ext (posK_injective key items a.isLt b.isLt (congrArg Fin.val hab))
  obtain ⟨i, hi⟩ := (Finite.injective_iff_surjective.mp hf) ⟨p, hp⟩
  exact ⟨i, i.isLt, congrArg Fin.val hi⟩

/-- **A counting sort is stable**: a list sorted by `g < M`, counting-sorted by `key`, is sorted by
`key * M + g`. -/
theorem countingSort_sorted (items : List α) (keys M : ℕ) (g : α → ℕ) (h : ∀ x ∈ items, key x < keys)
    (hg : ∀ x, g x < M) (hs : items.Pairwise fun a b => g a ≤ g b) :
    (countingSortRust items keys key).Pairwise fun a b => key a * M + g a ≤ key b * M + g b := by
  obtain ⟨hlen, hplace⟩ := countingSort_place key items keys h
  rw [List.pairwise_iff_getElem] at hs ⊢
  intro p q hp hq hpq
  obtain ⟨i, hi, rfl⟩ := posK_surj key items keys h (hlen ▸ hp)
  obtain ⟨i', hi', rfl⟩ := posK_surj key items keys h (hlen ▸ hq)
  rw [List.getElem_eq_getD default, List.getElem_eq_getD default, hplace i hi, hplace i' hi']
  have hgi := hg (items.getD i default)
  have hgi' := hg (items.getD i' default)
  rcases Nat.lt_trichotomy (key (items.getD i default)) (key (items.getD i' default)) with hk | hk | hk
  · have : (key (items.getD i default) + 1) * M ≤ key (items.getD i' default) * M := Nat.mul_le_mul_right _ hk
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  · rcases Nat.lt_trichotomy i i' with hii | rfl | hii
    · have := hs i i' hi hi' hii
      rw [List.getElem_eq_getD default, List.getElem_eq_getD default] at this
      rw [hk]; omega
    · omega
    · exfalso
      have := posK_lt_same key items hi hii hk.symm
      omega
  · exfalso
    have := posK_le_of_lt key items hi' (i' := i) hk
    omega

end Sorted

/-! ## The radix sort -/

/-- A pair's word modulo `2^(8t)`: the bytes the first `t` passes have sorted. -/
def wordLow (t : ℕ) (p : BitVec 64 × BitVec 16) : ℕ := p.1.toNat % 2 ^ (8 * t)

theorem wordLow_succ {t : ℕ} (ht : t < 8) (p : BitVec 64 × BitVec 16) :
    wordLow (t + 1) p = byteKey t p * 2 ^ (8 * t) + wordLow t p := by
  unfold wordLow byteKey
  rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (show 8 * t < 64 by omega), show 8 * (t + 1) = 8 * t + 8 by ring, pow_add, Nat.mod_mul]
  ring

/-- **The passes sort by the bytes they have seen**: after `t ≤ 8` passes, the pairs are sorted by their word modulo
`2^(8t)`. -/
theorem sortPasses_sorted (pairs : List (BitVec 64 × BitVec 16)) : ∀ t ≤ 8,
    ((List.range t).foldl (fun pairs byte ↦ countingSortRust pairs 256 (byteKey byte)) pairs).Pairwise
      fun a b => wordLow t a ≤ wordLow t b
  | 0, _ => List.pairwise_of_forall fun a b => by simp [wordLow, Nat.mod_one]
  | t + 1, ht => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have := countingSort_sorted (byteKey t) _ 256 (2 ^ (8 * t)) (wordLow t) (fun x _ => byteKey_lt t x)
      (fun x => Nat.mod_lt _ (by positivity)) (sortPasses_sorted pairs t (by omega))
    exact this.imp fun h => by rw [wordLow_succ (by omega), wordLow_succ (by omega)]; exact h

/-- After the eight passes, the pairs are sorted by word. -/
theorem sortPasses_sorted_word (pairs : List (BitVec 64 × BitVec 16)) :
    ((List.range 8).foldl (fun pairs byte ↦ countingSortRust pairs 256 (byteKey byte)) pairs).Pairwise
      fun a b => a.1.toNat ≤ b.1.toNat :=
  (sortPasses_sorted pairs 8 le_rfl).imp fun {a b} h => by
    simpa only [wordLow, Nat.mod_eq_of_lt a.1.isLt, Nat.mod_eq_of_lt b.1.isLt] using h

/-- info: 'Rv64mc.Heap.Radix.sortPasses_sorted_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sortPasses_sorted_word

end Rv64mc.Heap.Radix

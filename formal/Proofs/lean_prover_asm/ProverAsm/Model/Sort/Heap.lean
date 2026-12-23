module

/-!
# `heapsort`, on lists

`core::slice::sort::unstable::heapsort` by a total preorder `le`, its `is_less(a, b)` being `¬le b a`:

```text
for i in (0..len + len / 2).rev() {
    let sift_idx = if i >= len { i - len } else { v.swap(0, i); 0 };
    sift_down(&mut v[..min(i, len)], sift_idx, is_less);
}
```

`sift le n L node` is `sift_down` on the first `n` elements; `step le len L i` one turn of the loop; `outer le len L c`
the turns `c - 1` down to `0`; `heapsort le L` the whole sort. A machine proof follows the code by the unfolding
equations (`sift_eq`, `outer_succ`); the result is a permutation of `L` (`heapsort_perm`) sorted by `le`
(`heapsort_sorted`). Elements are read with `getD` and the type's `default`.

The proof: `HeapFrom le n L s`, every node from `s` on above its children below `n`. `sift` from `p` makes it hold
from `p` when it held from `p + 1` (`sift_heap`), through the hole invariant `Hole` (heap everywhere but at the node
moving down, whose children are below its parent). The heap's root is its largest element (`root_max`). The loop
builds the heap from `len / 2` down (`Inv`, `c ≥ len`), then swaps the root to `i` and sifts the rest (`c < len`):
the suffix from `c` sorted, every element before it below every element in it.
-/

@[expose] public section

namespace ProverAsm.Model.Sort

variable {α : Type} [Inhabited α] (le : α → α → Prop) [DecidableRel le]

/-- `L` with the elements at `i` and `j` exchanged. -/
def swapL (L : List α) (i j : Nat) : List α := (L.set i (L.getD j default)).set j (L.getD i default)

/-- The child `sift_down` follows: the right one when it exists and the left one is below it. -/
def pick (n : Nat) (L : List α) (node : Nat) : Nat :=
  if 2 * node + 2 < n ∧ ¬le (L.getD (2 * node + 2) default) (L.getD (2 * node + 1) default) then 2 * node + 2
  else 2 * node + 1

theorem pick_gt (n : Nat) (L : List α) (node : Nat) : node < pick le n L node := by
  unfold pick; split <;> omega

/-- `sift_down` on the first `n` elements, from `node`. -/
def sift (n : Nat) (L : List α) (node : Nat) : List α :=
  if 2 * node + 1 < n then
    if pick le n L node < n ∧ ¬le (L.getD (pick le n L node) default) (L.getD node default) then
      sift n (swapL L node (pick le n L node)) (pick le n L node)
    else L
  else L
termination_by n - node
decreasing_by have := pick_gt le n L node; omega

/-- One turn of the loop, at `i`. -/
def step (len : Nat) (L : List α) (i : Nat) : List α :=
  if len ≤ i then sift le len L (i - len) else sift le i (swapL L 0 i) 0

/-- The turns `c - 1` down to `0`. -/
def outer (len : Nat) (L : List α) : Nat → List α
  | 0 => L
  | c + 1 => outer len (step le len L c) c

/-- **`heapsort`.** -/
def heapsort (L : List α) : List α := outer le L.length L (L.length + L.length / 2)

/-! ## Unfolding -/

theorem pick_cases (n : Nat) (L : List α) (node : Nat) :
    (pick le n L node = 2 * node + 2 ∧ 2 * node + 2 < n ∧
      ¬le (L.getD (2 * node + 2) default) (L.getD (2 * node + 1) default)) ∨
    (pick le n L node = 2 * node + 1 ∧
      (2 * node + 2 < n → le (L.getD (2 * node + 2) default) (L.getD (2 * node + 1) default))) := by
  unfold pick
  by_cases h : 2 * node + 2 < n ∧ ¬le (L.getD (2 * node + 2) default) (L.getD (2 * node + 1) default)
  · rw [ite_eq_left h]; exact .inl ⟨rfl, h⟩
  · rw [ite_eq_right h]; exact .inr ⟨rfl, fun h1 => Classical.byContradiction fun h2 => h ⟨h1, h2⟩⟩

/-- **One step of `sift`**: no child, the node above its child, or a swap and on from the child. -/
theorem sift_eq (n : Nat) (L : List α) (node : Nat) :
    sift le n L node = if 2 * node + 1 < n then
      if pick le n L node < n ∧ ¬le (L.getD (pick le n L node) default) (L.getD node default) then
        sift le n (swapL L node (pick le n L node)) (pick le n L node)
      else L
    else L := by
  rw [sift]

theorem outer_succ (len : Nat) (L : List α) (c : Nat) : outer le len L (c + 1) = outer le len (step le len L c) c :=
  rfl

/-! ## Swaps -/

section
variable {le}

theorem swapL_length (L : List α) (i j : Nat) : (swapL L i j).length = L.length := by
  simp [swapL]

theorem swapL_getD {L : List α} {i j : Nat} (hi : i < L.length) (hj : j < L.length) (k : Nat) :
    (swapL L i j).getD k default =
      if k = j then L.getD i default else if k = i then L.getD j default else L.getD k default := by
  unfold swapL
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hkj : k = j
  · subst hkj; simp [hj, List.getD_eq_getElem?_getD]
  · rw [ite_eq_right (Ne.symm hkj), ite_eq_right hkj, List.getElem?_set]
    by_cases hki : k = i
    · subst hki; simp [hi, List.getD_eq_getElem?_getD]
    · rw [ite_eq_right (Ne.symm hki), ite_eq_right hki, List.getD_eq_getElem?_getD]

theorem swapL_perm {L : List α} {i j : Nat} (hi : i < L.length) (hj : j < L.length) : (swapL L i j).Perm L := by
  have := List.set_set_perm hi hj
  unfold swapL
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

/-- The swap of elements `i` and `j`, as `ElemsAt.swap` states it. -/
theorem swapL_eq {L : List α} {i j : Nat} (hi : i < L.length) (hj : j < L.length) :
    swapL L i j = (L.set i L[j]).set j L[i] := by
  unfold swapL
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi, Option.getD_some]

end

/-! ## `sift` permutes the first `n` elements -/

theorem sift_length (n : Nat) (L : List α) (node : Nat) : (sift le n L node).length = L.length := by
  induction L, node using sift.induct le n with
  | case1 L node h1 h2 ih => rw [sift_eq, ite_eq_left h1, ite_eq_left h2, ih, swapL_length]
  | case2 L node h1 h2 => rw [sift_eq, ite_eq_left h1, ite_eq_right h2]
  | case3 L node h1 => rw [sift_eq, ite_eq_right h1]

/-- `sift` on the first `n ≤ |L|` elements: a permutation that keeps the elements from `n` on and takes each of the
first `n` from the first `n`. -/
theorem sift_perm {n : Nat} {L : List α} {node : Nat} (hn : n ≤ L.length) :
    (sift le n L node).Perm L ∧ (∀ k, n ≤ k → (sift le n L node).getD k default = L.getD k default) ∧
      ∀ k < n, ∃ k' < n, (sift le n L node).getD k default = L.getD k' default := by
  induction L, node using sift.induct le n with
  | case1 L node h1 h2 ih =>
    rw [sift_eq, ite_eq_left h1, ite_eq_left h2]
    have hp := h2.1
    have hnode := pick_gt le n L node
    obtain ⟨p1, p2, p3⟩ := ih (by rw [swapL_length]; exact hn)
    refine ⟨p1.trans (swapL_perm (by omega) (by omega)), fun k hk => ?_, fun k hk => ?_⟩
    · rw [p2 k hk, swapL_getD (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    · obtain ⟨k', hk', e⟩ := p3 k hk
      rw [e, swapL_getD (by omega) (by omega)]
      split
      · exact ⟨node, by omega, rfl⟩
      · split
        · exact ⟨_, hp, rfl⟩
        · exact ⟨k', hk', rfl⟩
  | case2 L node h1 h2 =>
    rw [sift_eq, ite_eq_left h1, ite_eq_right h2]
    exact ⟨List.Perm.refl _, fun _ _ => rfl, fun k hk => ⟨k, hk, rfl⟩⟩
  | case3 L node h1 =>
    rw [sift_eq, ite_eq_right h1]
    exact ⟨List.Perm.refl _, fun _ _ => rfl, fun k hk => ⟨k, hk, rfl⟩⟩

/-! ## Heaps -/

/-- `c` is a child of `j`. -/
def Child (j c : Nat) : Prop := c = 2 * j + 1 ∨ c = 2 * j + 2

/-- Every node from `s` on is above its children below `n`. -/
def HeapFrom (n : Nat) (L : List α) (s : Nat) : Prop :=
  ∀ j c, s ≤ j → Child j c → c < n → le (L.getD c default) (L.getD j default)

/-- The hole invariant of `sift` from `s`, the node at `p`: every node from `s` on but `p` above its children, and
`p`'s children below `p`'s parent. -/
def Hole (n : Nat) (L : List α) (s p : Nat) : Prop :=
  (∀ j c, s ≤ j → j ≠ p → Child j c → c < n → le (L.getD c default) (L.getD j default)) ∧
    ∀ q c, s ≤ q → Child q p → Child p c → c < n → le (L.getD c default) (L.getD q default)

/-- The suffix from `c` sorted, every element before `c` below every element from `c`. -/
def Tail (L : List α) (c : Nat) : Prop :=
  (∀ a b, c ≤ a → a < b → b < L.length → le (L.getD a default) (L.getD b default)) ∧
    ∀ a b, a < c → c ≤ b → b < L.length → le (L.getD a default) (L.getD b default)

/-- The loop's invariant before the turns `c - 1` down to `0`: building the heap (`len ≤ c`), or the heap of the
first `c` elements before the sorted rest. -/
def Inv (len : Nat) (L : List α) (c : Nat) : Prop :=
  L.length = len ∧ if len ≤ c then HeapFrom le len L (c - len) else HeapFrom le c L 0 ∧ Tail le L c

theorem child_inj {j j' c : Nat} (h : Child j c) (h' : Child j' c) : j = j' := by
  unfold Child at h h'; omega

variable {le}
variable (htot : ∀ a b, le a b ∨ le b a) (htrans : ∀ {a b c}, le a b → le b c → le a c)
include htot htrans

/-- **`sift` from `p`, with the hole at `p`, makes a heap from `s`.** -/
theorem sift_hole {n : Nat} {L : List α} {s p : Nat} (hn : n ≤ L.length) (hsp : s ≤ p) (h : Hole le n L s p) :
    HeapFrom le n (sift le n L p) s := by
  induction L, p using sift.induct le n with
  | case1 L node h1 h2 ih =>
    rw [sift_eq, ite_eq_left h1, ite_eq_left h2]
    obtain ⟨hc, hlt⟩ := h2
    have hnode : node < pick le n L node := pick_gt le n L node
    have hcn : Child node (pick le n L node) := by
      rcases pick_cases le n L node with h | h
      · exact .inr h.1
      · exact .inl h.1
    have hl : n ≤ (swapL L node (pick le n L node)).length := by rw [swapL_length]; exact hn
    have g := swapL_getD (L := L) (i := node) (j := pick le n L node) (by omega) (by omega)
    have hle : le (L.getD node default) (L.getD (pick le n L node) default) := (htot _ _).resolve_right hlt
    -- the other child is below the one picked
    have hother : ∀ o, Child node o → o < n → le (L.getD o default) (L.getD (pick le n L node) default) :=
      fun o ho hon => by
        rcases pick_cases le n L node with ⟨e, -, h3⟩ | ⟨e, h2⟩ <;> rw [e] <;> rcases ho with rfl | rfl
        · exact (htot _ _).resolve_left h3
        · exact (htot _ _).elim id id
        · exact (htot _ _).elim id id
        · exact h2 hon
    refine ih hl (by omega) ⟨fun j o hj hjc hjo hon => ?_, fun q o hq hqc hco hon => ?_⟩
    · rw [g, g]
      by_cases hjn : j = node
      · rw [hjn, ite_eq_right (show ¬node = pick le n L node by omega), ite_eq_left rfl]
        by_cases hoc : o = pick le n L node
        · rw [ite_eq_left hoc]; exact hle
        · rw [ite_eq_right hoc, ite_eq_right (show ¬o = node by rw [hjn] at hjo; unfold Child at hjo; omega)]
          exact hother o (hjn ▸ hjo) hon
      · rw [ite_eq_right hjc, ite_eq_right hjn]
        by_cases hoc : o = pick le n L node
        · exact absurd (child_inj hjo (hoc ▸ hcn)) hjn
        rw [ite_eq_right hoc]
        by_cases hon' : o = node
        · -- `j` is `node`'s parent
          rw [hon', ite_eq_left rfl]
          exact h.2 j _ hj (hon' ▸ hjo) hcn hc
        · rw [ite_eq_right hon']
          exact h.1 j o hj hjn hjo hon
    · -- `q` is the picked child's parent: `node`
      rw [child_inj hqc hcn, g, g, ite_eq_right (show ¬o = pick le n L node by unfold Child at hco; omega),
        ite_eq_right (show ¬o = node by unfold Child at hco; omega),
        ite_eq_right (show ¬node = pick le n L node by omega), ite_eq_left rfl]
      exact h.1 _ o (by omega) (by omega) hco hon
  | case2 L node h1 h2 =>
    rw [sift_eq, ite_eq_left h1, ite_eq_right h2]
    intro j o hj hjo hon
    by_cases hjn : j = node
    · rw [hjn] at hjo ⊢
      have hc : pick le n L node < n := by rcases pick_cases le n L node with h | h <;> omega
      have hle : le (L.getD (pick le n L node) default) (L.getD node default) :=
        Classical.byContradiction fun h' => h2 ⟨hc, h'⟩
      refine htrans ?_ hle
      rcases pick_cases le n L node with ⟨e, -, h4⟩ | ⟨e, h3⟩ <;> rw [e] <;> rcases hjo with rfl | rfl
      · exact (htot _ _).resolve_left h4
      · exact (htot _ _).elim id id
      · exact (htot _ _).elim id id
      · exact h3 hon
    · exact h.1 j o hj hjn hjo hon
  | case3 L node h1 =>
    rw [sift_eq, ite_eq_right h1]
    intro j o hj hjo hon
    by_cases hjn : j = node
    · rw [hjn] at hjo; unfold Child at hjo; omega
    · exact h.1 j o hj hjn hjo hon

/-- **`sift` from `p` makes a heap from `p`** when it was one from `p + 1`. -/
theorem sift_heap {n : Nat} {L : List α} {p : Nat} (hn : n ≤ L.length) (h : HeapFrom le n L (p + 1)) :
    HeapFrom le n (sift le n L p) p :=
  sift_hole htot htrans hn (Nat.le_refl p)
    ⟨fun j c hj hjp hjc hcn => h j c (by omega) hjc hcn, fun q c hq hqc _ _ => by unfold Child at hqc; omega⟩

omit [DecidableRel le] in
/-- **The root of a heap is its largest element.** -/
theorem root_max {n : Nat} {L : List α} (h : HeapFrom le n L 0) : ∀ k < n, le (L.getD k default) (L.getD 0 default)
  | 0, _ => (htot _ _).elim id id
  | k + 1, hk =>
    htrans (h (k / 2) (k + 1) (Nat.zero_le _) (by unfold Child; omega) hk) (root_max h (k / 2) (by omega))
termination_by k => k

/-- **One turn keeps the invariant.** -/
theorem step_inv {len : Nat} {L : List α} {c : Nat} (h : Inv le len L (c + 1)) : Inv le len (step le len L c) c := by
  obtain ⟨hlen, h⟩ := h
  unfold step
  by_cases hc : len ≤ c
  · rw [ite_eq_left hc]
    rw [ite_eq_left (by omega), show c + 1 - len = c - len + 1 by omega] at h
    exact ⟨by rw [sift_length, hlen], by rw [ite_eq_left hc]; exact sift_heap htot htrans (by omega) h⟩
  rw [ite_eq_right hc]
  -- the heap of the first `c + 1` and the rest
  have hH : HeapFrom le (c + 1) L 0 ∧ Tail le L (c + 1) := by
    split at h
    · rw [show c + 1 - len = 0 by omega] at h
      refine ⟨by rw [show c + 1 = len by omega]; exact h, fun a b h1 _ h3 => ?_, fun a b _ h2 h3 => ?_⟩ <;> omega
    · exact h
  obtain ⟨H, T⟩ := hH
  have hc0 : 0 < L.length := by omega
  have hcl : c < L.length := by omega
  have g1 := swapL_getD (L := L) (i := 0) (j := c) hc0 hcl
  have hl1 : c ≤ (swapL L 0 c).length := by rw [swapL_length]; omega
  have H1 : HeapFrom le c (swapL L 0 c) 1 := fun j o hj hjo hon => by
    rw [g1, g1, ite_eq_right (show ¬o = c by omega), ite_eq_right (show ¬o = 0 by unfold Child at hjo; omega),
      ite_eq_right (show ¬j = c by unfold Child at hjo; omega), ite_eq_right (show ¬j = 0 by omega)]
    exact H j o (by omega) hjo (by omega)
  have H' := sift_heap htot htrans hl1 H1
  obtain ⟨-, hkeep, hfrom⟩ := sift_perm le hl1 (node := 0)
  have hlen' : (sift le c (swapL L 0 c) 0).length = len := by rw [sift_length, swapL_length, hlen]
  refine ⟨hlen', ?_⟩
  rw [ite_eq_right hc]
  refine ⟨H', fun a b ha hab hb => ?_, fun a b ha hb hbl => ?_⟩
  · rw [hlen'] at hb
    rw [hkeep a ha, hkeep b (by omega), g1, g1, ite_eq_right (show ¬b = c by omega), ite_eq_right (show ¬b = 0 by omega)]
    by_cases hac : a = c
    · rw [ite_eq_left hac]; exact T.2 0 b (by omega) (by omega) (by omega)
    · rw [ite_eq_right hac, ite_eq_right (show ¬a = 0 by omega)]; exact T.1 a b (by omega) hab (by omega)
  · rw [hlen'] at hbl
    obtain ⟨k', hk', e⟩ := hfrom a ha
    rw [e, hkeep b hb, g1, g1, ite_eq_right (show ¬k' = c by omega)]
    -- element `k'` of the swapped list is `L[m]`, `m ≤ c`
    have hm : ∃ m ≤ c, (if k' = 0 then L.getD c default else L.getD k' default) = L.getD m default := by
      split
      · exact ⟨c, Nat.le_refl c, rfl⟩
      · exact ⟨k', by omega, rfl⟩
    obtain ⟨m, hmc, em⟩ := hm
    rw [em]
    by_cases hbc : b = c
    · rw [ite_eq_left hbc]; exact root_max htot htrans H m (by omega)
    · rw [ite_eq_right hbc, ite_eq_right (show ¬b = 0 by omega)]; exact T.2 m b (by omega) (by omega) (by omega)

theorem outer_inv {len : Nat} : ∀ {L : List α} {c : Nat}, Inv le len L c → Inv le len (outer le len L c) 0
  | _, 0, h => h
  | L, c + 1, h => outer_inv (L := step le len L c) (c := c) (step_inv htot htrans h)

omit htot htrans in
theorem outer_perm {len : Nat} : ∀ {L : List α} {c : Nat}, L.length = len → (outer le len L c).Perm L
  | _, 0, _ => List.Perm.refl _
  | L, c + 1, hl => by
    have hs : (step le len L c).Perm L ∧ (step le len L c).length = len := by
      unfold step
      split
      · exact ⟨(sift_perm le (by omega)).1, by rw [sift_length, hl]⟩
      · have hc : c < L.length := by omega
        have hl1 : c ≤ (swapL L 0 c).length := by rw [swapL_length]; omega
        exact ⟨(sift_perm le hl1).1.trans (swapL_perm (by omega) hc), by rw [sift_length, swapL_length, hl]⟩
    exact (outer_perm hs.2).trans hs.1

omit htot htrans in
/-- **`heapsort` permutes.** -/
theorem heapsort_perm (L : List α) : (heapsort le L).Perm L := outer_perm rfl

/-- **`heapsort` sorts.** -/
theorem heapsort_sorted (L : List α) : (heapsort le L).Pairwise le := by
  have h0 : Inv le L.length L (L.length + L.length / 2) :=
    ⟨rfl, by rw [ite_eq_left (by omega)]; intro j o hj hjo hon; unfold Child at hjo; omega⟩
  obtain ⟨hlen, h⟩ := outer_inv htot htrans h0
  rw [List.pairwise_iff_getElem]
  intro a b ha hb hab
  have e : ∀ {k} (hk : k < (heapsort le L).length), (heapsort le L)[k] = (heapsort le L).getD k default :=
    fun hk => by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have hb' : b < L.length := by have := hb; unfold heapsort at this; omega
  rw [e, e]
  unfold heapsort
  split at h
  · omega
  · exact h.2.1 a b (Nat.zero_le _) hab hb

end ProverAsm.Model.Sort

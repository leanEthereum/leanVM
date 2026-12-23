module

public import ProverAsm.Model.Sort.Heap
public import ProverAsm.Model.Sort.Insert

/-!
# `quicksort`, on lists

`core::slice::sort::unstable::quicksort` by a total preorder `le`, its `is_less(a, b)` being `¬le b a`. Each turn of
its loop picks a pivot, swaps it to `v[0]` and partitions `v[1..]` by `partition_lomuto_branchless_cyclic`:

```text
gap = v[0] (a copy in tmp); right = 1; num_lt = 0
for each right in 1.., then tmp:          -- the slice's elements, then the copy
    x = v[right]                          -- tmp at the last turn
    v[gap] = v[num_lt]; v[num_lt] = x; gap = right
    num_lt += q(x)
```

`q` is `is_less(x, pivot)`, or `!is_less(pivot, x)` in the equal partition. `cyc M k g x` is one turn: the gap at `g`,
the left count `k`. `Cyc q ys M g k` is the loop's invariant over the slice `ys` it partitions: the first `g` places
hold a permutation of `ys[1..g + 1)`, those below `k` in `q`, the others not; from `g + 1` on `ys` as it was. A turn
keeps it (`cyc_step`); the last, on `tmp = ys[0]`, ends with a permutation of `ys` split at the count (`cyc_last`).
The pivot then swaps to the count (`pivot_split`).

The loop runs on the slice's suffix `cur`; the prefix `pre` before it is done (`Done`): sorted, below every element
of `cur`. A turn with the pivot `p` moves the left part, sorted by the recursion, and `p` into the prefix
(`done_lt`; in the equal partition, the left part all equal to the ancestor pivot, `done_eq`); the small sort or
`heapsort` sorts the last `cur` (`done_fin`).
-/

@[expose] public section

namespace ProverAsm.Model.Sort

section
variable {α : Type} [Inhabited α]

/-! ## The cyclic partition -/

/-- One turn of the cyclic partition: the element at the left count `k` to the gap `g`, `x` to `k`. -/
def cyc (M : List α) (k g : Nat) (x : α) : List α := (M.set g (M.getD k default)).set k x

/-- `q` holds below `k` and not from `k` to the end. -/
def Split (q : α → Prop) (k : Nat) (L : List α) : Prop :=
  (∀ i < k, q (L.getD i default)) ∧ ∀ i, k ≤ i → i < L.length → ¬q (L.getD i default)

/-- **The partition loop's invariant**, the gap at `g`, the left count `k`, over the slice `ys`. -/
structure Cyc (q : α → Prop) (ys M : List α) (g k : Nat) : Prop where
  len : M.length = ys.length
  hg : g < ys.length
  hk : k ≤ g
  split : Split q k (M.take g)
  rest : M.drop (g + 1) = ys.drop (g + 1)
  perm : (M.take g).Perm ((ys.drop 1).take g)

theorem ext_getD {L L' : List α} (hl : L.length = L'.length)
    (h : ∀ i < L.length, L.getD i default = L'.getD i default) : L = L' := by
  refine List.ext_getElem hl fun i h1 h2 => ?_
  have := h i h1
  rwa [getD_eq h1, getD_eq h2] at this

theorem getD_take {L : List α} {n i : Nat} (hi : i < n) : (L.take n).getD i default = L.getD i default := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hi]

theorem cyc_length (M : List α) (k g : Nat) (x : α) : (cyc M k g x).length = M.length := by
  simp [cyc]

theorem cyc_getD {M : List α} {k g : Nat} {x : α} (hk : k < M.length) (hg : g < M.length) (i : Nat) :
    (cyc M k g x).getD i default =
      if i = k then x else if i = g then M.getD k default else M.getD i default := by
  unfold cyc
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases hik : i = k
  · subst hik; simp [hk]
  · by_cases hig : i = g
    · subst hig; simp [Ne.symm hik, hik, hg]
    · simp [Ne.symm hik, hik, Ne.symm hig, hig]

/-- `M`'s first `g` places and `x`. -/
theorem getD_snoc {M : List α} {g : Nat} {x : α} (hg : g ≤ M.length) (i : Nat) (hi : i ≤ g) :
    (M.take g ++ [x]).getD i default = if i = g then x else M.getD i default := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases h : i = g
  · subst h; rw [List.getElem?_append_right (by simp [Nat.min_le_left])]; simp [Nat.min_eq_left hg]
  · rw [List.getElem?_append_left (by simp; omega)]; simp [h, show i < g by omega]

/-- A turn on the first `g + 1` places: the swap of `g` and `k` in the first `g` and `x`. -/
theorem cyc_take {M : List α} {k g : Nat} {x : α} (hk : k ≤ g) (hg : g < M.length) :
    (cyc M k g x).take (g + 1) = swapL (M.take g ++ [x]) g k := by
  have hlt : (M.take g ++ [x]).length = g + 1 := by simp; omega
  refine ext_getD (by rw [swapL_length, hlt]; simp [cyc]; omega) fun i hi => ?_
  have hi' : i < g + 1 := by simp [cyc] at hi; omega
  rw [getD_take hi', swapL_getD (by rw [hlt]; omega) (by rw [hlt]; omega), cyc_getD (by omega) hg,
    getD_snoc (by omega) g (Nat.le_refl _), getD_snoc (by omega) k hk, getD_snoc (by omega) i (by omega)]
  by_cases hik : i = k
  · simp [hik]
  · by_cases hig : i = g
    · subst hig; simp [hik, show k ≠ i by omega]
    · simp [hik, hig]

/-- The split after a turn. -/
theorem cyc_split {q : α → Prop} {M : List α} {k g : Nat} {x : α} (hk : k ≤ g) (hg : g < M.length)
    (hs : Split q k (M.take g)) [Decidable (q x)] :
    Split q (k + if q x then 1 else 0) ((cyc M k g x).take (g + 1)) := by
  rw [cyc_take hk hg]
  have hlt : (M.take g ++ [x]).length = g + 1 := by simp; omega
  have e : ∀ j < g, (M.take g ++ [x]).getD j default = M.getD j default := fun j hj => by
    rw [getD_snoc (by omega) j (by omega), ite_eq_right (by omega)]
  have eg : (M.take g ++ [x]).getD g default = x := by
    rw [getD_snoc (by omega) g (Nat.le_refl _), ite_eq_left rfl]
  have hsw := fun i => swapL_getD (L := M.take g ++ [x]) (i := g) (j := k) (by rw [hlt]; omega) (by rw [hlt]; omega) i
  obtain ⟨hl, hr⟩ := hs
  have hl' : ∀ i < k, q (M.getD i default) := fun i hi => by rw [← getD_take (n := g) (by omega)]; exact hl i hi
  have hr' : ∀ i, k ≤ i → i < g → ¬q (M.getD i default) := fun i h1 h2 => by
    rw [← getD_take (n := g) h2]; exact hr i h1 (by simp; omega)
  constructor
  · intro i hi
    rw [hsw]
    split at hi
    · by_cases hik : i = k
      · rw [ite_eq_left hik, eg]; assumption
      · rw [ite_eq_right hik, ite_eq_right (by omega), e i (by omega)]; exact hl' i (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), e i (by omega)]; exact hl' i (by omega)
  · intro i h1 h2
    rw [swapL_length, hlt] at h2
    rw [hsw]
    by_cases hik : i = k
    · subst hik
      split at h1
      · omega
      · rw [ite_eq_left rfl, eg]; assumption
    · rw [ite_eq_right hik]
      by_cases hig : i = g
      · subst hig
        have hkg : k < i := by omega
        rw [ite_eq_left rfl, e k hkg]; exact hr' k (Nat.le_refl _) hkg
      · rw [ite_eq_right hig, e i (by omega)]; exact hr' i (by split at h1 <;> omega) (by omega)

/-- The loop's start: the gap at `0`, no element on the left. -/
theorem cyc_init (q : α → Prop) {ys : List α} (h : 0 < ys.length) : Cyc q ys ys 0 0 :=
  ⟨rfl, h, Nat.le_refl _, ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => by simp at h⟩, rfl, by simp⟩

/-- **A turn of the loop** on the slice's element `g + 1`. -/
theorem cyc_step {q : α → Prop} [DecidablePred q] {ys M : List α} {g k : Nat} (h : Cyc q ys M g k)
    (hg : g + 1 < ys.length) :
    Cyc q ys (cyc M k g (M.getD (g + 1) default)) (g + 1) (k + if q (M.getD (g + 1) default) then 1 else 0) := by
  have hM := h.len
  have hx : M.getD (g + 1) default = ys.getD (g + 1) default := by
    have := congrArg (fun L => L.getD 0 default) h.rest
    simpa [List.getD_eq_getElem?_getD] using this
  refine ⟨by rw [cyc_length, hM], hg, by have := h.hk; split <;> omega, cyc_split h.hk (by omega) h.split, ?_, ?_⟩
  · rw [show g + 1 + 1 = (g + 1) + 1 from rfl]
    have : (cyc M k g (M.getD (g + 1) default)).drop (g + 1 + 1) = M.drop (g + 1 + 1) := by
      have := h.hk
      unfold cyc; rw [List.drop_set_of_lt (by omega), List.drop_set_of_lt (by omega)]
    rw [this, ← List.drop_drop, h.rest, List.drop_drop]
  · rw [cyc_take h.hk (by omega)]
    refine (swapL_perm (by simp; omega) (by simp; have := h.hk; omega)).trans ?_
    have hd : (ys.drop 1)[g]? = some (ys.getD (g + 1) default) := by
      rw [List.getElem?_drop, List.getD_eq_getElem?_getD, show 1 + g = g + 1 by omega,
        List.getElem?_eq_getElem (by omega)]; rfl
    rw [List.take_add_one, hd, hx]
    exact h.perm.append (List.Perm.refl _)

/-- **The last turn**, on `tmp = ys[0]`: a permutation of `ys`, split at the count. -/
theorem cyc_last {q : α → Prop} [DecidablePred q] {ys M : List α} {g k : Nat} (h : Cyc q ys M g k)
    (hg : g + 1 = ys.length) :
    let M' := cyc M k g (ys.getD 0 default)
    M'.length = ys.length ∧ M'.Perm ys ∧ Split q (k + if q (ys.getD 0 default) then 1 else 0) M' := by
  intro M'
  have hM := h.len
  have ht : M'.take (g + 1) = M' := List.take_of_length_le (by rw [cyc_length]; omega)
  refine ⟨by rw [cyc_length, hM], ?_, by rw [← ht]; exact cyc_split h.hk (by omega) h.split⟩
  rw [← ht, cyc_take h.hk (by omega)]
  refine (swapL_perm (by simp; omega) (by simp; have := h.hk; omega)).trans ?_
  have h1 : (ys.drop 1).take g = ys.drop 1 := List.take_of_length_le (by simp; omega)
  have hp := h.perm
  rw [h1] at hp
  refine (hp.append (List.Perm.refl _)).trans ?_
  obtain ⟨y, ys', rfl⟩ : ∃ y ys', ys = y :: ys' := by
    cases ys with
    | nil => simp at hg
    | cons y ys' => exact ⟨y, ys', rfl⟩
  simp

/-- **The pivot to the count**: `p` then the partitioned `M'` (`k ≤ M'.length`), `p` and the element at `k`
exchanged: below `k` in `q`, `p` at `k`, after it not in `q`. -/
theorem pivot_split {q : α → Prop} {p : α} {M : List α} {k : Nat} (hk : k ≤ M.length) (hs : Split q k M) :
    let V := swapL (p :: M) 0 k
    V.Perm (p :: M) ∧ V = V.take k ++ p :: V.drop (k + 1) ∧ (∀ x ∈ V.take k, q x) ∧ ∀ x ∈ V.drop (k + 1), ¬q x := by
  intro V
  have hl : (p :: M).length = M.length + 1 := rfl
  have hV : V.length = M.length + 1 := by rw [swapL_length]; rfl
  have hg := fun i => swapL_getD (L := p :: M) (i := 0) (j := k) (by simp) (by simp; omega) i
  have hVk : V.getD k default = p := by
    show (swapL (p :: M) 0 k).getD k default = p; rw [hg, ite_eq_left rfl]; rfl
  refine ⟨swapL_perm (by simp) (by simp; omega), ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : V.drop k = p :: V.drop (k + 1) := by
      have hVk' : V[k]'(by omega) = p := by rw [← getD_eq (by omega)]; exact hVk
      rw [List.drop_eq_getElem_cons (by omega), hVk']
    rw [← h1, List.take_append_drop]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_take] at hi
    rw [List.getElem_take, ← getD_eq, hg]
    rw [ite_eq_right (by omega)]
    split
    · rename_i h0; subst h0
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simpa [List.getD_eq_getElem?_getD] using hs.1 k' (by omega)
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      simpa [List.getD_eq_getElem?_getD] using hs.1 i' (by omega)
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_drop] at hi
    rw [List.getElem_drop, ← getD_eq, hg, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [show k + 1 + i = (k + i) + 1 by omega]
    simpa [List.getD_eq_getElem?_getD] using hs.2 (k + i) (by omega) (by omega)

end

/-! ## The loop's prefix -/

section
variable {α : Type} (le : α → α → Prop)

/-- The loop's prefix `pre` is done: sorted, below every element of the rest `cur`. -/
def Done (pre cur : List α) : Prop := pre.Pairwise le ∧ ∀ x ∈ pre, ∀ y ∈ cur, le x y

variable {le}
variable (htrans : ∀ a b c, le a b → le b c → le a c) (htotal : ∀ a b, le a b ∨ le b a)

theorem done_nil (cur : List α) : Done le [] cur := ⟨.nil, fun _ h => absurd h (List.not_mem_nil)⟩

include htrans in
/-- **A turn of the loop**: the left part `L`, below `p`, sorted as `L'`, and `p` join the prefix; `R` above `p` is
the rest. -/
theorem done_join {pre cur L L' R : List α} {p : α} (hd : Done le pre cur) (hc : cur.Perm (L ++ p :: R))
    (hL : ∀ x ∈ L, le x p) (hR : ∀ y ∈ R, le p y) (hL' : L'.Perm L) (hs : L'.Pairwise le) :
    Done le (pre ++ L' ++ [p]) R := by
  have hin : ∀ y, y ∈ L ++ p :: R → y ∈ cur := fun y h => hc.symm.subset h
  have hxp : ∀ x ∈ L', le x p := fun x hx => hL x (hL'.subset hx)
  refine ⟨?_, fun x hx y hy => ?_⟩
  · refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨hd.1, hs, fun x hx y hy => hd.2 x hx y
      (hin y (by simp [hL'.subset hy]))⟩, List.pairwise_singleton _ p, fun x hx y hy => ?_⟩
    rw [List.mem_singleton] at hy; subst hy
    rcases List.mem_append.1 hx with hx | hx
    · exact hd.2 x hx y (hin y (by simp))
    · exact hxp x hx
  · rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact hd.2 x hx y (hin y (by simp [hy]))
      · exact htrans _ _ _ (hxp x hx) (hR y hy)
    · rw [List.mem_singleton] at hx; subst hx; exact hR y hy

include htrans htotal in
/-- **A turn of the loop, partitioned by `is_less(x, p)`**: the left part, sorted, and `p` join the prefix. -/
theorem done_lt {pre cur L L' R : List α} {p : α} (hd : Done le pre cur) (hc : cur.Perm (L ++ p :: R))
    (hL : ∀ x ∈ L, ¬le p x) (hR : ∀ y ∈ R, ¬¬le p y) (hL' : L'.Perm L) (hs : L'.Pairwise le) :
    Done le (pre ++ L' ++ [p]) R :=
  done_join htrans hd hc (fun x hx => (htotal x p).resolve_right (hL x hx))
    (fun y hy => Classical.not_not.1 (hR y hy)) hL' hs

include htrans htotal in
/-- **A turn of the equal partition**, by `!is_less(p, x)`, the ancestor pivot `a` below every element of `cur` and
`p` below it: the left part, all equal to `p`, and `p` join the prefix. -/
theorem done_eq {pre cur L R : List α} {p a : α} (hd : Done le pre cur) (ha : ∀ y ∈ cur, le a y) (hpa : le p a)
    (hc : cur.Perm (L ++ p :: R)) (hL : ∀ x ∈ L, le x p) (hR : ∀ y ∈ R, ¬le y p) :
    Done le (pre ++ L ++ [p]) R := by
  have hin : ∀ y, y ∈ L → y ∈ cur := fun y h => hc.symm.subset (by simp [h])
  refine done_join htrans hd hc hL (fun y hy => (htotal p y).resolve_right (hR y hy)) (List.Perm.refl L) ?_
  exact List.pairwise_iff_forall_sublist.2 fun {x y} h =>
    htrans _ _ _ (hL x (h.subset (by simp))) (htrans _ _ _ hpa (ha y (hin y (h.subset (by simp)))))

/-- **The last part, sorted**: the whole slice sorted. -/
theorem done_fin {pre cur cur' : List α} (hd : Done le pre cur) (hp : cur'.Perm cur) (hs : cur'.Pairwise le) :
    (pre ++ cur').Pairwise le :=
  List.pairwise_append.2 ⟨hd.1, hs, fun x hx y hy => hd.2 x hx y (hp.subset hy)⟩

end

end ProverAsm.Model.Sort

end

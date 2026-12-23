module

public import ProverAsm.Model.Sort.Sort4

/-!
# `sort8_stable`, as Rust writes it

`sort8_stable(v, dst, scratch)` runs `sort4_stable` (`sort4M`, `Model.Sort.Sort4`) on `v`'s first four
elements into the scratch's first four, then on the last four into the scratch's last four, then
`bidirectional_merge` of the scratch's two runs into `dst`.

`bidirectional_merge` of 8 makes four steps from the front (`up`: the left run's next unless the right one's is less)
and four from the back (`down`: the left run's last unless the right one's is not less); then it checks the two ends
met, else it panics. Its steps depend only on the comparisons `cmp i j = lt r[j] l[i]` of the runs' elements: `mTags
cmp` is the elements it writes, as tags `.l i`, `.r j`.

For a total preorder `Le`, `lt x y` its strict part:
- `sort4M_sorted`: `sort4_stable` sorts, by its elements' ranks (`rank`), a check over the `4^4` rank vectors;
- `merge_ok`: on two sorted runs of 4, the merge is a sorted permutation and its ends meet, a check over the
  comparisons' staircases (`stair`, the `5^4` thresholds);
- `sort8_sorted`: `sort8_stable` gives a sorted permutation, its merge's ends meeting.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.Sort.Sort8K

open ProverAsm.Model.Sort (sort4M sort4Sel sort4Sel_perm sort4Sel_map)

variable {α : Type}

/-! ## `bidirectional_merge` of two runs of 4 -/

/-- An element of the two runs: the left one's `i`, the right one's `j`. -/
inductive Tag where
  | l (i : Nat)
  | r (j : Nat)
  deriving DecidableEq

/-- The merge's state: the front's `left` and `right` at `l[a]`, `r[b]`; the back's `left_rev` and `right_rev` at
`l[p - 1]`, `r[q - 1]`. -/
structure St where
  a : Nat
  b : Nat
  p : Nat
  q : Nat
  deriving DecidableEq

/-- The start: the front at both runs' first, the back at both runs' last. -/
def St.init : St := ⟨0, 0, 4, 4⟩

/-- `merge_up`: `r[b]` if `is_less(r[b], l[a])`, else `l[a]`. -/
def up (cmp : Nat → Nat → Bool) (s : St) : St × Tag :=
  if cmp s.a s.b then ({ s with b := s.b + 1 }, .r s.b) else ({ s with a := s.a + 1 }, .l s.a)

/-- `merge_down`: `l[p - 1]` if `is_less(r[q - 1], l[p - 1])`, else `r[q - 1]`. -/
def down (cmp : Nat → Nat → Bool) (s : St) : St × Tag :=
  if cmp (s.p - 1) (s.q - 1) then ({ s with p := s.p - 1 }, .l (s.p - 1)) else ({ s with q := s.q - 1 }, .r (s.q - 1))

/-- One iteration: a step from the front, one from the back. -/
def iter (cmp : Nat → Nat → Bool) (s : St) : St := { (up cmp s).1 with p := (down cmp s).1.p, q := (down cmp s).1.q }

/-- The state after `k` iterations. -/
def stAt (cmp : Nat → Nat → Bool) : Nat → St
  | 0 => St.init
  | k + 1 => iter cmp (stAt cmp k)

/-- The elements written, `dst[0]` to `dst[7]`: the front's four, then the back's in reverse. -/
def mTags (cmp : Nat → Nat → Bool) : List Tag :=
  [(up cmp (stAt cmp 0)).2, (up cmp (stAt cmp 1)).2, (up cmp (stAt cmp 2)).2, (up cmp (stAt cmp 3)).2,
    (down cmp (stAt cmp 3)).2, (down cmp (stAt cmp 2)).2, (down cmp (stAt cmp 1)).2, (down cmp (stAt cmp 0)).2]

/-- The two ends met: `left == left_end && right == right_end`. -/
def Met (cmp : Nat → Nat → Bool) : Prop :=
  (stAt cmp 4).a = (stAt cmp 4).p ∧ (stAt cmp 4).b = (stAt cmp 4).q

instance (cmp : Nat → Nat → Bool) : Decidable (Met cmp) := by unfold Met; infer_instance

/-- Two tags in a sorted output's order, by the comparisons. -/
def TagOk (cmp : Nat → Nat → Bool) : Tag → Tag → Prop
  | .l i, .l i' => i < i'
  | .r j, .r j' => j < j'
  | .l i, .r j => cmp i j = false
  | .r j, .l i => cmp i j = true

instance (cmp : Nat → Nat → Bool) (s t : Tag) : Decidable (TagOk cmp s t) := by
  cases s <;> cases t <;> unfold TagOk <;> infer_instance

/-- The eight tags. -/
def allTags : List Tag := [.l 0, .l 1, .l 2, .l 3, .r 0, .r 1, .r 2, .r 3]

/-- The merge on `cmp` is a permutation of the runs, in order, its ends meeting. -/
def MergeOk (cmp : Nat → Nat → Bool) : Prop :=
  (mTags cmp).Perm allTags ∧ (mTags cmp).Pairwise (TagOk cmp) ∧ Met cmp

instance (cmp : Nat → Nat → Bool) : Decidable (MergeOk cmp) := by unfold MergeOk; infer_instance

/-- The comparisons of a staircase: `l[i]` above `r[j]` from `i = t_j` on. -/
def stair (t0 t1 t2 t3 : Nat) (i j : Nat) : Bool := decide ([t0, t1, t2, t3].getD j 0 ≤ i)

/-- The merge on the staircase `t`, when it is one. -/
def StairOk (t0 t1 t2 t3 : Nat) : Prop := t0 ≤ t1 → t1 ≤ t2 → t2 ≤ t3 → MergeOk (stair t0 t1 t2 t3)

instance (t0 t1 t2 t3 : Nat) : Decidable (StairOk t0 t1 t2 t3) := by unfold StairOk; infer_instance

/-- **The merge on every staircase.** -/
theorem stair_ok : ∀ t0 < 5, ∀ t1 < 5, ∀ t2 < 5, ∀ t3 < 5, StairOk t0 t1 t2 t3 := by
  decide

/-- The threshold of a column `c0 → c1 → c2 → c3`: its first `true`. -/
def thr (c0 c1 c2 c3 : Bool) : Nat := if c0 then 0 else if c1 then 1 else if c2 then 2 else if c3 then 3 else 4

theorem thr_eq : ∀ c0 c1 c2 c3 : Bool, (c0 → c1) → (c1 → c2) → (c2 → c3) →
    c0 = decide (thr c0 c1 c2 c3 ≤ 0) ∧ c1 = decide (thr c0 c1 c2 c3 ≤ 1) ∧ c2 = decide (thr c0 c1 c2 c3 ≤ 2) ∧
      c3 = decide (thr c0 c1 c2 c3 ≤ 3) := by
  decide

theorem thr_mono : ∀ c0 c1 c2 c3 d0 d1 d2 d3 : Bool, (d0 → c0) → (d1 → c1) → (d2 → c2) → (d3 → c3) →
    thr c0 c1 c2 c3 ≤ thr d0 d1 d2 d3 := by
  decide

theorem thr_lt : ∀ c0 c1 c2 c3 : Bool, thr c0 c1 c2 c3 < 5 := by
  decide

/-- The merge's state after `k ≤ 4` iterations: `k` taken from the front, `k` from the back. -/
theorem stAt_inv (cmp : Nat → Nat → Bool) : ∀ k ≤ 4,
    (stAt cmp k).a + (stAt cmp k).b = k ∧ (stAt cmp k).p + (stAt cmp k).q = 8 - k ∧ (stAt cmp k).p ≤ 4 ∧
      (stAt cmp k).q ≤ 4
  | 0, _ => by simp [stAt, St.init]
  | k + 1, hk => by
    have ih := stAt_inv cmp k (by omega)
    simp only [stAt, iter, up, down]
    split <;> split <;> simp only <;> omega

/-- The steps read `cmp` at `i, j < 4`. -/
theorem reads_lt {cmp : Nat → Nat → Bool} {k : Nat} (hk : k < 4) :
    (stAt cmp k).a < 4 ∧ (stAt cmp k).b < 4 ∧ (stAt cmp k).p - 1 < 4 ∧ (stAt cmp k).q - 1 < 4 := by
  have := stAt_inv cmp k (by omega)
  omega

theorem up_congr {cmp cmp' : Nat → Nat → Bool} {s : St} (h : cmp s.a s.b = cmp' s.a s.b) : up cmp s = up cmp' s := by
  simp only [up, h]

theorem down_congr {cmp cmp' : Nat → Nat → Bool} {s : St} (h : cmp (s.p - 1) (s.q - 1) = cmp' (s.p - 1) (s.q - 1)) :
    down cmp s = down cmp' s := by
  simp only [down, h]

/-- **The merge reads `cmp` only at `i, j < 4`.** -/
theorem merge_congr {cmp cmp' : Nat → Nat → Bool} (h : ∀ i < 4, ∀ j < 4, cmp i j = cmp' i j) :
    ∀ k ≤ 4, stAt cmp k = stAt cmp' k ∧ (k < 4 → up cmp (stAt cmp k) = up cmp' (stAt cmp' k) ∧
      down cmp (stAt cmp k) = down cmp' (stAt cmp' k))
  | 0, _ => ⟨rfl, fun hk => have hr := reads_lt (cmp := cmp) hk
      ⟨up_congr (h _ hr.1 _ hr.2.1), down_congr (h _ hr.2.2.1 _ hr.2.2.2)⟩⟩
  | k + 1, hk => by
    obtain ⟨e, hs⟩ := merge_congr h k (by omega)
    obtain ⟨hu, hd⟩ := hs (by omega)
    have e' : stAt cmp (k + 1) = stAt cmp' (k + 1) := by
      simp only [stAt, iter]; rw [hu, hd]
    refine ⟨e', fun hk' => ?_⟩
    have hr := reads_lt (cmp := cmp) hk'
    rw [← e']
    exact ⟨up_congr (h _ hr.1 _ hr.2.1), down_congr (h _ hr.2.2.1 _ hr.2.2.2)⟩

theorem mergeOk_congr {cmp cmp' : Nat → Nat → Bool} (h : ∀ i < 4, ∀ j < 4, cmp i j = cmp' i j)
    (h' : MergeOk cmp') : MergeOk cmp := by
  have c := merge_congr h
  have et : mTags cmp = mTags cmp' := by
    simp only [mTags, (c 0 (by omega)).2 (by omega), (c 1 (by omega)).2 (by omega), (c 2 (by omega)).2 (by omega),
      (c 3 (by omega)).2 (by omega)]
  obtain ⟨hp, hs, hm⟩ := h'
  refine ⟨et ▸ hp, ?_, ?_⟩
  · rw [et]
    refine hs.imp_of_mem fun {x y} hx hy hxy => ?_
    have hx' := hp.subset hx
    have hy' := hp.subset hy
    simp only [allTags, List.mem_cons, List.not_mem_nil, or_false] at hx' hy'
    rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [TagOk] at hxy ⊢ <;> first | omega | (rw [h _ (by omega) _ (by omega)]; exact hxy)
  · unfold Met at hm ⊢
    rw [(c 4 (by omega)).1]
    exact hm

/-! ## `sort4_stable` sorts -/

/-- `sort4_stable` on ranks `R i`, sorted by them. -/
def Sort4Ok (r0 r1 r2 r3 : Nat) : Prop :=
  (sort4M (fun i j : Fin 4 => decide ([r0, r1, r2, r3].getD i.val 0 < [r0, r1, r2, r3].getD j.val 0)) 0 1 2 3).Pairwise
    fun i j => [r0, r1, r2, r3].getD i.val 0 ≤ [r0, r1, r2, r3].getD j.val 0

instance (r0 r1 r2 r3 : Nat) : Decidable (Sort4Ok r0 r1 r2 r3) := by unfold Sort4Ok; infer_instance

/-- **`sort4_stable` sorts every rank vector.** -/
theorem sort4_ranks : ∀ r0 < 5, ∀ r1 < 5, ∀ r2 < 5, ∀ r3 < 5, Sort4Ok r0 r1 r2 r3 := by
  decide

theorem sort4M_map {β : Type} (lt : α → α → Bool) (f : β → α) (v0 v1 v2 v3 : β) :
    sort4M lt (f v0) (f v1) (f v2) (f v3) = (sort4M (fun i j => lt (f i) (f j)) v0 v1 v2 v3).map f := by
  simp only [sort4M, sort4Sel_map, apply_ite f]

/-- `lt` the strict part of a total preorder `Le`. -/
structure LtOf (lt : α → α → Bool) (Le : α → α → Prop) : Prop where
  lt_iff : ∀ x y, lt x y = true ↔ ¬Le y x
  total : ∀ x y, Le x y ∨ Le y x
  trans : ∀ {x y z}, Le x y → Le y z → Le x z

namespace LtOf

variable {lt : α → α → Bool} {Le : α → α → Prop} (h : LtOf lt Le)
include h

theorem le_of_not_lt {x y : α} (hl : lt y x = false) : Le x y := by
  rcases h.total x y with e | e
  · exact e
  · cases h.total y x <;> first | assumption | skip
    exact Classical.byContradiction fun hn => by
      have := (h.lt_iff y x).mpr hn
      rw [hl] at this; cases this

theorem not_le_of_lt {x y : α} (hl : lt x y = true) : ¬Le y x := (h.lt_iff x y).mp hl

theorem le_of_lt {x y : α} (hl : lt x y = true) : Le x y := by
  rcases h.total x y with e | e
  · exact e
  · exact absurd e (h.not_le_of_lt hl)

theorem lt_trans_le {x y z : α} (h1 : lt x y = true) (h2 : Le y z) : lt x z = true :=
  (h.lt_iff x z).mpr fun e => h.not_le_of_lt h1 (h.trans h2 e)

theorem le_trans_lt {x y z : α} (h1 : Le x y) (h2 : lt y z = true) : lt x z = true :=
  (h.lt_iff x z).mpr fun e => h.not_le_of_lt h2 (h.trans e h1)

theorem lt_irrefl (x : α) : lt x x = false := by
  cases e : lt x x
  · rfl
  · exact absurd (h.le_of_lt e) (h.not_le_of_lt e)

end LtOf

theorem countP_lt {β : Type} {p q : β → Bool} :
    ∀ {l : List β}, (∀ x ∈ l, p x → q x) → ∀ {y}, y ∈ l → q y = true → p y = false → l.countP p < l.countP q
  | [], _, _, hy, _, _ => by cases hy
  | x :: l, hpq, y, hy, hq, hp => by
    simp only [List.countP_cons]
    have hm : l.countP p ≤ l.countP q := List.countP_mono_left fun z hz => hpq z (List.mem_cons_of_mem _ hz)
    rcases List.mem_cons.mp hy with rfl | hy
    · simp only [hq, hp, Bool.false_eq_true, ↓reduceIte]; omega
    · have := countP_lt (fun z hz => hpq z (List.mem_cons_of_mem _ hz)) hy hq hp
      have hx : (if p x = true then 1 else 0) ≤ (if q x = true then 1 else 0) := by
        cases hpx : p x
        · simp
        · simp [hpq x List.mem_cons_self hpx]
      omega

/-- **`sort4_stable` sorts**, by the elements' ranks: how many of the four are less. -/
theorem sort4M_sorted {lt : α → α → Bool} {Le : α → α → Prop} (h : LtOf lt Le) (v0 v1 v2 v3 : α) :
    (sort4M lt v0 v1 v2 v3).Pairwise Le := by
  let f : Fin 4 → α := fun i => [v0, v1, v2, v3].getD i.val v0
  let ρ : Fin 4 → Nat := fun i => (List.finRange 4).countP fun j => lt (f j) (f i)
  have hA : ∀ i j, lt (f i) (f j) = true → ρ i < ρ j := fun i j e =>
    countP_lt (fun k _ hk => h.lt_trans_le hk (h.le_of_lt e)) (List.mem_finRange i) e (h.lt_irrefl _)
  have hB : ∀ i j, lt (f i) (f j) = false → ρ j ≤ ρ i := fun i j e =>
    List.countP_mono_left fun k _ hk => h.lt_trans_le hk (h.le_of_not_lt e)
  have hlt : (fun i j => lt (f i) (f j)) = fun i j => decide (ρ i < ρ j) := by
    funext i j
    cases e : lt (f i) (f j)
    · exact (decide_eq_false (Nat.not_lt.mpr (hB i j e))).symm
    · exact (decide_eq_true (hA i j e)).symm
  have hR : ∀ i : Fin 4, [ρ 0, ρ 1, ρ 2, ρ 3].getD i.val 0 = ρ i := fun i => by
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩ <;> first | rfl | omega
  have h5 : ∀ i, ρ i < 5 := fun i => Nat.lt_of_le_of_lt (List.countP_le_length) (by simp)
  have hok := sort4_ranks _ (h5 0) _ (h5 1) _ (h5 2) _ (h5 3)
  unfold Sort4Ok at hok
  simp only [hR] at hok
  have e : sort4M lt v0 v1 v2 v3 = sort4M lt (f 0) (f 1) (f 2) (f 3) := rfl
  rw [e, sort4M_map, hlt, List.pairwise_map]
  refine hok.imp fun {i j} hij => h.le_of_not_lt ?_
  cases e : lt (f j) (f i)
  · rfl
  · exact absurd (hA j i e) (by omega)

/-! ## The merge of two sorted runs -/

variable [Inhabited α]

/-- The comparisons of the runs `l`, `r`: `lt r[j] l[i]`. -/
def cmpOf (lt : α → α → Bool) (l r : List α) (i j : Nat) : Bool := lt (r.getD j default) (l.getD i default)

/-- A tag's element. -/
def Tag.get (l r : List α) : Tag → α
  | .l i => l.getD i default
  | .r j => r.getD j default

/-- **`bidirectional_merge`** of the runs `l` and `r` of 4: the 8 elements it writes. -/
def mergeM (lt : α → α → Bool) (l r : List α) : List α := (mTags (cmpOf lt l r)).map (Tag.get l r)

theorem le_of_pairwise {Le : α → α → Prop} {l : List α} (hl : l.Pairwise Le) {i j : Nat} (hij : i < j)
    (hj : j < l.length) : Le (l.getD i default) (l.getD j default) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  exact List.pairwise_iff_getElem.mp hl i j (by omega) hj hij

/-- **On two sorted runs of 4, the merge is ok**: the comparisons are a staircase. -/
theorem mergeOk_of_sorted {lt : α → α → Bool} {Le : α → α → Prop} (h : LtOf lt Le) {l r : List α}
    (hl : l.Pairwise Le) (hr : r.Pairwise Le) (hl4 : l.length = 4) (hr4 : r.length = 4) :
    MergeOk (cmpOf lt l r) := by
  let c := cmpOf lt l r
  -- down a column, `l[i]` grows; along a row, `r[j]` grows
  have hi : ∀ i j, i + 1 < 4 → c i j = true → c (i + 1) j = true := fun i j hi e =>
    h.lt_trans_le e (le_of_pairwise hl (by omega) (by omega))
  have hj : ∀ i j, j + 1 < 4 → c i (j + 1) = true → c i j = true := fun i j hj e =>
    h.le_trans_lt (le_of_pairwise hr (by omega) (by omega)) e
  let t := fun j => thr (c 0 j) (c 1 j) (c 2 j) (c 3 j)
  have hcol : ∀ j, c 0 j = decide (t j ≤ 0) ∧ c 1 j = decide (t j ≤ 1) ∧ c 2 j = decide (t j ≤ 2) ∧
      c 3 j = decide (t j ≤ 3) := fun j =>
    thr_eq _ _ _ _ (hi 0 j (by omega)) (hi 1 j (by omega)) (hi 2 j (by omega))
  have hmono : ∀ j, j + 1 < 4 → t j ≤ t (j + 1) := fun j hj' =>
    thr_mono _ _ _ _ _ _ _ _ (hj 0 j hj') (hj 1 j hj') (hj 2 j hj') (hj 3 j hj')
  refine mergeOk_congr (cmp' := stair (t 0) (t 1) (t 2) (t 3)) (fun i hi4 j hj4 => ?_)
    (stair_ok _ (thr_lt ..) _ (thr_lt ..) _ (thr_lt ..) _ (thr_lt ..) (hmono 0 (by omega)) (hmono 1 (by omega))
      (hmono 2 (by omega)))
  have e : stair (t 0) (t 1) (t 2) (t 3) i j = decide (t j ≤ i) := by
    unfold stair
    match j, hj4 with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  rw [e]
  match i, hi4 with
  | 0, _ => exact (hcol j).1
  | 1, _ => exact (hcol j).2.1
  | 2, _ => exact (hcol j).2.2.1
  | 3, _ => exact (hcol j).2.2.2

/-- **The merge of two sorted runs of 4** is a permutation of them, sorted, its ends meeting. -/
theorem merge_sorted {lt : α → α → Bool} {Le : α → α → Prop} (h : LtOf lt Le) {l r : List α}
    (hl : l.Pairwise Le) (hr : r.Pairwise Le) (hl4 : l.length = 4) (hr4 : r.length = 4) :
    (mergeM lt l r).Perm (l ++ r) ∧ (mergeM lt l r).Pairwise Le ∧ Met (cmpOf lt l r) := by
  obtain ⟨hp, hs, hm⟩ := mergeOk_of_sorted h hl hr hl4 hr4
  have ha : allTags.map (Tag.get l r) = l ++ r := by
    match l, r, hl4, hr4 with
    | [_, _, _, _], [_, _, _, _], _, _ => rfl
  refine ⟨ha ▸ hp.map _, List.pairwise_map.mpr (hs.imp_of_mem fun {x y} hx hy hxy => ?_), hm⟩
  have hx' := hp.subset hx
  have hy' := hp.subset hy
  simp only [allTags, List.mem_cons, List.not_mem_nil, or_false] at hx' hy'
  rcases hx' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [TagOk, Tag.get] at hxy ⊢ <;>
    first
    | omega
    | exact le_of_pairwise hl (by omega) (by omega)
    | exact le_of_pairwise hr (by omega) (by omega)
    | exact h.le_of_not_lt hxy
    | exact h.le_of_lt hxy

/-! ## `sort8_stable` -/

/-- The two `sort4_stable`s' runs. -/
def sort8Runs (lt : α → α → Bool) (v : List α) : List α × List α :=
  (sort4M lt (v.getD 0 default) (v.getD 1 default) (v.getD 2 default) (v.getD 3 default),
    sort4M lt (v.getD 4 default) (v.getD 5 default) (v.getD 6 default) (v.getD 7 default))

/-- **`sort8_stable`**: the merge of the two runs. -/
def sort8M (lt : α → α → Bool) (v : List α) : List α := mergeM lt (sort8Runs lt v).1 (sort8Runs lt v).2

omit [Inhabited α] in
theorem sort4M_length (lt : α → α → Bool) (v0 v1 v2 v3 : α) : (sort4M lt v0 v1 v2 v3).length = 4 :=
  (sort4Sel_perm ..).length_eq

/-- **`sort8_stable` sorts**: a permutation of the 8, sorted, its merge's ends meeting. -/
theorem sort8_sorted {lt : α → α → Bool} {Le : α → α → Prop} (h : LtOf lt Le) {v : List α} (hv : v.length = 8) :
    (sort8M lt v).Perm v ∧ (sort8M lt v).Pairwise Le ∧ Met (cmpOf lt (sort8Runs lt v).1 (sort8Runs lt v).2) := by
  obtain ⟨hp, hs, hm⟩ := merge_sorted h (sort4M_sorted h ..) (sort4M_sorted h ..) (sort4M_length ..)
    (sort4M_length ..)
  refine ⟨hp.trans ?_, hs, hm⟩
  match v, hv with
  | [_, _, _, _, _, _, _, _], _ =>
    exact ((sort4Sel_perm ..).append (sort4Sel_perm ..))

end ProverAsm.Bus.X64.Sort.Sort8K

end

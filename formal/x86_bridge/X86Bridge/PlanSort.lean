module

public import X86Bridge.PlanCmp

/-!
# `sort::order_by_key`: the x86 model's merge sort is `formal/`'s `mergeSort`

The x86 model's `CovModel.orderByKey` (the Rust's bottom-up merge sort, the left run taking ties) sorts `0..n` by
`cmpI k` (`orderByKey_pairwise`): after a pass at width `w` every block of `w` positions holds its own indices, sorted
(`Inv`, `pass_inv`), as a merge of two such runs is `List.merge` (`merge_eq`), on which `lexLe` is `cmpI` (the left
run's indices below the right's). Both it and `formal/`'s `(range n).mergeSort (cmpI k)` permute `range n`, so they are
equal (`orderByKey_eq`).
-/

@[expose] public section

namespace X86Bridge.Plan

open X86.Pilot.CovModel (seg seg_self seg_cons merge_succ merge_length passAux passAux_step pass pass_length
  sortAux orderByKey orderByKey_perm lexLe)

theorem lmerge_nil {le : ℕ → ℕ → Bool} (xs : List ℕ) : List.merge xs [] le = xs := List.merge_right xs

/-- **The x86 merge of two runs** is `List.merge` of them. -/
theorem merge_eq (le : ℕ → ℕ → Bool) (ord : List ℕ) (mid hi : ℕ) (hhi : hi ≤ ord.length) :
    ∀ s i j, i ≤ mid → mid ≤ j → j ≤ hi → s = (mid - i) + (hi - j) →
      X86.Pilot.CovModel.merge le ord mid hi s i j = List.merge (seg ord i mid) (seg ord j hi) le
  | 0, i, j, h1, h2, h3, hs => by
    rw [show i = mid by omega, show j = hi by omega, seg_self, seg_self, List.nil_merge]
    rfl
  | s + 1, i, j, h1, h2, h3, hs => by
    rw [merge_succ]
    by_cases hj : j = hi
    · have hi' : i < mid := by omega
      rw [ite_eq_left (Or.inl hj), merge_eq le ord mid hi hhi s (i + 1) j hi' h2 h3 (by omega),
        seg_cons hi' (by omega), hj, seg_self, lmerge_nil, lmerge_nil]
    · have hj' : j < hi := by omega
      by_cases hm : i < mid
      · by_cases hl : le (ord.getD i 0) (ord.getD j 0) = true
        · rw [ite_eq_left (Or.inr ⟨hm, hl⟩), merge_eq le ord mid hi hhi s (i + 1) j hm h2 h3 (by omega),
            seg_cons hm (by omega), seg_cons hj' hhi, List.cons_merge_cons, ite_eq_left hl]
        · rw [ite_eq_right (by tauto), merge_eq le ord mid hi hhi s i (j + 1) h1 (by omega) hj' (by omega),
            seg_cons hm (by omega), seg_cons hj' hhi, List.cons_merge_cons, ite_eq_right hl]
      · have him : i = mid := by omega
        subst him
        rw [ite_eq_right (by tauto), merge_eq le ord i hi hhi s i (j + 1) h1 (by omega) hj' (by omega),
          seg_self, seg_cons hj' hhi, List.nil_merge, List.nil_merge]

theorem lmerge_congr {f g : ℕ → ℕ → Bool} : ∀ (n : ℕ) (xs ys : List ℕ), xs.length + ys.length ≤ n →
    (∀ a ∈ xs, ∀ b ∈ ys, f a b = g a b) → List.merge xs ys f = List.merge xs ys g
  | _, [], ys, _, _ => by rw [List.nil_merge, List.nil_merge]
  | _, _ :: _, [], _, _ => by rw [lmerge_nil, lmerge_nil]
  | 0, _ :: _, _ :: _, hn, _ => by simp at hn
  | n + 1, x :: xs, y :: ys, hn, h => by
    rw [List.cons_merge_cons, List.cons_merge_cons, h x (by simp) y (by simp)]
    split
    · rw [lmerge_congr n xs (y :: ys) (by simp at hn ⊢; omega) (fun a ha b hb => h a (by simp [ha]) b hb)]
    · rw [lmerge_congr n (x :: xs) ys (by simp at hn ⊢; omega) (fun a ha b hb => h a ha b (by simp [hb]))]

/-! ## The passes -/

section
variable (k : ℕ → List UInt8)

/-- The comparison the x86 sort runs. -/
def le86 (a b : ℕ) : Bool := lexLe (k a) (k b)

/-- **After a pass at width `w`**: every block of `w` positions holds indices of its own positions, sorted. -/
def Inv (ord : List ℕ) (n w : ℕ) : Prop :=
  ord.length = n ∧ ∀ t, (seg ord (t * w) (min ((t + 1) * w) n)).Pairwise (fun a b => cmpI k a b = true) ∧
    ∀ x ∈ seg ord (t * w) (min ((t + 1) * w) n), t * w ≤ x ∧ x < min ((t + 1) * w) n

theorem seg_nil {ord : List ℕ} {a b : ℕ} (h : ord.length ≤ a) : seg ord a b = [] := by
  simp [seg, List.drop_eq_nil_of_le h]

theorem pass_drop {ord : List ℕ} {n w : ℕ} (hw : 0 < w) (hn : ord.length = n) :
    ∀ t, t * (2 * w) ≤ n → (pass (le86 k) ord n w).drop (t * (2 * w)) = passAux (le86 k) ord n w n (t * (2 * w))
  | 0, _ => by rw [Nat.zero_mul, List.drop_zero]; rfl
  | t + 1, ht => by
    rw [Nat.succ_mul] at ht ⊢
    have ih := pass_drop hw hn t (by omega)
    generalize t * (2 * w) = lo at ht ih ⊢
    rw [← List.drop_drop, ih, passAux_step _ _ _ _ hw (by omega)]
    apply List.drop_left'
    rw [merge_length]
    omega

/-- **One pass doubles the sorted blocks.** -/
theorem pass_inv {ord : List ℕ} {n w : ℕ} (hw : 0 < w) (h : Inv k ord n w) :
    Inv k (pass (le86 k) ord n w) n (2 * w) := by
  obtain ⟨hn, hb⟩ := h
  refine ⟨pass_length _ _ _ _ hw hn, fun t => ?_⟩
  have hlen := pass_length (le86 k) ord n w hw hn
  rw [show (t + 1) * (2 * w) = t * (2 * w) + 2 * w by rw [Nat.succ_mul]]
  by_cases hlo : t * (2 * w) < n
  · have hd := pass_drop k hw hn t (by omega)
    have e1 : (2 * t) * w = t * (2 * w) := by rw [Nat.mul_assoc, Nat.mul_left_comm]
    have e2 : (2 * t + 1) * w = t * (2 * w) + w := by rw [Nat.succ_mul, e1]
    have e3 : (2 * t + 1 + 1) * w = t * (2 * w) + 2 * w := by rw [Nat.succ_mul, e2]; omega
    obtain ⟨pL, bL⟩ := hb (2 * t)
    obtain ⟨pR, bR⟩ := hb (2 * t + 1)
    rw [e2] at pL bL
    rw [e1] at pL bL
    rw [e2, e3] at pR bR
    generalize t * (2 * w) = lo at hd hlo pL bL pR bR ⊢
    have hseg : seg (pass (le86 k) ord n w) lo (min (lo + 2 * w) n) =
        List.merge (seg ord lo (min (lo + w) n)) (seg ord (min (lo + w) n) (min (lo + 2 * w) n)) (le86 k) := by
      unfold seg
      rw [hd, passAux_step _ _ _ _ hw hlo, List.take_left' (by rw [merge_length])]
      unfold X86.Pilot.CovModel.block
      rw [merge_eq _ _ _ _ (by omega) _ _ _ (by omega) (Nat.le_refl _) (by omega) (by omega)]
      rfl
    -- The right run: block `2 t + 1`'s, or empty past `n`.
    have hR : seg ord (min (lo + w) n) (min (lo + 2 * w) n) = seg ord (lo + w) (min (lo + 2 * w) n) ∨
        seg ord (min (lo + w) n) (min (lo + 2 * w) n) = [] := by
      by_cases hw' : lo + w ≤ n
      · exact .inl (by rw [Nat.min_eq_left hw'])
      · exact .inr (by rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), seg_self])
    have pR' : (seg ord (min (lo + w) n) (min (lo + 2 * w) n)).Pairwise (fun a b => cmpI k a b = true) := by
      rcases hR with e | e <;> rw [e]
      · exact pR
      · exact List.Pairwise.nil
    have bR' : ∀ x ∈ seg ord (min (lo + w) n) (min (lo + 2 * w) n), min (lo + w) n ≤ x ∧
        x < min (lo + 2 * w) n := by
      rcases hR with e | e <;> rw [e]
      · intro x hx
        have := bR x hx
        omega
      · intro x hx
        cases hx
    rw [hseg, lmerge_congr _ _ _ (Nat.le_refl _) (g := cmpI k) (fun a ha b hb => by
      unfold le86
      exact le_eq_cmpI k (by have := bL a ha; have := bR' b hb; omega))]
    refine ⟨List.pairwise_merge (cmpI_trans k) (cmpI_total k) _ _ pL pR', fun x hx => ?_⟩
    rcases List.mem_merge.mp hx with hx | hx
    · have := bL x hx
      omega
    · have := bR' x hx
      omega
  · rw [seg_nil (by omega)]
    exact ⟨List.Pairwise.nil, fun x hx => by cases hx⟩

theorem sortAux_pairwise (n : ℕ) : ∀ f w ord, 0 < w → Inv k ord n w → n ≤ w * 2 ^ f →
    (sortAux (le86 k) n f w ord).Pairwise (fun a b => cmpI k a b = true)
  | f, w, ord, hw, h, hf => by
    by_cases hwn : w < n
    · cases f with
      | zero => simp at hf; omega
      | succ f =>
        rw [X86.Pilot.CovModel.sortAux_step _ _ _ _ _ hwn]
        exact sortAux_pairwise n f (2 * w) _ (by omega) (pass_inv k hw h)
          (by rw [Nat.pow_succ, Nat.mul_comm (2 ^ f) 2] at hf; rw [Nat.mul_comm 2 w, Nat.mul_assoc]; exact hf)
    · rw [X86.Pilot.CovModel.sortAux_stop _ _ _ _ _ (by omega)]
      have h0 := (h.2 0).1
      rw [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.min_eq_right (by omega)] at h0
      unfold seg at h0
      rwa [List.drop_zero, Nat.sub_zero, List.take_of_length_le (by rw [h.1])] at h0

theorem range_inv (n : ℕ) : Inv k (List.range n) n 1 := by
  refine ⟨List.length_range, fun t => ?_⟩
  simp only [Nat.mul_one]
  by_cases ht : t < n
  · rw [Nat.min_eq_left ht, seg_cons (by omega) (by simp; omega), seg_self]
    simp [List.getD_eq_getElem?_getD, ht]
  · rw [seg_nil (by simp; omega)]
    exact ⟨List.Pairwise.nil, fun x hx => by cases hx⟩

/-- **The x86 sort sorts by `cmpI`.** -/
theorem orderByKey_pairwise (n : ℕ) : (orderByKey (le86 k) n).Pairwise (fun a b => cmpI k a b = true) :=
  sortAux_pairwise k n n 1 _ (by omega) (range_inv k n) (by rw [Nat.one_mul]; exact Nat.lt_two_pow_self.le)

/-- **The x86 sort is `formal/`'s `mergeSort`** of `range n` by `cmpI`. -/
theorem orderByKey_eq (n : ℕ) : orderByKey (le86 k) n = (List.range n).mergeSort (cmpI k) :=
  List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => cmpI_antisymm k a b h1 h2) (orderByKey_pairwise k n)
    (List.pairwise_mergeSort (cmpI_trans k) (cmpI_total k) _)
    ((orderByKey_perm _ n).trans (List.mergeSort_perm _ _).symm)

end

end X86Bridge.Plan

end

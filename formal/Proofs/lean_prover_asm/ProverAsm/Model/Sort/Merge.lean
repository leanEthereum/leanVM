module

/-!
# `bidirectional_merge`, on lists

`core::slice::sort::shared::smallsort::bidirectional_merge` merges two sorted runs `l` and `r` from both ends at once.
`M = l.merge r le` is the stable merge (`le` total and transitive): from the front, `M.drop i` is the merge of what is
left of the runs (`merge_front`: the left run's next unless `le` says otherwise); from the back, `M.take j` is the merge
of what is left of them (`merge_back`: the left run's last unless it is `le` the right one's). Neither needs `le`
antisymmetric.

The two ends meet where the left run's counts agree (`count_take`, `count_drop`): over tags, the left run's below `h`
and the right run's from `h`, the count below `h` of a merge of parts of the runs is the left part's length.
-/

@[expose] public section

namespace ProverAsm.Model.Sort

variable {α : Type} {le : α → α → Bool}

/-- `M.drop i`, an element and the rest. -/
theorem drop_eq_cons {M rest : List α} {i : Nat} {z : α} (h : M.drop i = z :: rest) :
    ∃ hi : i < M.length, M[i] = z ∧ M.drop (i + 1) = rest := by
  have hi : i < M.length := Nat.lt_of_not_le fun hn => by
    rw [List.drop_eq_nil_of_le hn] at h
    cases h
  rw [List.drop_eq_getElem_cons hi] at h
  obtain ⟨h1, h2⟩ := List.cons.inj h
  exact ⟨hi, h1, h2⟩

/-- `M.take j`, the rest and an element. -/
theorem take_eq_snoc {M X : List α} {j : Nat} {z : α} (hj : j ≤ M.length) (h : M.take j = X ++ [z]) :
    ∃ hj' : j - 1 < M.length, M[j - 1] = z ∧ M.take (j - 1) = X := by
  have hl := congrArg List.length h
  simp only [List.length_take, List.length_append, List.length_singleton] at hl
  have hj' : j - 1 < M.length := by omega
  rw [show j = j - 1 + 1 by omega, List.take_succ_eq_append_getElem hj'] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp only [List.length_take]; omega)
  exact ⟨hj', (List.cons.inj h2).1, h1⟩

/-- **One step from the front**: `l[a]` if `le l[a] r[b]`, else `r[b]`. -/
theorem merge_front {l r M : List α} {i a b : Nat} (hM : M.drop i = (l.drop a).merge (r.drop b) le)
    (ha : a < l.length) (hb : b < r.length) :
    ∃ _ : i < M.length, M[i] = (if le l[a] r[b] then l[a] else r[b]) ∧
      M.drop (i + 1) = (l.drop (if le l[a] r[b] then a + 1 else a)).merge
        (r.drop (if le l[a] r[b] then b else b + 1)) le := by
  rw [List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb, List.cons_merge_cons] at hM
  cases hc : le l[a] r[b]
  · rw [hc] at hM
    simpa only [Bool.false_eq_true, ↓reduceIte, ← List.drop_eq_getElem_cons ha] using drop_eq_cons hM
  · rw [hc] at hM
    simpa only [↓reduceIte, ← List.drop_eq_getElem_cons hb] using drop_eq_cons hM

/-- **The front's next element** when one run is spent: the other's. -/
theorem merge_front_left {l r M : List α} {i a b : Nat} (hM : M.drop i = (l.drop a).merge (r.drop b) le)
    (ha : a < l.length) (hb : r.length ≤ b) :
    ∃ _ : i < M.length, M[i] = l[a] ∧ M.drop (i + 1) = (l.drop (a + 1)).merge (r.drop b) le := by
  rw [List.drop_eq_nil_of_le hb, List.merge_right, List.drop_eq_getElem_cons ha] at hM
  obtain ⟨hi, h1, h2⟩ := drop_eq_cons hM
  exact ⟨hi, h1, by rw [h2, List.drop_eq_nil_of_le hb, List.merge_right]⟩

theorem merge_front_right {l r M : List α} {i a b : Nat} (hM : M.drop i = (l.drop a).merge (r.drop b) le)
    (ha : l.length ≤ a) (hb : b < r.length) :
    ∃ _ : i < M.length, M[i] = r[b] ∧ M.drop (i + 1) = (l.drop a).merge (r.drop (b + 1)) le := by
  rw [List.drop_eq_nil_of_le ha, List.nil_merge, List.drop_eq_getElem_cons hb] at hM
  obtain ⟨hi, h1, h2⟩ := drop_eq_cons hM
  exact ⟨hi, h1, by rw [h2, List.drop_eq_nil_of_le ha, List.nil_merge]⟩

/-- An element above every one of `L` comes last. -/
theorem merge_snoc_right {y : α} : ∀ {L R : List α}, (∀ a ∈ L, le a y) →
    L.merge (R ++ [y]) le = L.merge R le ++ [y]
  | [], R, _ => by simp
  | a :: L, [], h => by
    have ih : L.merge [y] le = L ++ [y] := by
      rw [show [y] = [] ++ [y] from rfl, merge_snoc_right fun c hc => h c (List.mem_cons_of_mem _ hc)]; simp
    simp only [List.nil_append, List.merge_right, List.cons_merge_cons, h a List.mem_cons_self, ↓reduceIte, ih,
      List.cons_append]
  | a :: L, b :: R, h => by
    rw [List.cons_append, List.cons_merge_cons, List.cons_merge_cons]
    split
    · rw [← List.cons_append, merge_snoc_right (L := L) (R := b :: R) fun c hc => h c (List.mem_cons_of_mem _ hc),
        List.cons_append]
    · rw [merge_snoc_right (L := a :: L) (R := R) h, List.cons_append]

/-- An element not `le` any of `R` comes last. -/
theorem merge_snoc_left {x : α} : ∀ {L R : List α}, (∀ b ∈ R, le x b = false) →
    (L ++ [x]).merge R le = L.merge R le ++ [x]
  | L, [], _ => by simp
  | [], b :: R, h => by
    have ih : [x].merge R le = R ++ [x] := by
      rw [show [x] = [] ++ [x] from rfl, merge_snoc_left fun c hc => h c (List.mem_cons_of_mem _ hc)]; simp
    simp only [List.nil_append, List.nil_merge, List.cons_merge_cons, h b List.mem_cons_self,
      Bool.false_eq_true, ↓reduceIte, ih, List.cons_append]
  | a :: L, b :: R, h => by
    rw [List.cons_append, List.cons_merge_cons, List.cons_merge_cons]
    split
    · rw [merge_snoc_left (L := L) (R := b :: R) h, List.cons_append]
    · rw [← List.cons_append, merge_snoc_left (L := a :: L) (R := R) fun c hc => h c (List.mem_cons_of_mem _ hc),
        List.cons_append]

/-- **One step from the back**: `r[b - 1]` if `le l[a - 1] r[b - 1]`, else `l[a - 1]`; `le` transitive and total, the
runs sorted. -/
theorem merge_back (trans : ∀ x y z, le x y → le y z → le x z) (total : ∀ x y, le x y || le y x)
    {l r M : List α} {j a b : Nat} (hl : l.Pairwise (le · ·)) (hr : r.Pairwise (le · ·)) (hj : j ≤ M.length)
    (hM : M.take j = (l.take a).merge (r.take b) le) (ha : 0 < a) (ha' : a ≤ l.length) (hb : 0 < b)
    (hb' : b ≤ r.length) :
    ∃ hj' : j - 1 < M.length,
      M[j - 1] = (if le l[a - 1] r[b - 1] then r[b - 1] else l[a - 1]) ∧
      M.take (j - 1) = (l.take (if le l[a - 1] r[b - 1] then a else a - 1)).merge
        (r.take (if le l[a - 1] r[b - 1] then b - 1 else b)) le := by
  have ea : l.take a = l.take (a - 1) ++ [l[a - 1]] := by
    rw [← List.take_succ_eq_append_getElem (by omega), Nat.sub_add_cancel ha]
  have eb : r.take b = r.take (b - 1) ++ [r[b - 1]] := by
    rw [← List.take_succ_eq_append_getElem (by omega), Nat.sub_add_cancel hb]
  have hla : (l.take (a - 1) ++ [l[a - 1]]).Pairwise (le · ·) := ea ▸ hl.sublist (List.take_sublist _ _)
  have hrb : (r.take (b - 1) ++ [r[b - 1]]).Pairwise (le · ·) := eb ▸ hr.sublist (List.take_sublist _ _)
  cases hc : le l[a - 1] r[b - 1]
  · -- `r[b - 1]` below `l[a - 1]`: `l[a - 1]` last
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ea, merge_snoc_left fun c hc' => ?_] at hM
    · exact take_eq_snoc hj hM
    · rw [eb] at hc'
      have hcy : le c r[b - 1] = true := by
        rcases List.mem_append.mp hc' with h | h
        · exact (List.pairwise_append.mp hrb).2.2 c h _ (List.mem_singleton_self _)
        · rw [List.mem_singleton.mp h]
          simpa using total r[b - 1] r[b - 1]
      cases e : le l[a - 1] c
      · rfl
      · rw [trans _ _ _ e hcy] at hc; cases hc
  · simp only [↓reduceIte]
    rw [eb, merge_snoc_right fun c hc' => ?_] at hM
    · exact take_eq_snoc hj hM
    · rw [ea] at hc'
      rcases List.mem_append.mp hc' with h | h
      · exact trans _ _ _ ((List.pairwise_append.mp hla).2.2 c h _ (List.mem_singleton_self _)) hc
      · rw [List.mem_singleton.mp h]; exact hc

/-! ## Where the ends meet -/

/-- Over tags, the left run's below `h`: the count below `h` of a merge of parts of the runs is the left part's
length. -/
theorem count_merge {le' : Nat → Nat → Bool} {h : Nat} {l r : List Nat} (hl : ∀ x ∈ l, x < h) (hr : ∀ x ∈ r, h ≤ x) :
    (l.merge r le').countP (fun x => decide (x < h)) = l.length := by
  rw [(List.merge_perm_append le').countP_eq, List.countP_append,
    List.countP_eq_length.mpr fun x hx => decide_eq_true (hl x hx),
    List.countP_eq_zero.mpr fun x hx h' => by have := hr x hx; simp only [decide_eq_true_eq] at h'; omega,
    Nat.add_zero]

end ProverAsm.Model.Sort

end

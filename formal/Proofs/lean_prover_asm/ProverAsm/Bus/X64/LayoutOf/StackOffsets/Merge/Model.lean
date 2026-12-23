module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.SortSpecs
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.Model

/-!
# `bidirectional_merge`'s model

`M`, the merge of the sorted runs `l` and `r`, is built from both ends at once. From the front,
`M.drop i` is the merge of what is left of `l` and `r` (`front_step`, `front_next`); from the back,
`M.take j` is the merge of what is left of them (`back_step`). The two ends meet where the runs'
counts agree (`meet`): there `l ++ r` has no repeated word, so each of `M`'s words comes from one
run.

`is_less(y, x)` is `x` not before `y` (`isLess_eq`): the front takes the right word when it is less,
the back takes the left one.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge

open Sort4 (isLess)

@[expose] public section

variable (sizes : List Nat)

/-- `is_less(y, x)` is `x` not before `y`. -/
theorem isLess_eq (x y : Nat) : isLess sizes y x = !keyLeB sizes x y := by
  unfold isLess keyLeB
  rw [← decide_not]
  exact decide_eq_decide.mpr (by unfold KeyLe; omega)

/-- `M.drop i`, a word and the rest. -/
theorem drop_cons {M rest : List Nat} {i z : Nat} (h : M.drop i = z :: rest) :
    ∃ hi : i < M.length, M[i] = z ∧ M.drop (i + 1) = rest := by
  have hi : i < M.length := by
    by_contra hn
    rw [List.drop_eq_nil_of_le (by omega)] at h
    cases h
  rw [List.drop_eq_getElem_cons hi] at h
  obtain ⟨h1, h2⟩ := List.cons.inj h
  exact ⟨hi, h1, h2⟩

/-- `M.take j`, the rest and a word. -/
theorem take_snoc {M X : List Nat} {j z : Nat} (hj : j ≤ M.length) (h : M.take j = X ++ [z]) :
    ∃ hj' : j - 1 < M.length, M[j - 1] = z ∧ M.take (j - 1) = X := by
  have hl := congrArg List.length h
  simp only [List.length_take, List.length_append, List.length_singleton] at hl
  have hj' : j - 1 < M.length := by omega
  rw [show j = j - 1 + 1 by omega, List.take_succ_eq_append_getElem hj'] at h
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp only [List.length_take]; omega)
  exact ⟨hj', (List.cons.inj h2).1, h1⟩

/-- **One step of the front**: the word it takes, `r[b]` if `is_less(r[b], l[a])`, else `l[a]`. -/
theorem front_step {l r M : List Nat} {i a b : Nat}
    (hM : M.drop i = List.merge (l.drop a) (r.drop b) (keyLeB sizes)) (ha : a < l.length)
    (hb : b < r.length) :
    ∃ _ : i < M.length, M[i] = (if isLess sizes r[b] l[a] then r[b] else l[a]) ∧
      M.drop (i + 1) = List.merge (l.drop (if isLess sizes r[b] l[a] then a else a + 1))
        (r.drop (if isLess sizes r[b] l[a] then b + 1 else b)) (keyLeB sizes) := by
  rw [List.drop_eq_getElem_cons ha, List.drop_eq_getElem_cons hb, List.cons_merge_cons] at hM
  rw [isLess_eq]
  cases hc : keyLeB sizes l[a] r[b]
  · rw [hc] at hM
    simpa only [Bool.not_false, ↓reduceIte, ← List.drop_eq_getElem_cons ha] using drop_cons hM
  · rw [hc] at hM
    simpa only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ← List.drop_eq_getElem_cons hb]
      using drop_cons hM

/-- **The front's next word**, from `l` or from `r`. -/
theorem front_next {l r M : List Nat} {i a b : Nat}
    (hM : M.drop i = List.merge (l.drop a) (r.drop b) (keyLeB sizes)) (hi : i < M.length) :
    (∃ ha' : a < l.length, M[i] = l[a] ∧
      M.drop (i + 1) = List.merge (l.drop (a + 1)) (r.drop b) (keyLeB sizes)) ∨
    (∃ hb' : b < r.length, M[i] = r[b] ∧
      M.drop (i + 1) = List.merge (l.drop a) (r.drop (b + 1)) (keyLeB sizes)) := by
  rcases Nat.lt_or_ge a l.length with ha' | ha'
  · rcases Nat.lt_or_ge b r.length with hb' | hb'
    · obtain ⟨_, h1, h2⟩ := front_step sizes hM ha' hb'
      cases hc : isLess sizes r[b] l[a]
      · rw [hc] at h1 h2; exact .inl ⟨ha', h1, h2⟩
      · rw [hc] at h1 h2; exact .inr ⟨hb', h1, h2⟩
    · rw [List.drop_eq_nil_of_le hb', List.merge_right, List.drop_eq_getElem_cons ha'] at hM
      obtain ⟨_, h1, h2⟩ := drop_cons hM
      refine .inl ⟨ha', h1, ?_⟩
      rw [h2, List.drop_eq_nil_of_le hb', List.merge_right]
  · rcases Nat.lt_or_ge b r.length with hb' | hb'
    · rw [List.drop_eq_nil_of_le ha', List.nil_merge, List.drop_eq_getElem_cons hb'] at hM
      obtain ⟨_, h1, h2⟩ := drop_cons hM
      refine .inr ⟨hb', h1, ?_⟩
      rw [h2, List.drop_eq_nil_of_le ha', List.nil_merge]
    · rw [List.drop_eq_nil_of_le ha', List.drop_eq_nil_of_le hb', List.nil_merge] at hM
      have := congrArg List.length hM
      simp only [List.length_drop, List.length_nil] at this
      omega

/-- **The merge's last word**: `x` if `is_less(y, x)`, else `y`. -/
theorem merge_snoc {l r : List Nat} {x y : Nat} (hl : (l ++ [x]).Pairwise (KeyLe sizes))
    (hr : (r ++ [y]).Pairwise (KeyLe sizes)) :
    List.merge (l ++ [x]) (r ++ [y]) (keyLeB sizes) = if isLess sizes y x
      then List.merge l (r ++ [y]) (keyLeB sizes) ++ [x]
      else List.merge (l ++ [x]) r (keyLeB sizes) ++ [y] := by
  have hl' := (List.pairwise_append.mp hl).1
  have hr' := (List.pairwise_append.mp hr).1
  have hlx : ∀ a ∈ l, KeyLe sizes a x := fun a ha =>
    (List.pairwise_append.mp hl).2.2 a ha x (List.mem_singleton_self x)
  have hry : ∀ a ∈ r, KeyLe sizes a y := fun a ha =>
    (List.pairwise_append.mp hr).2.2 a ha y (List.mem_singleton_self y)
  rw [merge_eq_keySort sizes hl hr, isLess_eq]
  cases hc : keyLeB sizes x y
  · have hyx : KeyLe sizes y x := by
      have := keyLeB_total sizes x y
      rw [hc, Bool.false_or] at this
      exact of_decide_eq_true this
    simp only [Bool.not_false, ↓reduceIte]
    rw [merge_eq_keySort sizes hl' hr]
    refine (eq_keySort sizes ?_ ?_).symm
    · refine ((keySort_perm sizes _).append_right [x]).trans ?_
      have e1 : (l ++ (r ++ [y])) ++ [x] = l ++ ((r ++ [y]) ++ [x]) := List.append_assoc _ _ _
      have e2 : (l ++ [x]) ++ (r ++ [y]) = l ++ ([x] ++ (r ++ [y])) := List.append_assoc _ _ _
      rw [e1, e2]
      exact List.perm_append_comm.append_left l
    · refine List.pairwise_append.mpr ⟨keySort_sorted sizes _, List.pairwise_singleton _ _,
        fun a ha b hb => ?_⟩
      rw [List.mem_singleton.mp hb]
      rcases List.mem_append.mp ((keySort_perm sizes _).subset ha) with ha | ha
      · exact hlx a ha
      · rcases List.mem_append.mp ha with ha | ha
        · exact keyLe_trans sizes (hry a ha) hyx
        · rw [List.mem_singleton.mp ha]; exact hyx
  · have hxy : KeyLe sizes x y := of_decide_eq_true hc
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [merge_eq_keySort sizes hl hr']
    refine (eq_keySort sizes ?_ ?_).symm
    · exact ((keySort_perm sizes _).append_right [y]).trans (List.Perm.of_eq (List.append_assoc _ _ _))
    · refine List.pairwise_append.mpr ⟨keySort_sorted sizes _, List.pairwise_singleton _ _,
        fun a ha b hb => ?_⟩
      rw [List.mem_singleton.mp hb]
      rcases List.mem_append.mp ((keySort_perm sizes _).subset ha) with ha | ha
      · rcases List.mem_append.mp ha with ha | ha
        · exact keyLe_trans sizes (hlx a ha) hxy
        · rw [List.mem_singleton.mp ha]; exact hxy
      · exact hry a ha

/-- **One step of the back**: the word it takes, `l[a - 1]` if `is_less(r[b - 1], l[a - 1])`, else
`r[b - 1]`. -/
theorem back_step {l r M : List Nat} {j a b : Nat} (hl : l.Pairwise (KeyLe sizes))
    (hr : r.Pairwise (KeyLe sizes)) (hj : j ≤ M.length)
    (hM : M.take j = List.merge (l.take a) (r.take b) (keyLeB sizes)) (ha : 0 < a)
    (ha' : a ≤ l.length) (hb : 0 < b) (hb' : b ≤ r.length) :
    ∃ hj' : j - 1 < M.length,
      M[j - 1] = (if isLess sizes r[b - 1] l[a - 1] then l[a - 1] else r[b - 1]) ∧
      M.take (j - 1) = List.merge (l.take (if isLess sizes r[b - 1] l[a - 1] then a - 1 else a))
        (r.take (if isLess sizes r[b - 1] l[a - 1] then b else b - 1)) (keyLeB sizes) := by
  have ea : l.take a = l.take (a - 1) ++ [l[a - 1]] := by
    rw [← List.take_succ_eq_append_getElem (by omega), Nat.sub_add_cancel ha]
  have eb : r.take b = r.take (b - 1) ++ [r[b - 1]] := by
    rw [← List.take_succ_eq_append_getElem (by omega), Nat.sub_add_cancel hb]
  have hla : (l.take a).Pairwise (KeyLe sizes) := hl.sublist (List.take_sublist _ _)
  have hrb : (r.take b).Pairwise (KeyLe sizes) := hr.sublist (List.take_sublist _ _)
  rw [ea, eb] at hM
  rw [ea] at hla
  rw [eb] at hrb
  rw [merge_snoc sizes hla hrb] at hM
  cases hc : isLess sizes r[b - 1] l[a - 1]
  · rw [hc] at hM
    simp only [Bool.false_eq_true, ↓reduceIte] at hM ⊢
    rw [← ea] at hM
    exact take_snoc hj hM
  · rw [hc] at hM
    simp only [↓reduceIte] at hM ⊢
    rw [← eb] at hM
    exact take_snoc hj hM

/-- **The two ends meet**: where `M.take j` is the merge of `l.take a'` and `r.take b'` and
`M.drop j` that of `l.drop a` and `r.drop b`, `a = a'` and `b = b'`, `l ++ r` having no repeated
word. -/
theorem meet {l r M : List Nat} (hp : M.Perm (l ++ r)) (hnd : (l ++ r).Nodup) {j a b a' b' : Nat}
    (hT : M.take j = List.merge (l.take a') (r.take b') (keyLeB sizes))
    (hD : M.drop j = List.merge (l.drop a) (r.drop b) (keyLeB sizes))
    (ha : a ≤ l.length) (ha' : a' ≤ l.length) (hb : b ≤ r.length) (hb' : b' ≤ r.length) :
    a = a' ∧ b = b' := by
  have hdis := List.disjoint_of_nodup_append hnd
  have hP : (l.take a' ++ r.take b' ++ (l.drop a ++ r.drop b)).Perm (l ++ r) := by
    refine List.Perm.trans ?_ hp
    rw [← List.take_append_drop j M, hT, hD]
    exact (List.merge_perm_append _).symm.append (List.merge_perm_append _).symm
  have hl := hP.countP_eq (fun x => decide (x ∈ l))
  have hr := hP.countP_eq (fun x => decide (x ∈ r))
  have inL : ∀ s, s.Sublist l → List.countP (fun x => decide (x ∈ l)) s = s.length := fun s hs =>
    List.countP_eq_length.mpr fun x hx => decide_eq_true (hs.subset hx)
  have inR : ∀ s, s.Sublist r → List.countP (fun x => decide (x ∈ r)) s = s.length := fun s hs =>
    List.countP_eq_length.mpr fun x hx => decide_eq_true (hs.subset hx)
  have outL : ∀ s, s.Sublist r → List.countP (fun x => decide (x ∈ l)) s = 0 := fun s hs =>
    List.countP_eq_zero.mpr fun x hx h => hdis (of_decide_eq_true h) (hs.subset hx)
  have outR : ∀ s, s.Sublist l → List.countP (fun x => decide (x ∈ r)) s = 0 := fun s hs =>
    List.countP_eq_zero.mpr fun x hx h => hdis (hs.subset hx) (of_decide_eq_true h)
  simp only [List.countP_append] at hl hr
  rw [inL _ (List.take_sublist _ _), outL _ (List.take_sublist _ _), inL _ (List.drop_sublist _ _),
    outL _ (List.drop_sublist _ _), inL _ (List.Sublist.refl l), outL _ (List.Sublist.refl r),
    List.length_take, List.length_drop] at hl
  rw [outR _ (List.take_sublist _ _), inR _ (List.take_sublist _ _), outR _ (List.drop_sublist _ _),
    inR _ (List.drop_sublist _ _), outR _ (List.Sublist.refl l), inR _ (List.Sublist.refl r),
    List.length_take, List.length_drop] at hr
  omega

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge

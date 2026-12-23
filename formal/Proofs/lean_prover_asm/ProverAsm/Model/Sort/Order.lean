module

/-!
# The sorts' orders, on lists

What the prover's slice sorts' contracts (`Contract.Sort`) and their proofs share about orders:

- `eq_of_perm_of_sorted`: two permutations of one list, both sorted by an antisymmetric relation, are equal.
- `LexLe`: `(usize, usize)`'s order, lexicographic.
- `stableSort key xs`: `xs` sorted by `key`, the elements of equal keys in their order (`List.mergeSort`).
- `KeyTie key T`: `key`'s order, ties broken by `T`. When `xs` is sorted by a strict order `T` (a stable sort's input
  as the positions order it), `stableSort key xs` is sorted by `KeyTie key T` (`stableSort_keyTie`), and it is the
  one permutation of `xs` that is (`eq_stableSort`).
-/

@[expose] public section

namespace ProverAsm.Model.Sort

variable {α : Type}

/-- **Two permutations of one list, both sorted by an antisymmetric relation, are equal.** -/
theorem eq_of_perm_of_sorted {R : α → α → Prop} (hanti : ∀ a b, R a b → R b a → a = b) :
    ∀ {l₁ l₂ : List α}, l₁.Perm l₂ → l₁.Pairwise R → l₂.Pairwise R → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: l₁, b :: l₂, hp, hs₁, hs₂ => by
    have hab : a = b := by
      have hb : b ∈ a :: l₁ := hp.symm.subset List.mem_cons_self
      have ha : a ∈ b :: l₂ := hp.subset List.mem_cons_self
      rcases List.mem_cons.1 hb with h | hb
      · exact h.symm
      rcases List.mem_cons.1 ha with h | ha
      · exact h
      exact hanti _ _ (List.rel_of_pairwise_cons hs₁ hb) (List.rel_of_pairwise_cons hs₂ ha)
    subst hab
    rw [eq_of_perm_of_sorted hanti ((List.perm_cons a).1 hp) hs₁.of_cons hs₂.of_cons]

/-! ## Lexicographic pairs -/

/-- `(usize, usize)`'s order: lexicographic. -/
def LexLe (x y : Nat × Nat) : Prop := x.1 < y.1 ∨ x.1 = y.1 ∧ x.2 ≤ y.2

theorem lexLe_trans {x y z : Nat × Nat} (h1 : LexLe x y) (h2 : LexLe y z) : LexLe x z := by
  unfold LexLe at *; omega

theorem lexLe_total (x y : Nat × Nat) : LexLe x y ∨ LexLe y x := by
  unfold LexLe; omega

theorem lexLe_antisymm {x y : Nat × Nat} (h1 : LexLe x y) (h2 : LexLe y x) : x = y := by
  unfold LexLe at *; exact Prod.ext (by omega) (by omega)

/-! ## Stable sorts -/

/-- A stable sort by `key`: `List.mergeSort`, which keeps the elements of equal keys in their order. -/
def stableSort (key : α → Nat) (xs : List α) : List α :=
  xs.mergeSort fun a b ↦ decide (key a ≤ key b)

/-- `key`'s order, ties broken by `T`. -/
def KeyTie (key : α → Nat) (T : α → α → Prop) (a b : α) : Prop :=
  key a < key b ∨ key a = key b ∧ T a b

theorem keyTie_antisymm {key : α → Nat} {T : α → α → Prop} (hT : ∀ a b, T a b → ¬T b a) (a b : α)
    (h1 : KeyTie key T a b) (h2 : KeyTie key T b a) : a = b := by
  unfold KeyTie at h1 h2
  rcases h1 with h1 | ⟨h1, t1⟩ <;> rcases h2 with h2 | ⟨h2, t2⟩
  · omega
  · omega
  · omega
  · exact absurd t2 (hT a b t1)

theorem stableSort_perm (key : α → Nat) (xs : List α) : (stableSort key xs).Perm xs := List.mergeSort_perm _ _

theorem stableSort_sorted (key : α → Nat) (xs : List α) :
    (stableSort key xs).Pairwise fun a b ↦ key a ≤ key b := by
  have := List.pairwise_mergeSort (le := fun a b ↦ decide (key a ≤ key b))
    (fun a b c h1 h2 ↦ by simp only [decide_eq_true_eq] at *; omega)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) xs
  exact this.imp fun h ↦ of_decide_eq_true h

/-- Two distinct elements of a list come in one order or the other. -/
theorem pair_sublist_or {a b : α} : ∀ {l : List α}, a ∈ l → b ∈ l → a ≠ b → [a, b].Sublist l ∨ [b, a].Sublist l
  | x :: l, ha, hb, hne => by
    rcases List.mem_cons.1 ha with hax | hal <;> rcases List.mem_cons.1 hb with hbx | hbl
    · exact absurd (hax.trans hbx.symm) hne
    · subst hax; exact .inl (.cons_cons _ (List.singleton_sublist.2 hbl))
    · subst hbx; exact .inr (.cons_cons _ (List.singleton_sublist.2 hal))
    · exact (pair_sublist_or hal hbl hne).imp (.cons _) (.cons _)

/-- In a list without repeats, two elements come in one order only. -/
theorem eq_of_pair_sublists {a b : α} : ∀ {l : List α}, l.Nodup → [a, b].Sublist l → [b, a].Sublist l → a = b
  | x :: l, hn, h1, h2 => by
    have hx := (List.nodup_cons.1 hn).1
    cases h1 with
    | cons _ h1 =>
      cases h2 with
      | cons _ h2 => exact eq_of_pair_sublists (List.nodup_cons.1 hn).2 h1 h2
      | cons_cons _ h2 => exact absurd (h1.subset (by simp)) hx
    | cons_cons _ h1 =>
      cases h2 with
      | cons _ h2 => exact absurd (h2.subset (by simp)) hx
      | cons_cons _ _ => rfl

/-- **A stable sort's result is sorted by its key, ties in the input's order**, when the input is sorted by a strict
order `T`. -/
theorem stableSort_keyTie {key : α → Nat} {T : α → α → Prop} (hT : ∀ a b, T a b → ¬T b a) {xs : List α}
    (hxs : xs.Pairwise T) : (stableSort key xs).Pairwise (KeyTie key T) := by
  have hnx : xs.Nodup := hxs.imp fun {a b} h hab ↦ by subst hab; exact hT a a h h
  have hnm : (stableSort key xs).Nodup := (stableSort_perm key xs).nodup_iff.2 hnx
  have hs : ∀ {a b}, [a, b].Sublist (stableSort key xs) → key a ≤ key b :=
    List.pairwise_iff_forall_sublist.1 (stableSort_sorted key xs)
  refine List.pairwise_iff_forall_sublist.2 fun {a b} hab ↦ ?_
  have hle : key a ≤ key b := hs hab
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact .inl hlt
  refine .inr ⟨heq, ?_⟩
  have hne : a ≠ b := List.pairwise_iff_forall_sublist.1 hnm hab
  have hma : a ∈ xs := (stableSort_perm key xs).subset (hab.subset (by simp))
  have hmb : b ∈ xs := (stableSort_perm key xs).subset (hab.subset (by simp))
  rcases pair_sublist_or hma hmb hne with h | h
  · exact List.pairwise_iff_forall_sublist.1 hxs h
  · have hba : [b, a].Sublist (stableSort key xs) :=
      List.pair_sublist_mergeSort (le := fun a b ↦ decide (key a ≤ key b))
        (fun a b c h1 h2 ↦ by simp only [decide_eq_true_eq] at *; omega)
        (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
        (by simp only [decide_eq_true_eq]; omega) h
    exact absurd (eq_of_pair_sublists hnm hab hba) hne

/-- **The one stable order**: a permutation of `xs` (sorted by a strict order `T`) sorted by `KeyTie key T` is
`stableSort key xs`. -/
theorem eq_stableSort {key : α → Nat} {T : α → α → Prop} (hT : ∀ a b, T a b → ¬T b a) {xs ys : List α}
    (hxs : xs.Pairwise T) (hp : ys.Perm xs) (hs : ys.Pairwise (KeyTie key T)) : ys = stableSort key xs :=
  eq_of_perm_of_sorted (keyTie_antisymm hT) (hp.trans (stableSort_perm key xs).symm) hs (stableSort_keyTie hT hxs)

end ProverAsm.Model.Sort

end

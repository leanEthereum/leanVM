module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Contract
public import ProverAsm.Bus.X64.LayoutOf.Bounds

/-!
# `stack_offsets`' order is the model's

The sort's contract gives a permutation of `0..n` sorted by `KeyLe sizes`; `KeyLe` is a total order
on indices (antisymmetric: ties break by the index), so that permutation is the model's `mergeSort`
(`sorted_eq_order`).
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets

open ProverAsm.Model.Layout

instance (sizes : List Nat) : DecidableRel (KeyLe sizes) := fun i j ↦
  inferInstanceAs (Decidable (sizes.getD j 0 < sizes.getD i 0 ∨ sizes.getD i 0 = sizes.getD j 0 ∧ i ≤ j))

theorem keyLe_trans (sizes : List Nat) {a b c : Nat} (h1 : KeyLe sizes a b) (h2 : KeyLe sizes b c) :
    KeyLe sizes a c := by
  unfold KeyLe at *; omega

theorem keyLe_total (sizes : List Nat) (a b : Nat) : KeyLe sizes a b ∨ KeyLe sizes b a := by
  unfold KeyLe; omega

theorem keyLe_antisymm (sizes : List Nat) {a b : Nat} (h1 : KeyLe sizes a b) (h2 : KeyLe sizes b a) :
    a = b := by
  unfold KeyLe at *; omega

/-- Two permutations of one list, both sorted by `KeyLe sizes`, are equal. -/
theorem eq_of_perm_of_keySorted (sizes : List Nat) :
    ∀ {l₁ l₂ : List Nat}, l₁.Perm l₂ → l₁.Pairwise (KeyLe sizes) → l₂.Pairwise (KeyLe sizes) →
      l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: l₁, b :: l₂, hp, hs₁, hs₂ => by
    have hab : a = b := by
      have hb : b ∈ a :: l₁ := hp.symm.subset (List.mem_cons_self ..)
      have ha : a ∈ b :: l₂ := hp.subset (List.mem_cons_self ..)
      rcases List.mem_cons.1 hb with h | hb
      · exact h.symm
      rcases List.mem_cons.1 ha with h | ha
      · exact h
      exact keyLe_antisymm sizes (List.rel_of_pairwise_cons hs₁ hb)
        (List.rel_of_pairwise_cons hs₂ ha)
    subst hab
    rw [eq_of_perm_of_keySorted sizes ((List.perm_cons a).1 hp) hs₁.of_cons hs₂.of_cons]

/-- **The sorted order is the model's**: a permutation of `0..n` sorted by `KeyLe sizes` is
`offsetsOrder sizes`. -/
theorem sorted_eq_order (sizes : List Nat) {ys : List Nat}
    (hp : ys.Perm (List.range sizes.length)) (hs : ys.Pairwise (KeyLe sizes)) :
    ys = offsetsOrder sizes := by
  have ho : (offsetsOrder sizes).Pairwise (KeyLe sizes) := by
    have := List.pairwise_mergeSort (le := fun i j ↦ decide (KeyLe sizes i j))
      (fun a b c h1 h2 ↦ by simp only [decide_eq_true_eq] at *; exact keyLe_trans sizes h1 h2)
      (fun a b ↦ by simpa only [Bool.or_eq_true, decide_eq_true_eq] using keyLe_total sizes a b)
      (List.range sizes.length)
    simp only [decide_eq_true_eq] at this
    exact this
  exact eq_of_perm_of_keySorted sizes (hp.trans (List.mergeSort_perm _ _).symm) hs ho

end ProverAsm.Bus.X64.LayoutOf.StackOffsets

end

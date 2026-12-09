module

public import Common.PermutationTable
import Mathlib.Logic.Equiv.Prod

/-!
# Collision and observation costs for presampled permutation rows

A uniform function table samples full answers with replacement. Pairwise equalities within
it and against the images of the addressed rows account for every failed installation.
-/

public section
namespace Rpm.PermutationTable
open PermutationCompletion PermutationProgramming

/-- Rational indicator of a proposition. -/
@[expose] noncomputable def mark (P : Prop) : Rat := by classical exact if P then 1 else 0

theorem mark_nonneg (P : Prop) : 0 ≤ mark P := by classical unfold mark; split <;> decide

/-- A union indicator is bounded by the sum of its individual indicators. -/
theorem mark_union_le {I : Type} [Fintype I] (P : I → Prop) : mark (∃ i, P i) ≤ ∑ i, mark (P i) := by
  classical
  by_cases h : ∃ i, P i
  · obtain ⟨i, hi⟩ := h
    have one := Finset.single_le_sum (f := fun j ↦ mark (P j)) (fun j _ ↦ mark_nonneg _) (Finset.mem_univ i)
    simpa [mark, hi, show ∃ j, P j from ⟨i,hi⟩] using one
  · simp [mark, not_exists.mp h]

/-- Uniform averaging distributes over a finite sum. -/
theorem mean_sum {A I : Type} [Fintype A] [Fintype I] (f : I → A → Rat) :
    mean (fun a ↦ ∑ i, f i a) = ∑ i, mean (f i) := by
  simp only [mean, ← Finset.sum_div]
  rw [Finset.sum_comm]

variable {I S : Type} [Fintype I] [Fintype S] [DecidableEq I] [Nonempty S]
/-- Each coordinate of a uniform function has the uniform marginal law. -/
theorem mean_coord (i : I) (f : S → Rat) :
    mean (fun y : I → S ↦ f (y i)) = mean f := by
  have h := mean_equiv (Equiv.funSplitAt i S) (fun z ↦ f z.1)
  change mean (fun y : I → S ↦ f (y i)) = _ at h
  simpa only [mean_pair, mean_const] using h

omit [Nonempty S] in
/-- A uniform draw equals a specified value with inverse-cardinality probability. -/
theorem mean_single (v : S) : mean (fun u : S ↦ mark (u = v)) = 1 / (Fintype.card S : Rat) := by
  classical
  simp [mark, mean]

private theorem mean_duplicate (i j : I) (hij : i ≠ j) :
    mean (fun y : I → S ↦ mark (y i = y j)) = 1 / (Fintype.card S : Rat) := by
  let other : {k : I // k ≠ i} := ⟨j, Ne.symm hij⟩
  let f := fun z : S × ({k : I // k ≠ i} → S) ↦ mark (z.1 = z.2 other)
  have h := mean_equiv (Equiv.funSplitAt i S) f
  change mean (fun y : I → S ↦ mark (y i = y j)) = _ at h
  rw [h, mean_pair]
  change mean (fun a : S ↦ mean (fun g : {k : I // k ≠ i} → S ↦ mark (a = g other))) = _
  rw [mean_comm]
  simp only [mean_single, mean_const]

/-- Two union bounds on full-width answers bound the probability of a duplicate or an overlap. -/
theorem mean_collision_le (x : I → S) (π : Equiv.Perm S) :
    mean (fun y : I → S ↦ mark (Collision x π y)) ≤ 2 * (Fintype.card I : Rat)^2 / Fintype.card S := by
  classical
  let dup (i j : I) (y : I → S) := mark (i ≠ j ∧ y i = y j)
  let cross (i j : I) (y : I → S) := mark (y j = π (x i))
  have upper (y : I → S) : mark (Collision x π y) ≤
      (∑ i, ∑ j, dup i j y) + ∑ i, ∑ j, cross i j y := by
    have both (f : I → I → Prop) : mark (∃ i j, f i j) ≤ ∑ i, ∑ j, mark (f i j) :=
      (mark_union_le _).trans (Finset.sum_le_sum (fun i _ ↦ mark_union_le (f i)))
    apply le_trans _ (add_le_add (both (fun i j ↦ i ≠ j ∧ y i = y j)) (both (fun i j ↦ y j = π (x i))))
    have split : Collision x π y → (∃ i j, i ≠ j ∧ y i = y j) ∨ ∃ i j, y j = π (x i) := by
      rintro (h | ⟨i,j,h⟩)
      · left
        by_contra no
        exact h (fun {i j} he ↦ by_contra fun hij ↦ no ⟨i,j,hij,he⟩)
      · exact Or.inr ⟨i,j,h.symm⟩
    unfold mark
    split_ifs <;> norm_num
    next hc hd he => exact (split hc).elim hd he
  have d (i j : I) : mean (dup i j) ≤ 1 / (Fintype.card S : Rat) := by
    by_cases h : i = j
    · subst j; simp [dup, mark, mean_const]
    · simpa [dup, h] using (mean_duplicate (S := S) i j h).le
  have b (i j : I) : mean (cross i j) = 1 / (Fintype.card S : Rat) :=
    (mean_coord j (fun w ↦ mark (w = π (x i)))).trans (mean_single _)
  refine (mean_mono upper).trans ?_
  simp only [mean_add, mean_sum, b]
  calc
    _ ≤ _ := add_le_add_left (Finset.sum_le_sum (fun i _ ↦ Finset.sum_le_sum (fun j _ ↦ d i j))) _
    _ = _ := by simp [nsmul_eq_mul]; ring

end Rpm.PermutationTable

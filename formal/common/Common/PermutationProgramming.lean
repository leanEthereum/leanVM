module

public import Common.PermutationCompletion
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp

/-!
# Programming one edge of a uniform permutation

Exchanging two outputs forces the image of a specified input. Averaging over a fresh full-width
output preserves the distribution of the permutation. The only changed observations are the
two affected edges, in either direction.
-/

public section
namespace Rpm.PermutationProgramming

variable {S : Type} [DecidableEq S]

/-- Force the image of `x` to be `y` by exchanging `y` with the former image of `x`. -/
@[expose] def program (p : Equiv.Perm S) (x y : S) : Equiv.Perm S :=
  p.trans (Equiv.swap (p x) y)

theorem program_apply (p : Equiv.Perm S) (x y : S) : program p x y x = y := by
  simp [program]

/-- Keep the former image as a witness. Repeating the exchange restores both coordinates. -/
private def swapImage (x : S) : Equiv.Perm S × S ≃ Equiv.Perm S × S :=
  (show Function.Involutive (fun py : Equiv.Perm S × S ↦ (program py.1 x py.2, py.1 x)) by
    rintro ⟨p, y⟩
    apply Prod.ext
    · ext u
      change Equiv.swap (program p x y x) (p x) (Equiv.swap (p x) y (p u)) = p u
      rw [program_apply, Equiv.swap_comm y (p x), Equiv.swap_apply_self]
    · exact program_apply p x y).toPerm

open PermutationCompletion

/-- Averaging the exchange over a uniform output gives the original joint law. -/
theorem average_program [Fintype S] [Nonempty S] (x : S) (f : Equiv.Perm S → S → Rat) :
    mean (fun p ↦ f p (p x)) =
      mean (fun py : Equiv.Perm S × S ↦ f (program py.1 x py.2) py.2) := by
  classical
  have h := (swapImage x).sum_comp (fun py ↦ f py.1 (py.1 x))
  change (∑ py : Equiv.Perm S × S, f (program py.1 x py.2) (program py.1 x py.2 x)) = _ at h
  simp only [program_apply] at h
  unfold mean
  rw [h, Fintype.sum_prod_type, Fintype.card_prod]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_mul]
  field_simp

theorem mean_mono {α : Type} [Fintype α] {f g : α → Rat} (h : ∀ a, f a ≤ g a) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ ↦ h a) (by positivity)

theorem mean_add {α : Type} [Fintype α] (f g : α → Rat) :
    mean (fun a ↦ f a + g a) = mean f + mean g := by
  simp only [mean, Finset.sum_add_distrib, add_div]

theorem expect_mono {α : Type} (d : Coins α) {f g : α → Rat} (h : ∀ a, f a ≤ g a) :
    expect d f ≤ expect d g := by
  induction d with
  | pure a => exact h a
  | query n k ih => exact mean_mono ih

theorem expect_const_add {α : Type} (d : Coins α) (v : Rat) (f : α → Rat) :
    expect d (fun a ↦ v + f a) = v + expect d f := by
  induction d with
  | pure => rfl
  | query n k ih =>
    change mean (fun i ↦ expect (k i) _) = v + mean _
    simp only [ih, mean_add]
    congr 1
    simp [mean, nsmul_eq_mul]
    field_simp

section Game
open LeanVM.Semantics (KeccakState)

/-- Run a program on the original permutation until it observes an edge incident to the specified
input or output. Either direction exposes both endpoints of an edge. -/
@[expose] def touches {α : Type} (p : Equiv.Perm KeccakState) (x y : KeccakState) : Comp α → Coins Bool
  | .pure _ => pure false
  | .query (.coin n) k => .query n fun i ↦ touches p x y (k i)
  | .query (.permutation (.forward u)) k =>
      if u = x ∨ p u = y then pure true else touches p x y (k (p u))
  | .query (.permutation (.inverse v)) k =>
      if p.symm v = x ∨ v = y then pure true else touches p x y (k (p.symm v))

/-- An event in a finite coin computation has probability at most one. -/
theorem prob_le_one {α : Type} (c : Coins α) (event : α → Prop) : Pr c event ≤ 1 := by
  classical
  induction c with
  | pure a => simp [Pr_pure]; split <;> decide
  | query n k ih =>
    rw [Pr_query, List.sum_ofFn, div_le_iff₀ (by positivity), one_mul]
    calc
      _ ≤ ∑ _ : Fin (n+1), (1 : Rat) := Finset.sum_le_sum fun i _ ↦ ih i
      _ = _ := by simp

/-- Programming an edge can increase an event's probability by at most the probability that the
unmodified run observes one of the exchanged edges. -/
theorem pr_program_le {α : Type} (p : Equiv.Perm KeccakState) (x y : KeccakState)
    (c : Comp α) (event : α → Prop) :
    Pr (c.interp (withPermutation (program p x y))) event ≤
      Pr (c.interp (withPermutation p)) event + Pr (touches p x y c) (· = true) := by
  induction c with
  | pure a =>
    simp [touches, Pr_pure]
  | query q k ih =>
    cases q with
    | coin n =>
      change Pr (.query n _) _ ≤ Pr (.query n _) _ + Pr (.query n _) _
      simp only [Pr_query, List.sum_ofFn, ← add_div, ← Finset.sum_add_distrib]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ih i) (by positivity)
    | permutation q =>
      cases q with
      | forward u =>
        by_cases h : u = x ∨ p u = y
        · simp only [touches, ite_eq_left h, Free.pure_def, Pr_pure, ite_true]
          exact (prob_le_one _ _).trans (le_add_of_nonneg_left (Pr_nonneg _ _))
        · have eq : program p x y u = p u :=
            Equiv.swap_apply_of_ne_of_ne (fun hu ↦ h (.inl (p.injective hu))) (fun hu ↦ h (.inr hu))
          simp only [touches, ite_eq_right h, Free.interp_query, withPermutation, pure_bind, eq]
          exact ih _
      | inverse v =>
        by_cases h : p.symm v = x ∨ v = y
        · simp only [touches, ite_eq_left h, Free.pure_def, Pr_pure, ite_true]
          exact (prob_le_one _ _).trans (le_add_of_nonneg_left (Pr_nonneg _ _))
        · have hne : v ≠ p x := fun hv ↦ h (.inl ((p.symm_apply_eq).mpr hv))
          have eq : (program p x y).symm v = p.symm v :=
            congrArg p.symm (Equiv.swap_apply_of_ne_of_ne hne (fun hv ↦ h (.inr hv)))
          simp only [touches, ite_eq_right h, Free.interp_query, withPermutation, pure_bind, eq]
          exact ih _
end Game

end Rpm.PermutationProgramming

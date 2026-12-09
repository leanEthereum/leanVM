module

public import Common.PermutationProgramming

/-!
# The cost of exposing a programmed permutation edge

Fix the permutation followed by the comparison game. The game may choose either direction
adaptively. If each of its edges has small probability of meeting either hidden endpoint,
the sum of those probabilities bounds the chance of any encounter.
-/

public section
namespace Rpm.PermutationProgramming
open PermutationCompletion LeanVM.Semantics

theorem expect_mean {α β : Type} [Fintype β] (d : Coins α) (f : α → β → Rat) :
    expect d (fun a ↦ mean (f a)) = mean (fun b ↦ expect d (fun a ↦ f a b)) := by
  induction d with
  | pure => rfl
  | query n k ih =>
    change mean (fun i ↦ expect (k i) _) = mean (fun b ↦ mean (fun i ↦ expect (k i) _))
    simp only [ih, mean_comm (α := Fin (n + 1)) (β := β)]

theorem expect_const {α : Type} (d : Coins α) (v : Rat) : expect d (fun _ ↦ v) = v := by
  induction d with
  | pure => rfl
  | query n k ih => simp only [expect, ih, mean_const]

private theorem expect_add {α : Type} (d : Coins α) (f g : α → Rat) :
    expect d (fun a ↦ f a + g a) = expect d f + expect d g := by
  induction d with
  | pure => rfl
  | query n k ih => simp only [expect, ih, mean_add]

/-- Mean over an independent coin computation and uniform finite value. -/
@[expose] noncomputable def joint {α β : Type} [Fintype β] (d : Coins α)
    (f : α → β → Rat) : Rat := expect d (fun a ↦ mean (f a))

private theorem joint_mono {α β : Type} [Fintype β] {d : Coins α} {f g : α → β → Rat}
    (h : ∀ a b, f a b ≤ g a b) : joint d f ≤ joint d g :=
  expect_mono d fun a ↦ mean_mono (h a)

private theorem joint_add {α β : Type} [Fintype β] (d : Coins α) (f g : α → β → Rat) :
    joint d (fun a b ↦ f a b + g a b) = joint d f + joint d g := by
  simp only [joint, mean_add, expect_add]

private theorem joint_mean {α β γ : Type} [Fintype β] [Fintype γ] (d : Coins α)
    (f : α → β → γ → Rat) :
    joint d (fun a b ↦ mean (f a b)) = mean (fun i ↦ joint d (fun a b ↦ f a b i)) := by
  simp only [joint, mean_comm (α := β) (β := γ), expect_mean (β := γ)]

private theorem touch_step (h : Prop) [Decidable h] (c : Coins Bool) :
    Pr (if h then pure true else c) (· = true) ≤
      (if h then 1 else 0) + Pr c (· = true) := by
  by_cases hh : h <;> simp [hh, Pr_pure, Pr_nonneg]

/-- A structural budget counts every forward and inverse call in the program. The probabilities
of a fixed edge sharing the hidden input or output are bounded separately. -/
theorem touches_le_of_cost {α β γ : Type} [Fintype β] [Nonempty β] (d : Coins α)
    (p : Equiv.Perm KeccakState) (x : α → KeccakState) (y : β → KeccakState)
    (dx dy : Rat) (hn : 0 ≤ dx + dy)
    (hx : ∀ u, expect d (fun a ↦ if u = x a then 1 else 0) ≤ dx)
    (hy : ∀ v, mean (fun b ↦ if v = y b then 1 else 0) ≤ dy)
    (c : Comp γ) (Q : Nat) (budget : c.QueryCostAtMost permutationCallCost Q) :
    joint d (fun a b ↦ Pr (touches p (x a) (y b) c) (· = true)) ≤ Q * (dx + dy) := by
  have edge (u v : KeccakState) :
      joint d (fun a b ↦ if u = x a ∨ v = y b then 1 else 0) ≤ dx + dy := by
    calc
      _ ≤ joint d (fun a b ↦ (if u = x a then 1 else 0) + (if v = y b then 1 else 0)) :=
        joint_mono fun a b ↦ by
          by_cases ha : u = x a <;> by_cases hb : v = y b <;> simp [ha, hb]
      _ = _ := joint_add d (fun a _ ↦ if u = x a then 1 else 0) (fun _ b ↦ if v = y b then 1 else 0)
      _ ≤ _ := by simpa only [joint, mean_const, expect_const] using add_le_add (hx u) (hy v)
  induction c generalizing Q with
  | pure a => simpa only [touches, Free.pure_def, Pr_pure, Bool.false_eq_true, ite_false, joint,
      mean_const, expect_const] using mul_nonneg (Nat.cast_nonneg Q) hn
  | query q k ih =>
    cases q with
    | coin n =>
      have hc (a b) : Pr (touches p (x a) (y b) (.query (.coin n) k)) (· = true) =
          mean (fun i ↦ Pr (touches p (x a) (y b) (k i)) (· = true)) := by
        simp only [touches, Pr_query, List.sum_ofFn, mean, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
      simp only [hc]
      rw [joint_mean, ← mean_const (α := Fin (n+1)) ((Q : Rat) * (dx + dy))]
      exact mean_mono fun i ↦ ih i Q (budget.2 i)
    | permutation q =>
      cases Q with
      | zero => cases budget.1
      | succ r =>
        have step (u v : KeccakState) (z : _) :
            joint d (fun a b ↦ Pr (if u = x a ∨ v = y b then pure true else
              touches p (x a) (y b) (k z)) (· = true)) ≤ (r+1 : Nat) * (dx + dy) := by
          calc
            _ ≤ joint d (fun a b ↦ (if u = x a ∨ v = y b then 1 else 0) +
                Pr (touches p (x a) (y b) (k z)) (· = true)) :=
              joint_mono fun _ _ ↦ touch_step _ _
            _ = _ := joint_add d _ _
            _ ≤ (dx + dy) + r * (dx + dy) := add_le_add (edge u v) (ih z r (budget.2 z))
            _ = _ := by push_cast; ring
        cases q with
        | forward u => exact step u (p u) (p u)
        | inverse v => exact step (p.symm v) v (p.symm v)

end Rpm.PermutationProgramming

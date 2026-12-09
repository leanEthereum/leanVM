module

public import Common.PermutationTableCost

/-!
# Observing a programmed family through a two-way permutation oracle

Follow the unmodified program, including its random coins. A differing observation needs an
edge whose input is a programmed address or whose output is a presampled full answer.
-/

public section
namespace Rpm.PermutationTable
open LeanVM.Semantics PermutationCompletion PermutationProgramming
private abbrev Perm := Equiv.Perm KeccakState

private def edge (π : Perm) : PermutationQuery → KeccakState × KeccakState
  | .forward u => (u,π u)
  | .inverse v => (π.symm v,v)

private def reply (π : Perm) : PermutationQuery → KeccakState
  | .forward u => π u
  | .inverse v => π.symm v

/-- Probability that a forward or inverse observation visits an edge satisfying the predicate. -/
noncomputable def contact {α : Type} (π : Equiv.Perm KeccakState)
    (P : KeccakState → KeccakState → Prop) : Comp α → Rat
  | .pure _ => 0
  | .query (.coin n) k => mean fun i : Fin (n+1) ↦ contact π P (k i)
  | .query (.permutation d) k => by
      classical exact if P (edge π d).1 (edge π d).2 then 1 else contact π P (k (reply π d))

/-- The probability of observing a designated edge is nonnegative. -/
theorem contact_nonnegative {α : Type} (π : Equiv.Perm KeccakState) (P : KeccakState → KeccakState → Prop) (c : Comp α) :
    0 ≤ contact π P c := by
  induction c with
  | pure => exact (le_rfl : (0 : Rat) ≤ 0)
  | query d k ih =>
    cases d with
    | coin n =>
      rw [contact, ← mean_const (α := Fin (n+1)) 0]
      exact mean_mono ih
    | permutation d => rw [contact]; split <;> first | decide | apply ih

private noncomputable def prob {α : Type} (π : Perm) (c : Comp α) (E : α → Prop) :=
  Pr (c.interp (withPermutation π)) E

private theorem prob_coin {α : Type} (π : Perm) (E : α → Prop) (n : Nat)
    (k : Fin (n+1) → Comp α) :
    prob π (.query (.coin n) k) E = mean (fun i ↦ prob π (k i) E) := by
  change Pr (.query n (fun i ↦ (k i).interp (withPermutation π))) E = _
  simp only [Pr_query, prob, List.sum_ofFn, mean, Fintype.card_fin, Nat.cast_add, Nat.cast_one]

private theorem prob_call {α : Type} (π : Perm) (E : α → Prop) (d : PermutationQuery)
    (k : KeccakState → Comp α) : prob π (.query (.permutation d) k) E = prob π (k (reply π d)) E := by
  cases d <;> simp only [prob, Free.interp_query, withPermutation, pure_bind, reply]

/-- Two permutations agreeing outside the designated edges give outcomes that differ in probability by at most the chance of observing such an edge in the original run. -/
theorem pr_le_of_edges {α : Type} (π σ : Equiv.Perm KeccakState) (P : KeccakState → KeccakState → Prop)
    (same : ∀ u, ¬ P u (π u) → σ u = π u) (c : Comp α) (E : α → Prop) :
    Pr (c.interp (withPermutation σ)) E ≤ Pr (c.interp (withPermutation π)) E + contact π P c := by
  change prob σ c E ≤ prob π c E + _
  induction c with
  | pure => simp [prob, Free.interp_pure, contact]
  | query q k ih =>
    cases q with
    | coin n =>
      simp only [prob_coin, contact, ← mean_add]
      exact mean_mono ih
    | permutation d =>
      rw [prob_call, prob_call, contact]
      split
      · exact (prob_le_one _ _).trans (le_add_of_nonneg_left (Pr_nonneg _ _))
      next hn =>
        have he : reply σ d = reply π d := by
          cases d with
          | forward u => exact same u hn
          | inverse v =>
            apply σ.symm_apply_eq.mpr
            simpa only [reply, Equiv.apply_symm_apply] using (same (π.symm v) (by simpa [edge] using hn)).symm
        rw [he]
        exact ih _

/-- If each edge has average exposure at most ε, a program with at most Q calls has average exposure at most Qε. -/
theorem contact_mean_le {α Ω : Type} [Fintype Ω] [Nonempty Ω] (π : Equiv.Perm KeccakState)
    (P : Ω → KeccakState → KeccakState → Prop) (ε : Rat) (hε : 0 ≤ ε)
    (he : ∀ u v, mean (fun w ↦ mark (P w u v)) ≤ ε)
    (c : Comp α) (Q : Nat) (budget : c.QueryCostAtMost permutationCallCost Q) :
    mean (fun w ↦ contact π (P w) c) ≤ Q * ε := by
  classical
  induction c generalizing Q with
  | pure => simp only [contact, mean_const]; exact mul_nonneg (Nat.cast_nonneg Q) hε
  | query q k ih =>
    cases q with
    | coin n =>
      simp only [contact, mean_comm (α := Ω) (β := Fin (n+1))]
      rw [← mean_const (α := Fin (n+1)) ((Q : Rat)*ε)]
      exact mean_mono fun i ↦ ih i Q (budget.2 i)
    | permutation d =>
      cases Q with
      | zero => cases budget.1
      | succ n =>
        let e := edge π d
        let next := k (reply π d)
        have step w : contact π (P w) (.query (.permutation d) k) ≤
            mark (P w e.1 e.2) + contact π (P w) next := by
          rw [contact]
          change (if P w e.1 e.2 then 1 else contact π (P w) next) ≤ _
          by_cases h : P w e.1 e.2 <;> simp [mark, h, contact_nonnegative]
        calc
          _ ≤ _ := mean_mono step
          _ = _ := mean_add _ _
          _ ≤ _ := add_le_add (he e.1 e.2) (ih _ n (budget.2 _))
          _ = _ := by push_cast; ring

end Rpm.PermutationTable

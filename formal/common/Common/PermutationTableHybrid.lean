module

public import Common.PermutationTableGame

/-!
# A permutation game with independently sampled derivation answers

The caller receives only the first projection of each full answer. Its subsequent forward
and inverse permutation calls use the same permutation as the derivations in the real game.
In the comparison game both the table of projections and the permutation are independent.
-/

public section
namespace Rpm.PermutationTable
open LeanVM.Semantics PermutationCompletion PermutationProgramming
private abbrev S := KeccakState
private abbrev Perm := Equiv.Perm KeccakState

variable {I H D T : Type} [Fintype I] [DecidableEq I] [Fintype H] [Nonempty H]
  [Fintype D] [Nonempty D] [Fintype T] [Nonempty T]

private def pack (e : S ≃ D × T) (d : I → D) (z : I → T) (i : I) := e.symm (d i,z i)

omit [Nonempty D] [Nonempty T] in
private theorem split_table (e : S ≃ D × T) (f : (I → S) → Rat) :
    mean f = mean (fun d ↦ mean (fun z ↦ f (pack e d z))) := by
  let iso := (Equiv.arrowCongr (Equiv.refl I) e).trans (Equiv.arrowProdEquivProdArrow I _ _)
  exact ((mean_equiv iso.symm f).symm).trans (mean_pair _)

private def risk (x : H → I → S) (s : H) (y : I → S) (u v : S) :=
  (∃ i, x s i = u) ∨ ∃ i, y i = v

omit [Fintype D] [Nonempty D] in
private theorem tail_hit (e : S ≃ D × T) (d : I → D) (v : S) :
    mean (fun z ↦ mark (∃ i, pack e d z i = v)) ≤ (Fintype.card I : Rat) / Fintype.card T := by
  classical
  have hi (i : I) (z : I → T) : mark (pack e d z i = v) ≤ mark (z i = (e v).2) := by
    have h (hh : pack e d z i = v) : z i = (e v).2 := by
      rw [← hh]; simp [pack]
    unfold mark
    split_ifs <;> norm_num
    tauto
  calc
    _ ≤ _ := mean_mono fun z ↦ (mark_union_le _).trans (Finset.sum_le_sum fun i _ ↦ hi i z)
    _ = _ := mean_sum _
    _ = _ := by
      have h (i : I) := (mean_coord i (fun z : T ↦ mark (z = (e v).2))).trans (mean_single _)
      simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring

omit [Fintype D] [Nonempty D] in
private theorem risk_le (x : H → I → S) (a : Rat)
    (h : ∀ u, mean (fun s ↦ mark (∃ i, x s i = u)) ≤ a)
    (e : S ≃ D × T) (d : I → D) (u v : S) :
    mean (fun w : H × (I → T) ↦ mark (risk x w.1 (pack e d w.2) u v)) ≤
      a + (Fintype.card I : Rat) / Fintype.card T := by
  classical
  have hs (w : H × (I → T)) : mark (risk x w.1 (pack e d w.2) u v) ≤
      mark (∃ i, x w.1 i = u) + mark (∃ i, pack e d w.2 i = v) := by
    unfold mark risk
    split_ifs <;> norm_num
    tauto
  refine (mean_mono hs).trans ?_
  rw [mean_add, mean_pair, mean_pair]
  simpa only [mean_const] using add_le_add (h u) (tail_hit e d v)

private noncomputable def win (c : Comp Bool) (π : Perm) := Pr (c.interp (withPermutation π)) (· = true)

omit [Fintype H] [Nonempty H] [Fintype D] [Nonempty D] [Fintype T] [Nonempty T] in
private theorem at_seed (x : H → I → S) (s : H) (hx : Function.Injective (x s))
    (e : S ≃ D × T) (c : (I → D) → Comp Bool) :
    mean (fun π : Perm ↦ win (c (fun i ↦ (e (π (x s i))).1)) π) ≤
      mean (fun π : Perm ↦ mean (fun y : I → S ↦
        let g := c (fun i ↦ (e (y i)).1)
        win g π + contact π (risk x s y) g + mark (Collision (x s) π y))) := by
  classical
  rw [mean_install (x s)]
  apply mean_mono
  intro π
  apply mean_mono
  intro y
  dsimp only
  by_cases h : Collision (x s) π y
  · rw [show mark (Collision (x s) π y) = 1 by simp [mark,h]]
    exact (prob_le_one _ _).trans (le_add_of_nonneg_left (add_nonneg (Pr_nonneg _ _) (by
      apply contact_nonnegative)))
  · simp only [install_row hx π y h, mark, ite_eq_right h, add_zero]
    apply pr_le_of_edges
    intro u hu
    exact install_fixed _ _ _ _ (fun i hi ↦ hu (.inl ⟨i,hi⟩)) (fun i hi ↦ hu (.inr ⟨i,hi⟩))

/-- Replacing all addressed projections by an independent uniform table costs a guess of the
hidden address coordinate per call, a full-answer hit given the projections, and collisions
among full-width rows. The program may select later queries adaptively from all the projections. -/
theorem independent_table (x : H → I → KeccakState) (hx : ∀ s, Function.Injective (x s))
    (a : Rat) (ha : 0 ≤ a) (guess : ∀ u, mean (fun s ↦ mark (∃ i, x s i = u)) ≤ a)
    (e : KeccakState ≃ D × T) (c : (I → D) → Comp Bool) (Q : Nat)
    (hc : ∀ d, (c d).QueryCostAtMost permutationCallCost Q) :
    mean (fun s ↦ mean (fun π : Equiv.Perm KeccakState ↦
      Pr ((c (fun i ↦ (e (π (x s i))).1)).interp (withPermutation π)) (· = true))) ≤
    mean (fun π : Equiv.Perm KeccakState ↦ mean (fun d ↦ Pr ((c d).interp (withPermutation π)) (· = true))) +
      Q * (a + (Fintype.card I : Rat) / Fintype.card T) +
      2 * (Fintype.card I : Rat)^2 / Fintype.card KeccakState := by
  let ε := a + (Fintype.card I : Rat) / Fintype.card T
  let cost := 2 * (Fintype.card I : Rat)^2 / Fintype.card KeccakState
  have fixed (π : Perm) (s : H) :
      mean (fun y : I → S ↦
        let g := c (fun i ↦ (e (y i)).1)
        win g π + contact π (risk x s y) g + mark (Collision (x s) π y)) ≤
      mean (fun d : I → D ↦ win (c d) π) +
        mean (fun d ↦ mean (fun z ↦ contact π (risk x s (pack e d z)) (c d))) + cost := by
    dsimp only
    rw [mean_add, mean_add]
    apply add_le_add _ (mean_collision_le _ π)
    rw [split_table e (fun y ↦ win _ π), split_table e (fun y ↦ contact π (risk x s y) _)]
    simp only [pack, Equiv.apply_symm_apply, mean_const, le_refl]
  have step (π : Perm) (d : I → D) :
      mean (fun s ↦ mean (fun z ↦ contact π (risk x s (pack e d z)) (c d))) ≤ Q * ε := by
    rw [← mean_pair (fun w : H × (I → T) ↦ contact π (risk x w.1 (pack e d w.2)) (c d))]
    exact contact_mean_le π _ ε (add_nonneg ha (by positivity)) (risk_le x a guess e d) _ Q (hc d)
  refine (mean_mono fun s ↦ (at_seed x s (hx s) e c).trans (mean_mono fun π ↦ fixed π s)).trans ?_
  rw [mean_comm (α := H) (β := Perm)]
  have avg (π : Perm) :
      mean (fun s ↦ mean (fun d ↦ mean (fun z ↦ contact π (risk x s (pack e d z)) (c d)))) ≤ Q * ε := by
    rw [mean_comm (α := H) (β := I → D), ← mean_const (α := I → D) ((Q : Rat)*ε)]
    exact mean_mono (step π)
  simp only [mean_add, mean_const]
  exact add_le_add_left (add_le_add_right ((mean_mono avg).trans_eq (mean_const _)) _) _

end Rpm.PermutationTable

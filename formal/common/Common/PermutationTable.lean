module

public import Common.PermutationProgramming

/-!
# Presampling many permutation outputs

Swap each of the old images of an injective address family with an independent full-width
answer. On disjoint injective image families this swaps the tables, fixes every other edge
and is reversible when the old images are retained. On a collision the exchange is the identity.
-/

public section
namespace Rpm.PermutationTable
open PermutationCompletion PermutationProgramming

variable {I S : Type}

private def Apart (l r : I → S) : Prop :=
  Function.Injective l ∧ Function.Injective r ∧ ∀ i j, l i ≠ r j

private theorem Apart.flip {l r : I → S} (h : Apart l r) : Apart r l :=
  ⟨h.2.1, h.1, fun i j ↦ (h.2.2 j i).symm⟩

private noncomputable def exchange (l r : I → S) (z : S) : S := by
  classical
  exact if hl : ∃ i, l i = z then r hl.choose
    else if hr : ∃ i, r i = z then l hr.choose else z

private theorem exchange_left {l r : I → S} (h : Apart l r) (i : I) : exchange l r (l i) = r i := by
  have hl : ∃ j, l j = l i := ⟨i,rfl⟩
  rw [exchange, dite_eq_left hl, h.1 hl.choose_spec]

private theorem exchange_right {l r : I → S} (h : Apart l r) (i : I) : exchange l r (r i) = l i := by
  have hr : ∃ j, r j = r i := ⟨i,rfl⟩
  rw [exchange, dite_eq_right (fun ⟨j,hj⟩ ↦ h.2.2 j i hj), dite_eq_left hr, h.2.1 hr.choose_spec]

private theorem exchange_rest {l r : I → S} {z : S} (hl : ∀ i, l i ≠ z) (hr : ∀ i, r i ≠ z) :
    exchange l r z = z := by
  rw [exchange, dite_eq_right (fun ⟨i,hi⟩ ↦ hl i hi), dite_eq_right (fun ⟨i,hi⟩ ↦ hr i hi)]

private theorem exchange_twice {l r : I → S} (h : Apart l r) (z : S) :
    exchange r l (exchange l r z) = z := by
  classical
  by_cases hl : ∃ i, l i = z
  · obtain ⟨i,rfl⟩ := hl
    rw [exchange_left h, exchange_left h.flip]
  by_cases hr : ∃ i, r i = z
  · obtain ⟨i,rfl⟩ := hr
    rw [exchange_right h, exchange_right h.flip]
  push Not at hl hr
  rw [exchange_rest hl hr, exchange_rest hr hl]

private noncomputable def swapRows (l r : I → S) (h : Apart l r) : Equiv.Perm S :=
  ⟨exchange l r, exchange r l, exchange_twice h, exchange_twice h.flip⟩

private noncomputable def change (x : I → S) (z : Equiv.Perm S × (I → S)) :
    Equiv.Perm S × (I → S) := by
  classical
  let l := z.1 ∘ x
  exact if h : Apart l z.2 then (z.1.trans (swapRows l z.2 h), l) else z

private theorem change_twice (x : I → S) : Function.Involutive (change x) := by
  classical
  rintro ⟨π,y⟩
  by_cases h : Apart (π ∘ x) y
  · have row : (π.trans (swapRows (π ∘ x) y h)) ∘ x = y := funext (exchange_left h)
    have hc : change x (π,y) = (π.trans (swapRows (π ∘ x) y h), π ∘ x) := by simp [change, h]
    rw [hc]
    unfold change
    dsimp only
    split
    next hh =>
      apply Prod.ext
      · ext z
        change exchange ((π.trans (swapRows (π ∘ x) y h)) ∘ x) (π ∘ x)
          (exchange (π ∘ x) y (π z)) = π z
        rw [row, exchange_twice h]
      · exact row
    next hh => exact False.elim (hh (row.symm ▸ h.flip))
  · have hc : change x (π,y) = (π,y) := by simp [change, h]
    rw [hc, hc]

private noncomputable def swapExperiment (x : I → S) := (change_twice x).toPerm

/-- Program all rows when their independent full answers are mutually distinct and disjoint
from the original images. On collision keep the original permutation. -/
noncomputable def install (x : I → S) (π : Equiv.Perm S) (y : I → S) : Equiv.Perm S :=
  (change x (π,y)).1

/-- The independent table either has duplicate answers or meets an original table image. -/
@[expose] def Collision (x : I → S) (π : Equiv.Perm S) (y : I → S) : Prop :=
  ¬ Function.Injective y ∨ ∃ i j, π (x i) = y j

private theorem apart_of_good {x : I → S} (hx : Function.Injective x) {π : Equiv.Perm S}
    {y : I → S} (hc : ¬ Collision x π y) : Apart (π ∘ x) y := by
  classical
  exact ⟨π.injective.comp hx, not_not.mp (fun h ↦ hc (.inl h)),
    fun i j e ↦ hc (.inr ⟨i,j,e⟩)⟩

/-- A successful installation sets each addressed output to its presampled value. -/
theorem install_row {x : I → S} (hx : Function.Injective x) (π : Equiv.Perm S) (y : I → S)
    (h : ¬ Collision x π y) (i : I) : install x π y (x i) = y i := by
  have ha := apart_of_good hx h
  simp only [install, change, dite_eq_left ha]
  exact exchange_left ha i

/-- A primitive edge with neither a programmed input nor a programmed output is unchanged. -/
theorem install_fixed (x : I → S) (π : Equiv.Perm S) (y : I → S) (u : S)
    (hx : ∀ i, x i ≠ u) (hy : ∀ i, y i ≠ π u) : install x π y u = π u := by
  dsimp only [install, change]
  split
  · exact exchange_rest (fun i he ↦ hx i (π.injective he)) hy
  · rfl

section Probability
variable [Fintype I] [Fintype S] [DecidableEq S] [Nonempty S]

/-- A uniform average over pairs equals two independent uniform averages. -/
theorem mean_pair {A B : Type} [Fintype A] [Fintype B] (f : A × B → Rat) :
    mean f = mean (fun a ↦ mean (fun b ↦ f (a,b))) := by
  simp only [mean, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← Finset.sum_div,
    div_div, mul_comm]

/-- Installing an independent table preserves the marginal uniform law of the permutation.
The discarded old answers are what make the change of variables invertible. -/
theorem mean_install [DecidableEq I] (x : I → S) (f : Equiv.Perm S → Rat) :
    mean f = mean (fun π ↦ mean (fun y ↦ f (install x π y))) := by
  let e := swapExperiment x
  have h := mean_equiv e (fun z ↦ f z.1)
  change mean (fun z : Equiv.Perm S × (I → S) ↦ f (install x z.1 z.2)) = mean (fun z : Equiv.Perm S × (I → S) ↦ f z.1) at h
  simpa only [mean_pair, mean_const] using h.symm

end Probability
end Rpm.PermutationTable

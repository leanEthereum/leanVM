module

public import Mathlib.Data.Fintype.Perm
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Ring

/-!
# Distinct inputs of a uniform permutation

Conditioning on earlier outputs missing a target set leaves every target available. A fixed list
of distinct permutation inputs therefore misses at most as often as independent uniform draws.
-/

public section

namespace LeanXmss.SigningFailure

variable {S : Type} [Fintype S] [DecidableEq S] (C : S → Prop) [DecidablePred C]

/-- The permutations that map no point of `l` into `C`. -/
private def avoiding (l : List S) : Finset (Equiv.Perm S) :=
  Finset.univ.filter fun σ ↦ ∀ y ∈ l, ¬C (σ y)

private theorem mem_avoiding {l : List S} {σ : Equiv.Perm S} :
    σ ∈ avoiding C l ↔ ∀ y ∈ l, ¬C (σ y) := by
  simp [avoiding]

private theorem avoiding_cons (x : S) (l : List S) :
    avoiding C (x :: l) = (avoiding C l).filter fun σ ↦ ¬C (σ x) := by
  ext σ
  simp only [Finset.mem_filter, mem_avoiding, List.forall_mem_cons]
  exact and_comm

/-- Composing with the swap of `x` and `z`, two points outside `l`, keeps a permutation's values on
`l` and exchanges its values at `x` and `z`: as many permutations of `avoiding C l` map `z` into
`C` as map `x` into it. -/
private theorem card_filter_apply_eq (l : List S) {x z : S} (hx : x ∉ l) (hz : z ∉ l) :
    ((avoiding C l).filter fun σ ↦ C (σ z)).card =
      ((avoiding C l).filter fun σ ↦ C (σ x)).card := by
  have hfix (σ : Equiv.Perm S) : ∀ y ∈ l, (σ * Equiv.swap x z) y = σ y := fun y hy ↦ by
    rw [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hy hx) (ne_of_mem_of_not_mem hy hz)]
  have hinv (σ : Equiv.Perm S) : σ * Equiv.swap x z * Equiv.swap x z = σ := by
    rw [mul_assoc, Equiv.swap_mul_self, mul_one]
  refine Finset.card_bij' (fun σ _ ↦ σ * Equiv.swap x z) (fun σ _ ↦ σ * Equiv.swap x z)
    (fun σ hσ ↦ ?_) (fun σ hσ ↦ ?_) (fun σ _ ↦ hinv σ) (fun σ _ ↦ hinv σ)
  · rw [Finset.mem_filter, mem_avoiding] at hσ ⊢
    refine ⟨fun y hy ↦ hfix σ y hy ▸ hσ.1 y hy, ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact hσ.2
  · rw [Finset.mem_filter, mem_avoiding] at hσ ⊢
    refine ⟨fun y hy ↦ hfix σ y hy ▸ hσ.1 y hy, ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    exact hσ.2

/-- A permutation of `avoiding C l` maps exactly `#C` points into `C`, all of them outside `l`. -/
private theorem card_filter_not_mem (l : List S) {σ : Equiv.Perm S} (hσ : σ ∈ avoiding C l) :
    ((Finset.univ.filter fun z ↦ z ∉ l).filter fun z ↦ C (σ z)).card =
      Fintype.card {y // C y} := by
  have h : ((Finset.univ.filter fun z ↦ z ∉ l).filter fun z ↦ C (σ z)) =
      Finset.univ.filter fun z ↦ C (σ z) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hz hzl ↦ (mem_avoiding C).mp hσ z hzl hz
  rw [h, ← Fintype.card_subtype]
  exact Fintype.card_congr (σ.subtypeEquiv fun _ ↦ Iff.rfl)

/-- **The next point's image is uniform over the unused points.** For `x` outside the distinct
points `l`, counting the pairs of a permutation of `avoiding C l` and a point outside `l` that it
maps into `C` both ways: `(N - |l|) · #{σ | σ x ∈ C} = #(avoiding C l) · #C`. -/
private theorem card_sub_length_mul (l : List S) (hl : l.Nodup) {x : S} (hx : x ∉ l) :
    (Fintype.card S - l.length) * ((avoiding C l).filter fun σ ↦ C (σ x)).card =
      (avoiding C l).card * Fintype.card {y // C y} := by
  have hT : (Finset.univ.filter fun z : S ↦ z ∉ l).card = Fintype.card S - l.length := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (· ∈ l)
    have hl' : (Finset.univ.filter fun z : S ↦ z ∈ l) = l.toFinset := by ext; simp
    rw [hl', List.toFinset_card_of_nodup hl, Finset.card_univ] at h
    omega
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := avoiding C l)
    (t := Finset.univ.filter fun z : S ↦ z ∉ l) (r := fun σ z ↦ C (σ z))
  simp only [Finset.bipartiteAbove, Finset.bipartiteBelow] at h
  rw [Finset.sum_congr rfl fun σ hσ ↦ card_filter_not_mem C l hσ,
    Finset.sum_congr rfl fun z hz ↦ card_filter_apply_eq C l hx (Finset.mem_filter.mp hz).2,
    Finset.sum_const, Finset.sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, hT] at h
  exact h.symm

private theorem step (l : List S) (hl : l.Nodup) {x : S} (hx : x ∉ l) :
    (avoiding C (x :: l)).card * Fintype.card S ≤
      (Fintype.card S - Fintype.card {y // C y}) * (avoiding C l).card := by
  have hit := card_sub_length_mul C l hl hx
  have split := Finset.card_filter_add_card_filter_not (s := avoiding C l) (fun σ ↦ C (σ x))
  rw [avoiding_cons]
  generalize (avoiding C l).card = a at *
  generalize ((avoiding C l).filter fun σ ↦ C (σ x)).card = b at *
  generalize ((avoiding C l).filter fun σ ↦ ¬C (σ x)).card = c at *
  generalize Fintype.card S = n at *
  generalize Fintype.card {y // C y} = k at *
  have h : a * k ≤ n * b := hit ▸ Nat.mul_le_mul_right b (Nat.sub_le n l.length)
  calc
    c * n = a * n - n * b := by rw [← split, Nat.add_mul, Nat.mul_comm n b, Nat.add_sub_cancel_left]
    _ ≤ a * n - a * k := Nat.sub_le_sub_left h _
    _ = (n - k) * a := by rw [Nat.mul_comm (n - k), Nat.mul_sub]

/-- A cardinality bound for the event that a uniform permutation sends all listed inputs outside
the target. Both sides are multiplied by the number of permutations and by the sample-space size
raised to the list length. -/
theorem card_missed_image_mul_pow_le (l : List S) (hl : l.Nodup) :
    (Finset.univ.filter (fun σ : Equiv.Perm S ↦ ∀ x ∈ l, ¬C (σ x))).card *
        (Fintype.card S) ^ l.length ≤
      (Fintype.card S - Fintype.card {y // C y}) ^ l.length * Fintype.card (Equiv.Perm S) := by
  change (avoiding C l).card * _ ≤ _
  induction l with
  | nil => simp [avoiding]
  | cons x l ih =>
    have one := step C l hl.of_cons hl.notMem
    have rest := ih hl.of_cons
    rw [List.length_cons, pow_succ, pow_succ]
    calc
      _ = (avoiding C (x :: l)).card * Fintype.card S * Fintype.card S ^ l.length := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ one
      _ = _ := Nat.mul_assoc _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ rest
      _ = _ := by ring

end LeanXmss.SigningFailure

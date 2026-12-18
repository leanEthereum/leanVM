/-
  LeanVM.Protocol.ToArkLib.Whir.FoldInterleaved

  The fold of interleaved words by exact line agreement over an extension field: the exceptional
  challenges of one pair of words over the extension serve every lane at once. Candidate for
  ArkLib.
-/

module

public import LeanVM.Protocol.ToArkLib.Whir.Fold
public import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Lagrange

/-!
# Folding interleaved words without the lane factor

`exists_pair_of_lineExact` pays one exceptional set per lane. A family `b` of an extension `F'` of
`F`, linearly independent over `F`, packs the lanes `w : ρ → ι → F` into the one word
`x ↦ ∑ u, w u x • b u` over `F'`, and a tuple `P` of polynomials into `combine b P`. Exact line
agreement of the code over `F'`, on the same domain, then gives one exceptional set for all lanes.

* `combine b P`: the polynomial `∑ u, b u (P u)` over `F'`. Its coefficients and its values on
  `F` are the combinations by `b` of those of `P` (`coeff_combine`, `eval_combine`), so `combine b`
  is injective (`combine_injective`).
* `exists_combine_eq`: a polynomial of degree below `k` over `F'` taking the combination of the
  words `w` on at least `k` points is `combine b Q` for a tuple `Q` of degree below `k` agreeing
  with `w` on these points.
* `exists_pair_of_lineExact_ext`: **the fold by exact line agreement over an extension.** With a
  threshold `A ≥ k`, the statement of `exists_pair_of_lineExact` with at most `⌊B⌋₊` exceptional
  challenges, whatever the number of lanes.
* `exists_pair_of_lineExact_interleaved`: the same from exact line agreement over every field, at
  the extension `RatFunc F`.
-/

namespace LeanVM.Protocol.Whir

open Finset Polynomial

@[expose] public section

universe u

variable {F F' ι ρ : Type*} [Field F] [Field F'] [Algebra F F'] [Fintype ρ]

/-- The tuple `P` of polynomials over `F` as one polynomial over the extension `F'`, combined by
the family `b`: `∑ u, b u (P u)`. -/
noncomputable def combine (b : ρ → F') (P : ρ → F[X]) : F'[X] :=
  ∑ u, C (b u) * (P u).map (algebraMap F F')

/-- The coefficients of `combine b P` are the combinations by `b` of the coefficients of `P`. -/
theorem coeff_combine (b : ρ → F') (P : ρ → F[X]) (i : ℕ) :
    (combine b P).coeff i = Fintype.linearCombination F b fun u ↦ (P u).coeff i := by
  simp [combine, Fintype.linearCombination_apply, Algebra.smul_def, mul_comm]

/-- The values of `combine b P` on `F` are the combinations by `b` of the values of `P`. -/
theorem eval_combine (b : ρ → F') (P : ρ → F[X]) (y : F) :
    (combine b P).eval (algebraMap F F' y) =
      Fintype.linearCombination F b fun u ↦ (P u).eval y := by
  simp only [combine, eval_finsetSum, eval_mul, eval_C, eval_map_apply,
    Fintype.linearCombination_apply, Algebra.smul_def, mul_comm]

/-- A combination of polynomials of degree below `k` has degree below `k`. -/
theorem degree_combine_lt (b : ρ → F') {P : ρ → F[X]} {k : ℕ} (hP : ∀ u, (P u).degree < k) :
    (combine b P).degree < k :=
  (degree_lt_iff_coeff_zero _ _).mpr fun i hi ↦ by
    rw [coeff_combine, show (fun u ↦ (P u).coeff i) = 0 from
      funext fun u ↦ (degree_lt_iff_coeff_zero _ _).mp (hP u) i hi, map_zero]

/-- The combination by a linearly independent family determines the tuple. -/
theorem combine_injective {b : ρ → F'} (hb : LinearIndependent F b) :
    Function.Injective (combine (F := F) b) := fun P Q h ↦ by
  ext u i
  exact congrFun (hb.fintypeLinearCombination_injective
    ((coeff_combine b P i).symm.trans (h ▸ coeff_combine b Q i))) u

/-- The combination of `Q₀ + s Q₁`. -/
theorem combine_add_C_mul (b : ρ → F') (Q₀ Q₁ : ρ → F[X]) (s : F) :
    combine b (fun u ↦ Q₀ u + C s * Q₁ u) =
      combine b Q₀ + C (algebraMap F F' s) * combine b Q₁ := by
  simp only [combine, Polynomial.map_add, Polynomial.map_mul, map_C, mul_add, sum_add_distrib,
    mul_sum]
  exact congrArg _ (sum_congr rfl fun u _ ↦ mul_left_comm _ _ _)

/-- **Descent of a combination**: a polynomial of degree below `k` over `F'` that takes, on a set
`S` of at least `k` points of `F`, the combination by a linearly independent `b` of the words `w`,
is the combination of a tuple of degree below `k` over `F` agreeing with `w` on `S`. -/
theorem exists_combine_eq {b : ρ → F'} (hb : LinearIndependent F b) (domain : ι ↪ F) {k : ℕ}
    {S : Finset ι} (hS : k ≤ S.card) (w : ρ → ι → F) {Q' : F'[X]} (hQ' : Q'.degree < k)
    (hev : ∀ x ∈ S, Q'.eval (algebraMap F F' (domain x)) =
      Fintype.linearCombination F b fun u ↦ w u x) :
    ∃ Q : ρ → F[X], (∀ u, (Q u).degree < k) ∧ combine b Q = Q' ∧
      ∀ u, ∀ x ∈ S, (Q u).eval (domain x) = w u x := by
  classical
  obtain ⟨T, hTS, rfl⟩ := exists_subset_card_eq hS
  have hinj : Set.InjOn (domain : ι → F) T := domain.injective.injOn
  have hdeg (u : ρ) : (Lagrange.interpolate T domain (w u)).degree < T.card :=
    Lagrange.degree_interpolate_lt _ hinj
  have heq : combine b (fun u ↦ Lagrange.interpolate T domain (w u)) = Q' :=
    eq_of_degrees_lt_of_eval_index_eq (v := fun x ↦ algebraMap F F' (domain x)) T
      (((algebraMap F F').injective.comp domain.injective).injOn) (degree_combine_lt b hdeg) hQ'
      fun x hx ↦ by
        rw [eval_combine, hev x (hTS hx)]
        simp only [Lagrange.eval_interpolate_at_node _ hinj hx]
  exact ⟨_, hdeg, heq, fun u x hx ↦ congrFun (hb.fintypeLinearCombination_injective
    ((eval_combine b _ _).symm.trans (heq ▸ hev x hx))) u⟩

/-- **The fold by exact line agreement over an extension, per agreement set**: if the code of
degree below `k` over an extension `F'` with a family of `|ρ|` elements linearly independent over
`F` has exact line agreement on the domain at a threshold `A ≥ k`, then outside at most `⌊B⌋₊`
challenges, a tuple of degree below `k` agreeing with the fold `(1 − s) f + s g` on a set of at
least `A` columns is the fold of a pair of degree below `k` agreeing with `(f, g)` on that set. -/
theorem exists_pair_of_lineExact_ext [DecidableEq F'] {b : ρ → F'} (hb : LinearIndependent F b)
    [Fintype ι] (domain : ι ↪ F) {k A : ℕ} {B : ℝ} (hkA : k ≤ A)
    (hline : ReedSolomon.LineExactAgreementBound
      (domain.trans ⟨algebraMap F F', (algebraMap F F').injective⟩) k A B)
    (f g : ρ → ι → F) :
    ∃ ex : Finset F, ex.card ≤ ⌊B⌋₊ ∧ ∀ s ∉ ex, ∀ (P : ρ → F[X]) (S : Finset ι),
      A ≤ S.card → (∀ u, (P u).degree < k) →
      (∀ u, ∀ x ∈ S, (P u).eval (domain x) = (1 - s) * f u x + s * g u x) →
      ∃ P₀ P₁ : ρ → F[X], (∀ u, (P₀ u).degree < k) ∧ (∀ u, (P₁ u).degree < k) ∧
        (∀ u, P u = (1 - C s) * P₀ u + C s * P₁ u) ∧
        ∀ u, ∀ x ∈ S, (P₀ u).eval (domain x) = f u x ∧ (P₁ u).eval (domain x) = g u x := by
  have hφ := (algebraMap F F').injective
  obtain ⟨ex', hcard, hgood⟩ := hline (fun x ↦ Fintype.linearCombination F b fun u ↦ f u x)
    (fun x ↦ Fintype.linearCombination F b fun u ↦ g u x - f u x)
  refine ⟨ex'.preimage _ hφ.injOn, (card_le_card_of_injOn _ (fun _ hs ↦ mem_preimage.mp hs)
    hφ.injOn).trans (Nat.le_floor hcard), fun s hs P S hS hP hagree ↦ ?_⟩
  rw [mem_preimage] at hs
  have hsub : S ⊆ ReedSolomon.polynomialAgreementSet
      (domain.trans ⟨algebraMap F F', hφ⟩)
      (fun x ↦ (Fintype.linearCombination F b fun u ↦ f u x) +
        algebraMap F F' s * Fintype.linearCombination F b fun u ↦ g u x - f u x)
      (combine b P) := fun x hx ↦ by
    rw [ReedSolomon.mem_polynomialAgreementSet]
    refine (eval_combine b P (domain x)).trans ?_
    rw [← Algebra.smul_def, ← map_smul, ← map_add]
    refine congrArg _ (funext fun u ↦ ?_)
    simp only [hagree u x hx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨Q₀', Q₁', hQ₀', hQ₁', hPeq, hset⟩ :=
    hgood _ hs _ (degree_combine_lt b hP) (hS.trans (card_le_card hsub))
  have hcommon : ∀ x ∈ S, Q₀'.eval (algebraMap F F' (domain x)) =
        (Fintype.linearCombination F b fun u ↦ f u x) ∧
      Q₁'.eval (algebraMap F F' (domain x)) =
        Fintype.linearCombination F b fun u ↦ g u x - f u x := fun x hx ↦ by
    have hmem := hsub hx
    rwa [hset, ReedSolomon.mem_commonPolynomialAgreementSet] at hmem
  obtain ⟨Q₀, hQ₀, rfl, hev₀⟩ := exists_combine_eq hb domain (hkA.trans hS) f hQ₀'
    fun x hx ↦ (hcommon x hx).1
  obtain ⟨Q₁, hQ₁, rfl, hev₁⟩ := exists_combine_eq hb domain (hkA.trans hS)
    (fun u x ↦ g u x - f u x) hQ₁' fun x hx ↦ (hcommon x hx).2
  have hP' := congrFun (combine_injective hb (hPeq.trans (combine_add_C_mul b Q₀ Q₁ s).symm))
  refine ⟨Q₀, fun u ↦ Q₀ u + Q₁ u, hQ₀, fun u ↦ (degree_add_le _ _).trans_lt
    (max_lt (hQ₀ u) (hQ₁ u)), fun u ↦ ?_, fun u x hx ↦ ⟨hev₀ u x hx, ?_⟩⟩
  · rw [hP' u]
    ring
  · rw [eval_add, hev₀ u x hx, hev₁ u x hx]
    ring

/-- **The fold of interleaved words by exact line agreement, per agreement set**: if the code of
degree below `k` has exact line agreement over every field at a threshold `A ≥ k`, then outside at
most `⌊B⌋₊` challenges, whatever the number of lanes, a tuple of degree below `k` agreeing with
the fold `(1 − s) f + s g` on a set of at least `A` columns is the fold of a pair of degree below
`k` agreeing with `(f, g)` on that set. -/
theorem exists_pair_of_lineExact_interleaved {F : Type u} [Field F] {ι : Type*} [Fintype ι]
    (domain : ι ↪ F) {k A : ℕ} {B : ℝ} (hkA : k ≤ A)
    (hline : ∀ (F' : Type u) [Field F'] [DecidableEq F'] (domain' : ι ↪ F'),
      ReedSolomon.LineExactAgreementBound domain' k A B)
    (f g : ρ → ι → F) :
    ∃ ex : Finset F, ex.card ≤ ⌊B⌋₊ ∧ ∀ s ∉ ex, ∀ (P : ρ → F[X]) (S : Finset ι),
      A ≤ S.card → (∀ u, (P u).degree < k) →
      (∀ u, ∀ x ∈ S, (P u).eval (domain x) = (1 - s) * f u x + s * g u x) →
      ∃ P₀ P₁ : ρ → F[X], (∀ u, (P₀ u).degree < k) ∧ (∀ u, (P₁ u).degree < k) ∧
        (∀ u, P u = (1 - C s) * P₀ u + C s * P₁ u) ∧
        ∀ u, ∀ x ∈ S, (P₀ u).eval (domain x) = f u x ∧ (P₁ u).eval (domain x) = g u x := by
  classical
  have hb := ((basisMonomials F).linearIndependent.map'
    (IsScalarTower.toAlgHom F F[X] (RatFunc F)).toLinearMap
    (LinearMap.ker_eq_bot.mpr (RatFunc.algebraMap_injective F))).comp _
    (Fin.val_injective.comp (Fintype.equivFin ρ).injective)
  exact exists_pair_of_lineExact_ext hb domain hkA (hline _ _) f g

end
end LeanVM.Protocol.Whir

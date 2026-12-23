/-
  LeanVM.Protocol.ToArkLib.GrandProductPoly

  The grand-product polynomial of a multiset of tuples under the multilinear fingerprint: it
  determines the multiset, padding leaves `1 − π_A(d)` or not, and two different multisets give
  equal values at few points of a finite field. Candidate for ArkLib.
-/

module

public import LeanVM.Protocol.ToCompPoly.Fingerprint
import ToMathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Grand products of multilinear fingerprints

A tuple is a table on `n` variables, and its fingerprint is its symbolic multilinear extension
`π_A(t)` (`fingerprintPoly`, `LeanVM.Protocol.ToCompPoly.Fingerprint`). The grand product of a
multiset `M` of tuples is `grandProductPoly M = Π_{t ∈ M} (X − π_A(t))`, a polynomial in the `n`
fingerprint variables and one more, `X`, indexed by `none`. A padding leaf is `1 − π_A(d)` for a
tuple `d` (`padLeafPoly`): what a padding row's leaf becomes when the row holds the tuple `p + d`,
`p` the public padding row's (`doc/leanvm/body/08-end-to-end-protocol.tex`, Proposition
`prop:pad`).

* Over an integral domain the polynomial determines the multiset, multiplicities included
  (`grandProductPoly_injective`): read as a polynomial in `X` over the fingerprint variables, it
  is monic and its roots are the fingerprints, and fingerprints determine their tuples. No bound
  relates the characteristic to the multiset's size.
* A padded product, padding leaves times a grand product, determines the grand product's
  multiset whatever the padding, provided slot `0` of every padding tuple is zero
  (`paddedProductPoly_eq`): the leaves `1 − π_A(d)` involve no `X` and have constant coefficient
  `1 − d_0 = 1`, so their product is a nonzero constant in `X`.
* Every factor has total degree at most `max 1 n`, so two different multisets of at most `cap`
  leaves differ by a nonzero polynomial of degree at most `max 1 n · cap`, which vanishes at no
  more than `max 1 n · cap · |F|^n` of the `|F|^(n+1)` points over a finite field `F`
  (`card_grandProduct_collision_le`, `card_paddedProduct_collision_le`, by VCVio's counting
  Schwartz-Zippel). The multisets are fixed before the point.

The product argument uses Mathlib's `Polynomial.roots_multiset_prod_X_sub_C`. Requested upstream
as [ArkLib #901](https://github.com/Verified-zkEVM/ArkLib/issues/901).
-/

namespace LeanVM.Protocol

open CompPoly CMlPolynomialEval

@[expose] public section

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The product in a separate univariate challenge over the fingerprint coefficient ring. -/
noncomputable def grandProductUnivariate (M : Multiset (CMlPolynomialEval R n)) :
    Polynomial (MvPolynomial (Fin n) R) :=
  (M.map fun t ↦ Polynomial.X - Polynomial.C (fingerprintPoly t)).prod

/-- The same grand product with the product and fingerprint challenges as separate variables. -/
noncomputable def grandProductPoly (M : Multiset (CMlPolynomialEval R n)) :
    MvPolynomial (Option (Fin n)) R :=
  (M.map fingerprintFactorPoly).prod

/-- A padding leaf, `1 − π_A(d)`, in the fingerprint variables of the joint ones: it involves no
`X`. -/
noncomputable def padLeafPoly (d : CMlPolynomialEval R n) : MvPolynomial (Option (Fin n)) R :=
  1 - MvPolynomial.rename some (fingerprintPoly d)

/-- The product of the padding leaves of a multiset of tuples. -/
noncomputable def padProductPoly (D : Multiset (CMlPolynomialEval R n)) :
    MvPolynomial (Option (Fin n)) R :=
  (D.map padLeafPoly).prod

/-- A grand product times padding leaves: a bus side whose padding rows differ from the public
padding row by the tuples of `D` (`doc/leanvm`, Proposition `prop:pad`). -/
noncomputable def paddedProductPoly (D M : Multiset (CMlPolynomialEval R n)) :
    MvPolynomial (Option (Fin n)) R :=
  padProductPoly D * grandProductPoly M

/-- Renaming by `some` lands in the constant coefficients of the polynomial in the variable
`none`. -/
private theorem optionEquivLeft_rename_some {R σ : Type*} [CommSemiring R]
    (p : MvPolynomial σ R) :
    MvPolynomial.optionEquivLeft R σ (MvPolynomial.rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- The joint-variable and univariate representations agree through the standard equivalence. -/
theorem optionEquivLeft_grandProductPoly (M : Multiset (CMlPolynomialEval R n)) :
    MvPolynomial.optionEquivLeft R (Fin n) (grandProductPoly M) = grandProductUnivariate M := by
  simp [grandProductPoly, grandProductUnivariate, map_multiset_prod, Multiset.map_map,
    Function.comp_def, fingerprintFactorPoly, optionEquivLeft_rename_some]

/-- Evaluation of the symbolic grand product is the actual product of fingerprint factors. -/
theorem eval₂_grandProductPoly {S : Type*} [CommRing S] (M : Multiset (CMlPolynomialEval R n))
    (φ : R →+* S) (z : Vector S n) (β : S) :
    MvPolynomial.eval₂ φ (fun i ↦ i.elim β (fun j ↦ z[j])) (grandProductPoly M) =
      (M.map fun t ↦ β - eval₂Mle t φ z).prod := by
  change MvPolynomial.eval₂Hom φ (fun i ↦ i.elim β (fun j ↦ z[j])) (grandProductPoly M) = _
  simp only [grandProductPoly, map_multiset_prod, Multiset.map_map, Function.comp_def,
    MvPolynomial.coe_eval₂Hom, eval₂_fingerprintFactorPoly]

/-- Evaluation of the padding leaves is the product of `1 − π_z(d)`. -/
theorem eval₂_padProductPoly {S : Type*} [CommRing S] (D : Multiset (CMlPolynomialEval R n))
    (φ : R →+* S) (z : Vector S n) (β : S) :
    MvPolynomial.eval₂ φ (fun i ↦ i.elim β (fun j ↦ z[j])) (padProductPoly D) =
      (D.map fun d ↦ (1 : S) - eval₂Mle d φ z).prod := by
  change MvPolynomial.eval₂Hom φ (fun i ↦ i.elim β (fun j ↦ z[j])) (padProductPoly D) = _
  simp only [padProductPoly, padLeafPoly, map_multiset_prod, Multiset.map_map, Function.comp_def,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_one,
    MvPolynomial.eval₂_rename]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun d _ ↦ by
    rw [show (fun x : Fin n ↦ (some x).elim β (fun j ↦ z[j])) = (fun j ↦ z[j]) from rfl,
      eval₂_fingerprintPoly])

/-- Grand products commute with coefficient maps, including noninjective maps. -/
theorem map_grandProductPoly {S : Type*} [CommRing S] (φ : R →+* S)
    (M : Multiset (CMlPolynomialEval R n)) :
    MvPolynomial.map φ (grandProductPoly M) =
      grandProductPoly (M.map (CMlPolynomialEval.map φ)) := by
  simp [grandProductPoly, map_multiset_prod, Multiset.map_map, Function.comp_def,
    fingerprintFactorPoly, MvPolynomial.map_rename, map_fingerprintPoly]

/-- Padding leaves commute with coefficient maps. -/
theorem map_padProductPoly {S : Type*} [CommRing S] (φ : R →+* S)
    (D : Multiset (CMlPolynomialEval R n)) :
    MvPolynomial.map φ (padProductPoly D) = padProductPoly (D.map (CMlPolynomialEval.map φ)) := by
  simp [padProductPoly, padLeafPoly, map_multiset_prod, Multiset.map_map, Function.comp_def,
    MvPolynomial.map_rename, map_fingerprintPoly]

/-- An injective coefficient embedding preserves the complete multiset of tuples. -/
theorem map_tupleMultiset_injective {S : Type*} [CommRing S] (φ : R →+* S)
    (hφ : Function.Injective φ) :
    Function.Injective (Multiset.map (CMlPolynomialEval.map (n := n) φ)) :=
  Multiset.map_injective fun _ _ h ↦ (Vector.map_inj_right fun _ _ h ↦ hφ h).mp h

/-- Every tuple contributes at most `max 1 n` to the joint total degree. -/
theorem totalDegree_grandProductPoly (M : Multiset (CMlPolynomialEval R n)) :
    (grandProductPoly M).totalDegree ≤ max 1 n * M.card := by
  refine (MvPolynomial.totalDegree_multiset_prod _).trans ?_
  simp only [Multiset.map_map, Function.comp_def]
  simpa [Nat.mul_comm] using Multiset.sum_le_card_nsmul
    (M.map fun t ↦ (fingerprintFactorPoly t).totalDegree) (max 1 n)
    (by simpa using fun t (_ : t ∈ M) ↦ totalDegree_fingerprintFactorPoly t)

/-- Every padding leaf contributes at most `max 1 n` to the joint total degree. -/
theorem totalDegree_padProductPoly (D : Multiset (CMlPolynomialEval R n)) :
    (padProductPoly D).totalDegree ≤ max 1 n * D.card := by
  refine (MvPolynomial.totalDegree_multiset_prod _).trans ?_
  have hleaf : ∀ d : CMlPolynomialEval R n, (padLeafPoly d).totalDegree ≤ max 1 n := fun d ↦
    (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_one).trans_le
      (Nat.zero_le _))
      (((MvPolynomial.totalDegree_rename_le _ _).trans (totalDegree_fingerprintPoly d)).trans
        (le_max_right _ _)))
  simp only [Multiset.map_map, Function.comp_def]
  simpa [Nat.mul_comm] using Multiset.sum_le_card_nsmul
    (D.map fun d ↦ (padLeafPoly d).totalDegree) (max 1 n)
    (by simpa using fun d (_ : d ∈ D) ↦ hleaf d)

/-- A padded product has total degree at most `max 1 n` per leaf, padding or not. -/
theorem totalDegree_paddedProductPoly (D M : Multiset (CMlPolynomialEval R n)) :
    (paddedProductPoly D M).totalDegree ≤ max 1 n * (D.card + M.card) :=
  (MvPolynomial.totalDegree_mul _ _).trans (by
    rw [Nat.mul_add]
    exact Nat.add_le_add (totalDegree_padProductPoly D) (totalDegree_grandProductPoly M))

section Domain

variable [IsDomain R]

/-- The roots are exactly the fingerprints, with their natural multiplicities. -/
theorem roots_grandProductUnivariate (M : Multiset (CMlPolynomialEval R n)) :
    (grandProductUnivariate M).roots = M.map fingerprintPoly := by
  have h := Polynomial.roots_multiset_prod_X_sub_C (M.map fingerprintPoly)
  simpa only [Multiset.map_map, Function.comp_def, grandProductUnivariate] using h

/-- Symbolic grand products determine tuple multisets in every characteristic. -/
theorem grandProductPoly_injective :
    Function.Injective (grandProductPoly (R := R) (n := n)) := by
  intro M N h
  have hu := congrArg (MvPolynomial.optionEquivLeft R (Fin n)) h
  rw [optionEquivLeft_grandProductPoly, optionEquivLeft_grandProductPoly] at hu
  have hr := congrArg Polynomial.roots hu
  rw [roots_grandProductUnivariate, roots_grandProductUnivariate] at hr
  exact Multiset.map_injective fingerprintPoly_injective hr

/-- Distinct multisets yield a nonzero difference polynomial without a cardinality premise. -/
theorem grandProduct_difference_ne_zero {M N : Multiset (CMlPolynomialEval R n)} (h : M ≠ N) :
    grandProductPoly M - grandProductPoly N ≠ 0 :=
  fun hz ↦ h (grandProductPoly_injective (sub_eq_zero.mp hz))

/-- The padding leaves are a nonzero constant in `X` when slot `0` of every padding tuple is zero:
each then has constant coefficient `1`. -/
private theorem optionEquivLeft_padProductPoly {D : Multiset (CMlPolynomialEval R n)}
    (hD : ∀ d ∈ D, d[0]'(Nat.two_pow_pos n) = 0) :
    MvPolynomial.optionEquivLeft R (Fin n) (padProductPoly D) =
        Polynomial.C (D.map fun d ↦ 1 - fingerprintPoly d).prod ∧
      (D.map fun d ↦ 1 - fingerprintPoly d).prod ≠ 0 := by
  refine ⟨?_, Multiset.prod_ne_zero fun h0 ↦ ?_⟩
  · simp [padProductPoly, padLeafPoly, map_multiset_prod, Multiset.map_map, Function.comp_def,
      optionEquivLeft_rename_some]
  · obtain ⟨d, hd, h0⟩ := Multiset.mem_map.mp h0
    have := congrArg MvPolynomial.constantCoeff h0
    rw [map_sub, map_one, constantCoeff_fingerprintPoly, hD d hd, sub_zero, map_zero] at this
    exact one_ne_zero this

/-- **Padded grand products determine their tuples** (`doc/leanvm`, Proposition `prop:pad`): when
slot `0` of every padding tuple is zero, equal padded products have equal multisets of tuples,
whatever the padding. As a polynomial in `X`, a padded product is a nonzero constant times the
grand product, so it has the same roots. -/
theorem paddedProductPoly_eq {D D' M N : Multiset (CMlPolynomialEval R n)}
    (hD : ∀ d ∈ D, d[0]'(Nat.two_pow_pos n) = 0) (hD' : ∀ d ∈ D', d[0]'(Nat.two_pow_pos n) = 0)
    (h : paddedProductPoly D M = paddedProductPoly D' N) : M = N := by
  have hu := congrArg (MvPolynomial.optionEquivLeft R (Fin n)) h
  simp only [paddedProductPoly, map_mul, (optionEquivLeft_padProductPoly hD).1,
    (optionEquivLeft_padProductPoly hD').1, optionEquivLeft_grandProductPoly] at hu
  have hr := congrArg Polynomial.roots hu
  rw [Polynomial.roots_C_mul _ (optionEquivLeft_padProductPoly hD).2,
    Polynomial.roots_C_mul _ (optionEquivLeft_padProductPoly hD').2,
    roots_grandProductUnivariate, roots_grandProductUnivariate] at hr
  exact Multiset.map_injective fingerprintPoly_injective hr

end Domain

/-- A common cardinality cap bounds the degree of the difference; the cardinalities may differ. -/
theorem totalDegree_grandProduct_difference_le (M N : Multiset (CMlPolynomialEval R n)) {cap : ℕ}
    (hM : M.card ≤ cap) (hN : N.card ≤ cap) :
    (grandProductPoly M - grandProductPoly N).totalDegree ≤ max 1 n * cap :=
  (MvPolynomial.totalDegree_sub _ _).trans (max_le
    ((totalDegree_grandProductPoly M).trans (Nat.mul_le_mul_left _ hM))
    ((totalDegree_grandProductPoly N).trans (Nat.mul_le_mul_left _ hN)))

section FiniteField

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- Two different multisets of at most `cap` tuples have grand products that agree at no more
than `max 1 n · cap · |F|^n` of the `|F|^(n+1)` points. -/
theorem card_grandProduct_collision_le (M N : Multiset (CMlPolynomialEval F n)) (hne : M ≠ N)
    {cap : ℕ} (hM : M.card ≤ cap) (hN : N.card ≤ cap) :
    (Finset.univ.filter fun x : Option (Fin n) → F ↦
      MvPolynomial.eval x (grandProductPoly M) = MvPolynomial.eval x (grandProductPoly N)).card ≤
      max 1 n * cap * Fintype.card F ^ n := by
  have h := MvPolynomial.card_zeros_le_of_totalDegree_le
    (grandProductPoly M - grandProductPoly N) (grandProduct_difference_ne_zero hne)
    (totalDegree_grandProduct_difference_le M N hM hN)
  simpa only [MvPolynomial.eval_sub, sub_eq_zero, Fintype.card_option, Fintype.card_fin,
    Nat.add_sub_cancel] using h

/-- **Proposition `prop:pad`, counting form**: two sides with different multisets of tuples and
at most `cap` leaves each, padding included, every padding tuple zero in slot `0`, have padded
products that agree at no more than `max 1 n · cap · |F|^n` of the `|F|^(n+1)` points, whatever
the padding otherwise. -/
theorem card_paddedProduct_collision_le {D D' M N : Multiset (CMlPolynomialEval F n)}
    (hD : ∀ d ∈ D, d[0]'(Nat.two_pow_pos n) = 0) (hD' : ∀ d ∈ D', d[0]'(Nat.two_pow_pos n) = 0)
    (hne : M ≠ N) {cap : ℕ} (hM : D.card + M.card ≤ cap) (hN : D'.card + N.card ≤ cap) :
    (Finset.univ.filter fun x : Option (Fin n) → F ↦
      MvPolynomial.eval x (paddedProductPoly D M) =
        MvPolynomial.eval x (paddedProductPoly D' N)).card ≤
      max 1 n * cap * Fintype.card F ^ n := by
  have hd : paddedProductPoly D M - paddedProductPoly D' N ≠ 0 :=
    fun hz ↦ hne (paddedProductPoly_eq hD hD' (sub_eq_zero.mp hz))
  have hdeg : (paddedProductPoly D M - paddedProductPoly D' N).totalDegree ≤ max 1 n * cap :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((totalDegree_paddedProductPoly D M).trans (Nat.mul_le_mul_left _ hM))
      ((totalDegree_paddedProductPoly D' N).trans (Nat.mul_le_mul_left _ hN)))
  have h := MvPolynomial.card_zeros_le_of_totalDegree_le _ hd hdeg
  simpa only [MvPolynomial.eval_sub, sub_eq_zero, Fintype.card_option, Fintype.card_fin,
    Nat.add_sub_cancel] using h

end FiniteField

end
end LeanVM.Protocol

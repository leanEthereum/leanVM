/-
  LeanVM.Protocol.Fingerprint

  The fingerprint of a bus tuple and the product of one side of the bus at the challenges
  `(a, β)`, with the two facts the bus rests on: the product polynomial determines the multiset
  of tuples (Lemma 5.2), and unequal multisets of at most `N` tuples give equal products at no
  more than a `4·N / |E|` fraction of the challenges (Theorem 5.1), padding leaves or not
  (Proposition `prop:pad`).
-/

module

public import Common.FieldLaws
public import Spec.Field
public import LeanVM.Protocol.ToArkLib.GrandProductPoly
public import Mathlib.Basic.ENNReal.Inv

/-!
# Fingerprints and the products of the bus

Specification §5.2 (`doc/leanvm/body/05-arithmetization.tex`, "Fingerprint" to the proof of
Theorem `th:product_check`; the verifier's `crates/verifier/src/bus.rs`,
`verify_bus_balance`, and the prover's `crates/lean_vm_core/src/leaf.rs`). A bus tuple is sixteen
elements of `K`, weighed slot by slot: with weights `α ∈ E^16` a tuple `t` has the fingerprint
`π_α(t) = Σ_{ι<16} α_ι·t_ι` (`fingerprint`). The verifier draws `a ∈ E^4` and weighs slot `ι` by
`eq(a, ι)`, the bits of `ι` low first (`eqWeights`), so that `π(t)` is the tuple read as a table on
four variables and evaluated at `a` (`fingerprint_eqWeights`). It then draws `β ∈ E`, and a side of
the bus with the multiset `P` of tuples has the product `Π_{t ∈ P} (β − π_α(t))` (`sideProduct`).

Over the five formal variables `A_0, …, A_3, X` the product at the weights `eq(a, ·)` is the
polynomial `Π_P = grandProductPoly P` of `LeanVM.Protocol.ToArkLib.GrandProductPoly`, with
coefficients in `K`; `sideProduct` is its value at `(a, β)` (`sideProduct_eq_eval₂`).

* Lemma 5.2 (`sideProduct_poly_eq_iff`): `Π_P = Π_Q` exactly when `P = Q`, multiplicities
  included: the `eq(A, ι)` are linearly independent, so distinct tuples give distinct, monic,
  degree-one factors in `X`, and unique factorization recovers `P`.
* Theorem 5.1 (`card_sideProduct_collision_le`): for `P ≠ Q` of at most `N` tuples each, at most
  `4·N·|E|^4` of the `|E|^5` challenges give equal products, a `4·N / |E|` fraction
  (`sideProduct_collision_ratio_le`): each factor `β − π(t)` has total degree at most four in
  `(a, β)`, `π` being multilinear in the four coordinates of `a`. The multisets are fixed before
  the challenge is drawn.
* Proposition `prop:pad` (`card_paddedSideProduct_collision_le`): a padding row of a flush block
  holding the tuple `t` while the public padding row `p` flushes `t(p)` has the leaf
  `(β − π_α(t)) + 1 − (β − π_α(t(p))) = 1 − π_α(t − t(p))` (`padLeaf_eq`), independent of `β`.
  Slot `0` of a flushed tuple is its flush's domain separator, a constant, so `d = t − t(p)` is
  zero there, and the constant coefficient of `1 − π(d)` as a polynomial in `a` is `1 − d_0 = 1`:
  the leaf is a nonzero polynomial whatever the row holds. A side whose padding rows differ from
  the public one by the tuples `D` has the product `Π_P(a, β) · Π_{d ∈ D}(1 − π(d))`
  (`padProduct`); two such sides with `P ≠ Q` and at most `N` leaves each collide at no more than
  the same `4·N·|E|^4` challenges, whatever the padding otherwise.

The count tree is not fingerprinted: it weighs its count cells alone, at `β = 0`
(`bus.rs`, `N_TREES`), and its root `R_c ≠ 0` forces every executed count to be nonzero whatever
its padding leaves (`08-end-to-end-protocol.tex`, after Proposition `prop:pad`).

Counts are `Nat.card`s, so no enumeration of `E` is assumed. Written from the specification.
-/

namespace LeanVM.Protocol

open LeanVM.Parameters CompPoly CMlPolynomialEval
open scoped ENNReal

@[expose] public section

/-- The fingerprint's weights: `α_ι` for the sixteen slots `ι`, the bits of `ι` low first. -/
def fingerprintWeights (α : Fin 16 → E) : Vector E 16 := Vector.ofFn α

/-- The fingerprint of a bus tuple (§5.2): `π_α(t) = Σ_{ι<16} α_ι·t_ι`. -/
def fingerprint (α : Fin 16 → E) (t : Vector K 16) : E :=
  let w := fingerprintWeights α
  ∑ i : Fin 16, w[i.val] * ofK t[i]

/-- The weights the verifier draws (§5.2): slot `ι` weighs `eq(a, ι)`, the bits of `ι` low first,
CompPoly's `lagrangeBasis` at `a`. -/
def eqWeights (a : Fin 4 → E) : Fin 16 → E := Vector.get (lagrangeBasis (Vector.ofFn a))

/-- At the weights `eq(a, ·)` the fingerprint is the extension of the tuple, read as a table on
four variables, at `a`. -/
theorem fingerprint_eqWeights (a : Fin 4 → E) (t : Vector K 16) :
    fingerprint (eqWeights a) t = eval₂Mle (n := 4) t (algebraMap K E) (Vector.ofFn a) := by
  rw [eval₂Mle, evalMle_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [fingerprintWeights, eqWeights, CMlPolynomialEval.map, Fin.getElem_fin,
    Vector.getElem_ofFn, Vector.getElem_map, Vector.get_eq_getElem]
  exact mul_comm _ _

/-- At the weights `eq(a, ·)` the fingerprint is the value at `a` of the tuple's symbolic
fingerprint. -/
theorem fingerprint_eq_eval₂ (a : Fin 4 → E) (t : Vector K 16) :
    fingerprint (eqWeights a) t =
      MvPolynomial.eval₂ (algebraMap K E) a (fingerprintPoly (n := 4) t) := by
  rw [fingerprint_eqWeights, ← eval₂_fingerprintPoly]
  exact congrArg (MvPolynomial.eval₂ _ · _) (funext fun j ↦ by simp)

/-- The fingerprint of a slotwise difference is the difference of the fingerprints: `π_α` is
linear. -/
theorem fingerprint_sub (α : Fin 16 → E) (a b : Vector K 16) :
    fingerprint α (Vector.ofFn fun i ↦ a[i] - b[i]) = fingerprint α a - fingerprint α b := by
  simp only [fingerprint, Fin.getElem_fin, Vector.getElem_ofFn, ← Finset.sum_sub_distrib,
    ← mul_sub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change _ * algebraMap K E _ = _ * (algebraMap K E _ - algebraMap K E _)
  rw [map_sub]

/-- **A padding row's leaf** (Proposition `prop:pad`): the leaf `β − π_α(t)` of the row's tuple
`t`, plus `1 − (β − π_α(t(p)))` for the public padding row `p`, is `1 − π_α(t − t(p))`, whatever
`β`. -/
theorem padLeaf_eq (α : Fin 16 → E) (β : E) (t tp : Vector K 16) :
    β - fingerprint α t + (1 - (β - fingerprint α tp)) =
      1 - fingerprint α (Vector.ofFn fun i ↦ t[i] - tp[i]) := by
  rw [fingerprint_sub]
  ring

/-- The product of one side of the bus at the weights `α` and `β`: `Π_{t ∈ P} (β − π_α(t))`. -/
def sideProduct (α : Fin 16 → E) (β : E) (P : Multiset (Vector K 16)) : E :=
  (P.map fun t ↦ β - fingerprint α t).prod

/-- The product of a side's padding leaves `1 − π_α(d)`, `d` a padding row's tuple minus the
public padding row's (Proposition `prop:pad`). -/
def padProduct (α : Fin 16 → E) (D : Multiset (Vector K 16)) : E :=
  (D.map fun d ↦ 1 - fingerprint α d).prod

/-- The point of `(a, β)` in the joint variables: `A_i ↦ a_i`, `X ↦ β`. -/
private def challengeEquiv : (Fin 4 → E) × E ≃ (Option (Fin 4) → E) where
  toFun ab := fun i ↦ i.elim ab.2 ab.1
  invFun x := (fun i ↦ x (some i), x none)
  left_inv _ := rfl
  right_inv x := funext fun i ↦ by cases i <;> rfl

/-- The joint point of `(a, β)` is `a`'s coordinates and `β`. -/
private theorem elim_ofFn (a : Fin 4 → E) (β : E) :
    (fun i : Option (Fin 4) ↦ i.elim β fun j ↦ (Vector.ofFn a)[j]) = fun i ↦ i.elim β a :=
  funext fun i ↦ by cases i <;> simp

/-- The product is the value at `(a, β)` of the product polynomial. -/
theorem sideProduct_eq_eval₂ (a : Fin 4 → E) (β : E) (P : Multiset (Vector K 16)) :
    sideProduct (eqWeights a) β P =
      MvPolynomial.eval₂ (algebraMap K E) (fun i ↦ i.elim β a) (grandProductPoly (n := 4) P) := by
  rw [← elim_ofFn, eval₂_grandProductPoly, sideProduct]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun t _ ↦ by rw [fingerprint_eqWeights])

/-- The padding product is the value at `(a, β)` of the padding leaves' polynomial. -/
theorem padProduct_eq_eval₂ (a : Fin 4 → E) (β : E) (D : Multiset (Vector K 16)) :
    padProduct (eqWeights a) D =
      MvPolynomial.eval₂ (algebraMap K E) (fun i ↦ i.elim β a) (padProductPoly (n := 4) D) := by
  rw [← elim_ofFn, eval₂_padProductPoly, padProduct]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun d _ ↦ by rw [fingerprint_eqWeights])

/-- **Lemma 5.2**: the product polynomial determines the multiset of tuples. -/
theorem sideProduct_poly_eq_iff (P Q : Multiset (Vector K 16)) :
    grandProductPoly (n := 4) P = grandProductPoly (n := 4) Q ↔ P = Q :=
  ⟨fun h ↦ grandProductPoly_injective h, congrArg _⟩

/-- **Proposition `prop:pad`, counting form**: two sides whose tuples `P ≠ Q` come with padding
leaves `1 − π(d)` for the tuples of `D` and `D'`, each zero in slot `0`, and at most `N` leaves
each, have equal products at no more than `4·N·|E|^4` challenges `(a, β)`. -/
theorem card_paddedSideProduct_collision_le {P Q D D' : Multiset (Vector K 16)} (hne : P ≠ Q)
    (hD : ∀ d ∈ D, d[0] = 0) (hD' : ∀ d ∈ D', d[0] = 0) {N : ℕ}
    (hP : D.card + P.card ≤ N) (hQ : D'.card + Q.card ≤ N) :
    Nat.card {ab : (Fin 4 → E) × E //
      sideProduct (eqWeights ab.1) ab.2 P * padProduct (eqWeights ab.1) D =
        sideProduct (eqWeights ab.1) ab.2 Q * padProduct (eqWeights ab.1) D'} ≤
      4 * N * Nat.card E ^ 4 := by
  classical
  let := Fintype.ofFinite E
  let φ := algebraMap K E
  let mp := Multiset.map (CMlPolynomialEval.map (n := 4) φ)
  have hne' : mp P ≠ mp Q := fun h ↦ hne (map_tupleMultiset_injective φ φ.injective h)
  have hz (W : Multiset (Vector K 16)) (hW : ∀ d ∈ W, d[0] = 0) :
      ∀ d ∈ mp W, d[0]'(Nat.two_pow_pos 4) = 0 := fun d hd ↦ by
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp hd
    simp only [CMlPolynomialEval.map, Vector.getElem_map]
    rw [hW e he, map_zero]
  have hval (ab : (Fin 4 → E) × E) (M W : Multiset (Vector K 16)) :
      sideProduct (eqWeights ab.1) ab.2 M * padProduct (eqWeights ab.1) W =
        MvPolynomial.eval (challengeEquiv ab) (paddedProductPoly (mp W) (mp M)) := by
    rw [sideProduct_eq_eval₂ _ ab.2, padProduct_eq_eval₂ _ ab.2, paddedProductPoly,
      MvPolynomial.eval_mul, ← map_grandProductPoly, ← map_padProductPoly,
      MvPolynomial.eval_map, MvPolynomial.eval_map, mul_comm]
    rfl
  have hcount := card_paddedProduct_collision_le (hz D hD) (hz D' hD') hne' (cap := N)
    (by simpa [mp] using hP) (by simpa [mp] using hQ)
  rw [Nat.card_congr (challengeEquiv.subtypeEquiv (q := fun x ↦
      MvPolynomial.eval x (paddedProductPoly (mp D) (mp P)) =
        MvPolynomial.eval x (paddedProductPoly (mp D') (mp Q)))
      fun ab ↦ by rw [hval, hval]),
    Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.card_eq_fintype_card]
  exact hcount.trans_eq (by norm_num)

/-- **Theorem 5.1, counting form**: two different multisets of at most `N` tuples each have
equal products at no more than `4·N·|E|^4` challenges `(a, β)`. -/
theorem card_sideProduct_collision_le {P Q : Multiset (Vector K 16)} (hne : P ≠ Q) {N : ℕ}
    (hP : P.card ≤ N) (hQ : Q.card ≤ N) :
    Nat.card {ab : (Fin 4 → E) × E //
      sideProduct (eqWeights ab.1) ab.2 P = sideProduct (eqWeights ab.1) ab.2 Q} ≤
      4 * N * Nat.card E ^ 4 := by
  have h := card_paddedSideProduct_collision_le (D := 0) (D' := 0) hne (by simp) (by simp)
    (by simpa using hP) (by simpa using hQ)
  simpa [padProduct] using h

/-- **Theorem 5.1**: two different multisets of at most `N` tuples each have equal products at
a `4·N / |E|` fraction of the challenges `(a, β)` at most. -/
theorem sideProduct_collision_ratio_le {P Q : Multiset (Vector K 16)} (hne : P ≠ Q) {N : ℕ}
    (hP : P.card ≤ N) (hQ : Q.card ≤ N) :
    (Nat.card {ab : (Fin 4 → E) × E //
        sideProduct (eqWeights ab.1) ab.2 P = sideProduct (eqWeights ab.1) ab.2 Q} : ℝ≥0∞) /
      (Nat.card ((Fin 4 → E) × E) : ℝ≥0∞) ≤ (4 * N : ℕ) / (Nat.card E : ℝ≥0∞) := by
  have hc : Nat.card ((Fin 4 → E) × E) = Nat.card E * Nat.card E ^ 4 := by
    simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
    ring
  have hpos : Nat.card E ≠ 0 := Nat.card_pos.ne'
  have hE' : (Nat.card E : ℝ≥0∞) ^ 4 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hpos)
  have hT : (Nat.card E : ℝ≥0∞) ^ 4 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)
  rw [hc, Nat.cast_mul, Nat.cast_pow]
  calc _ ≤ ((4 * N * Nat.card E ^ 4 : ℕ) : ℝ≥0∞) /
        ((Nat.card E : ℝ≥0∞) * (Nat.card E : ℝ≥0∞) ^ 4) := by
        gcongr
        exact_mod_cast card_sideProduct_collision_le hne hP hQ
    _ = (4 * N : ℕ) / (Nat.card E : ℝ≥0∞) := by
        rw [Nat.cast_mul (4 * N), Nat.cast_pow, ENNReal.mul_div_mul_right _ _ hE' hT]

end
end LeanVM.Protocol

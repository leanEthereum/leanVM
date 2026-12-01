module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Tactic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import ArkLib.Data.Polynomial.FrobeniusContraction
public import ArkLib.Data.Polynomial.FractionFieldResultant
public import ArkLib.Data.Polynomial.ResultantDegree
public import ArkLib.Data.Polynomial.ResultantSpecialization
public import Mathlib.FieldTheory.Perfect
public import LeanVM.Protocol.ToArkLib.Whir.AffineCombinerFactor
public import LeanVM.Protocol.ToArkLib.Whir.AffineCombinerDefs
public import LeanVM.Protocol.ToArkLib.Whir.AffineCombinerCore
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Dimension.Free
public import LeanVM.Protocol.ToArkLib.Whir.AffineCombinerParams
public import Mathlib.Algebra.MvPolynomial.Basic
public import ArkLib.Data.Polynomial.UniversalHenselNumerator
public import ArkLib.ToMathlib.RingTheory.Nullstellensatz.AgreementIncidence
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

-- LeanVM/Protocol/ToArkLib/Whir/AffineCombinerTrivariate.lean
section

/-!
# Trivariate polynomials as nested polynomials

`trivEquiv L : MvPolynomial (Fin 3) L ≃ₐ[L] L[X][Y][Z]` sends the variables `0, 1, 2` (`X, Y, Z`)
to `C (C X)`, `C X` and `X`: `Z` is the outer variable, `Y` the middle one, `X` the inner one.

* `coeff_trivEquiv`: `((Q.coeff m₂).coeff m₁).coeff m₀ = coeff m Q`;
* `trivEval x y z`: substituting `x, y, z ∈ L[X]`, and `trivEval_trivEquiv`:
  `trivEval x y z (trivEquiv Q) = Q(x, y, z)`;
* `trivEquiv_pderiv`: the `Z`-derivative is the outer derivative.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Polynomial

@[expose] public section

variable (L : Type*) [Field L]

/-- `L[X]` as `MvPolynomial (Fin 1) L`. -/
noncomputable def triv1 : MvPolynomial (Fin 1) L ≃ₐ[L] L[X] :=
  (MvPolynomial.finSuccEquiv L 0).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.isEmptyAlgEquiv L (Fin 0)))

/-- `L[Y, X]` (variables `0, 1`) as `L[X][Y]`. -/
noncomputable def triv2 : MvPolynomial (Fin 2) L ≃ₐ[L] L[X][X] :=
  (MvPolynomial.finSuccEquiv L 1).trans (Polynomial.mapAlgEquiv (triv1 L))

/-- **`L[X, Y, Z]` as `L[X][Y][Z]`.** -/
noncomputable def trivEquiv : MvPolynomial (Fin 3) L ≃ₐ[L] L[X][X][X] :=
  (MvPolynomial.renameEquiv L (Equiv.swap 0 2)).trans
    ((MvPolynomial.finSuccEquiv L 2).trans (Polynomial.mapAlgEquiv (triv2 L)))

variable {L}

@[simp] theorem triv1_X : triv1 L (MvPolynomial.X 0) = X := by
  rw [triv1, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero, coe_mapAlgEquiv, map_X]

@[simp] theorem trivEquiv_X_two : trivEquiv L (MvPolynomial.X 2) = X := by
  rw [trivEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
    Equiv.swap_apply_right, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero,
    coe_mapAlgEquiv, map_X]

@[simp] theorem triv2_X_zero : triv2 L (MvPolynomial.X 0) = X := by
  rw [triv2, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_zero, coe_mapAlgEquiv, map_X]

@[simp] theorem triv2_X_one : triv2 L (MvPolynomial.X 1) = C X := by
  rw [triv2, AlgEquiv.trans_apply, show (1 : Fin 2) = Fin.succ 0 from rfl,
    MvPolynomial.finSuccEquiv_X_succ, coe_mapAlgEquiv, map_C]
  exact congrArg C triv1_X

@[simp] theorem trivEquiv_X_one : trivEquiv L (MvPolynomial.X 1) = C X := by
  have h : (Equiv.swap (0 : Fin 3) 2) 1 = Fin.succ 0 := by decide
  rw [trivEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, h,
    AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_succ, coe_mapAlgEquiv, map_C]
  exact congrArg C triv2_X_zero

@[simp] theorem trivEquiv_X_zero : trivEquiv L (MvPolynomial.X 0) = C (C X) := by
  have h : (Equiv.swap (0 : Fin 3) 2) 0 = Fin.succ 1 := by decide
  rw [trivEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X, h,
    AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_X_succ, coe_mapAlgEquiv, map_C]
  exact congrArg C triv2_X_one

@[simp] theorem trivEquiv_C (c : L) : trivEquiv L (MvPolynomial.C c) = C (C (C c)) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl

/-- The image of a monomial. -/
theorem trivEquiv_monomial (m : Fin 3 →₀ ℕ) (c : L) :
    trivEquiv L (MvPolynomial.monomial m c) =
      C (C (C c * X ^ m 0) * X ^ m 1) * X ^ m 2 := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow, trivEquiv_C,
    trivEquiv_X_zero, trivEquiv_X_one, trivEquiv_X_two]
  simp only [C_mul, C_pow]
  ring

/-- **The coefficients of the nested form.** -/
theorem coeff_trivEquiv (Q : MvPolynomial (Fin 3) L) (m : Fin 3 →₀ ℕ) :
    (((trivEquiv L Q).coeff (m 2)).coeff (m 1)).coeff (m 0) = Q.coeff m := by
  induction Q using MvPolynomial.induction_on' with
  | monomial n c =>
    rw [trivEquiv_monomial, MvPolynomial.coeff_monomial, coeff_C_mul_X_pow,
      apply_ite (fun p : L[X][X] ↦ p.coeff (m 1)), coeff_C_mul_X_pow, coeff_zero,
      apply_ite (fun p : L[X] ↦ p.coeff (m 0)), apply_ite (fun p : L[X] ↦ p.coeff (m 0)),
      coeff_C_mul_X_pow]
    have hiff : n = m ↔ (m 2 = n 2 ∧ m 1 = n 1 ∧ m 0 = n 0) :=
      ⟨fun h ↦ by subst h; simp, fun ⟨a, b, c⟩ ↦ by ext i; fin_cases i <;> simp [a, b, c]⟩
    by_cases h : n = m
    · obtain ⟨a, b, c'⟩ := hiff.mp h
      simp [a, b, c', h]
    · have := mt hiff.mpr h
      split_ifs <;> simp_all
  | add p q hp hq => simp [hp, hq]

/-- Substituting `x, y, z ∈ L[X]` for the inner, middle and outer variables. -/
noncomputable def trivEval (x y z : L[X]) : L[X][X][X] →+* L[X] :=
  eval₂RingHom (eval₂RingHom (eval₂RingHom C x) y) z

/-- **Evaluation through the nested form**: `trivEval x y z (trivEquiv Q) = Q(x, y, z)`. -/
theorem trivEval_trivEquiv (x y z : L[X]) (Q : MvPolynomial (Fin 3) L) :
    trivEval x y z (trivEquiv L Q) = MvPolynomial.aeval ![x, y, z] Q := by
  have : (trivEval x y z).comp (trivEquiv L).toRingHom =
      (MvPolynomial.aeval (R := L) ![x, y, z]).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c ↦ ?_) (fun i ↦ ?_)
    · simp [trivEval]
    · fin_cases i <;> simp [trivEval]
  exact congrArg (fun φ : MvPolynomial (Fin 3) L →+* L[X] ↦ φ Q) this

/-- **The `Z`-derivative** is the outer derivative of the nested form. -/
theorem trivEquiv_pderiv (Q : MvPolynomial (Fin 3) L) :
    trivEquiv L (MvPolynomial.pderiv 2 Q) = derivative (trivEquiv L Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hp, map_mul,
      derivative_mul]
    fin_cases i <;> simp [MvPolynomial.pderiv_X] <;> ring

end

end LeanVM.Protocol.Whir.AffineCombiner

end

-- LeanVM/Protocol/ToArkLib/Whir/AffineCombinerYZDegree.lean
section

/-!
# The `(Y, Z)`-degree

`yzDeg Q = max_{m ∈ supp Q} (m₁ + m₂)`, the total degree in the variables `1, 2` (`Y`, `Z`) of
`Q ∈ L[X, Y, Z]`. It is the total degree of `yzSplit Q ∈ L[X][Y, Z]` (`X` moved into the
coefficients), so it is additive over products of nonzero polynomials (`yzDeg_mul`) and monotone
under divisibility (`yzDeg_le_of_dvd`).
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Polynomial

@[expose] public section

variable {L : Type*} [Field L]

/-- The exponent `(a, b, c)`. -/
noncomputable def tri (a b c : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![a, b, c]

@[simp] theorem tri_zero (a b c : ℕ) : tri a b c 0 = a := rfl
@[simp] theorem tri_one (a b c : ℕ) : tri a b c 1 = b := rfl
@[simp] theorem tri_two (a b c : ℕ) : tri a b c 2 = c := rfl

theorem tri_eq (m : Fin 3 →₀ ℕ) : tri (m 0) (m 1) (m 2) = m := by
  ext i; fin_cases i <;> rfl

/-- The `(Y, Z)`-degree. -/
noncomputable def yzDeg (Q : MvPolynomial (Fin 3) L) : ℕ := Q.support.sup fun m ↦ m 1 + m 2

theorem le_yzDeg {Q : MvPolynomial (Fin 3) L} {m : Fin 3 →₀ ℕ} (hm : m ∈ Q.support) :
    m 1 + m 2 ≤ yzDeg Q :=
  Finset.le_sup (f := fun m : Fin 3 →₀ ℕ ↦ m 1 + m 2) hm

theorem yzDeg_le_iff {Q : MvPolynomial (Fin 3) L} {D : ℕ} :
    yzDeg Q ≤ D ↔ ∀ m ∈ Q.support, m 1 + m 2 ≤ D := Finset.sup_le_iff

/-- `X` moved into the coefficients: `L[X, Y, Z] → L[X][Y, Z]`. -/
noncomputable def yzSplit : MvPolynomial (Fin 3) L →ₐ[L] MvPolynomial (Fin 2) L[X] :=
  MvPolynomial.aeval ![MvPolynomial.C X, MvPolynomial.X 0, MvPolynomial.X 1]

/-- The exponent `(b, c)`. -/
noncomputable def duo (b c : ℕ) : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![b, c]

theorem coeff_yzSplit (Q : MvPolynomial (Fin 3) L) (n : Fin 2 →₀ ℕ) (k : ℕ) :
    ((yzSplit Q).coeff n).coeff k = Q.coeff (tri k (n 0) (n 1)) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m c =>
    have himg : yzSplit (MvPolynomial.monomial m c) =
        MvPolynomial.monomial (duo (m 1) (m 2)) (C c * X ^ m 0) := by
      rw [yzSplit, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, ← MvPolynomial.C_pow]
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_mul, Finsupp.prod_fintype _ _
        (fun _ ↦ pow_zero _)]
      simp [duo, Fin.prod_univ_two]
      ring
    rw [himg, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have hiff : duo (m 1) (m 2) = n ∧ m 0 = k ↔ m = tri k (n 0) (n 1) := by
      constructor
      · rintro ⟨h, rfl⟩
        rw [← tri_eq m]
        congr 1
        · exact congrArg (· 0) h
        · exact congrArg (· 1) h
      · rintro rfl
        refine ⟨?_, rfl⟩
        ext i; fin_cases i <;> rfl
    by_cases hm : m = tri k (n 0) (n 1)
    · have hd : duo (n 0) (n 1) = n := by ext i; fin_cases i <;> rfl
      subst hm
      simp [hd]
    · have hn : ¬ (duo (m 1) (m 2) = n ∧ m 0 = k) := mt hiff.mp hm
      by_cases h1 : duo (m 1) (m 2) = n
      · have h0 : m 0 ≠ k := fun h0 ↦ hn ⟨h1, h0⟩
        simp [h1, hm, Ne.symm h0]
      · simp [h1, hm]
  | add p q hp hq => simp [hp, hq]

theorem yzSplit_ne_zero {Q : MvPolynomial (Fin 3) L} (hQ : Q ≠ 0) : yzSplit Q ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hQ
  intro h
  apply hm
  have := coeff_yzSplit Q (duo (m 1) (m 2)) (m 0)
  rw [h] at this
  simp at this
  rw [← tri_eq m]
  exact this.symm

/-- `yzDeg` is the total degree of the split. -/
theorem totalDegree_yzSplit (Q : MvPolynomial (Fin 3) L) : (yzSplit Q).totalDegree = yzDeg Q := by
  apply le_antisymm
  · refine Finset.sup_le fun n hn ↦ ?_
    obtain ⟨k, hk⟩ : ∃ k, ((yzSplit Q).coeff n).coeff k ≠ 0 := by
      by_contra hc
      push Not at hc
      exact MvPolynomial.mem_support_iff.mp hn (AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ by simp [hc k])
    rw [coeff_yzSplit] at hk
    have := le_yzDeg (MvPolynomial.mem_support_iff.mpr hk)
    simp only [tri_one, tri_two] at this
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using this
  · refine Finset.sup_le fun m hm ↦ ?_
    have hc : ((yzSplit Q).coeff (duo (m 1) (m 2))).coeff (m 0) ≠ 0 := by
      rw [coeff_yzSplit]
      have : tri (m 0) (duo (m 1) (m 2) 0) (duo (m 1) (m 2) 1) = m := tri_eq m
      rw [this]
      exact MvPolynomial.mem_support_iff.mp hm
    have hmem : duo (m 1) (m 2) ∈ (yzSplit Q).support :=
      MvPolynomial.mem_support_iff.mpr (fun h ↦ hc (by rw [h]; simp))
    have := MvPolynomial.le_totalDegree hmem
    simpa [duo, Finsupp.sum_fintype, Fin.sum_univ_two] using this

/-- **Additivity of the `(Y, Z)`-degree.** -/
theorem yzDeg_mul {P Q : MvPolynomial (Fin 3) L} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    yzDeg (P * Q) = yzDeg P + yzDeg Q := by
  rw [← totalDegree_yzSplit, ← totalDegree_yzSplit, ← totalDegree_yzSplit, map_mul,
    MvPolynomial.totalDegree_mul_of_isDomain (yzSplit_ne_zero hP) (yzSplit_ne_zero hQ)]

theorem yzDeg_le_of_dvd {P Q : MvPolynomial (Fin 3) L} (h : P ∣ Q) (hQ : Q ≠ 0) :
    yzDeg P ≤ yzDeg Q := by
  obtain ⟨c, rfl⟩ := h
  rw [yzDeg_mul (left_ne_zero_of_mul hQ) (right_ne_zero_of_mul hQ)]
  omega

theorem yzDeg_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 3) L)
    (hf : ∀ i ∈ s, f i ≠ 0) : yzDeg (∏ i ∈ s, f i) = ∑ i ∈ s, yzDeg (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [yzDeg, MvPolynomial.support_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, yzDeg_mul (hf a (by simp))
      (Finset.prod_ne_zero_iff.mpr fun i hi ↦ hf i (by simp [hi])),
      ih fun i hi ↦ hf i (by simp [hi])]

end

end LeanVM.Protocol.Whir.AffineCombiner

end

-- LeanVM/Protocol/ToArkLib/Whir/AffineCombinerReducedFactor.lean
section

/-!
# The Frobenius reduction of a factor

Let `L` be a perfect field of characteristic `p` and `q ∈ L[X, Y, Z]` irreducible with positive
`Z`-degree. In the nested form `L[X][Y][Z]`, ArkLib's Frobenius contraction writes
`q = G(X, Y, Z^e)`, `e = p^κ`, with `G` irreducible and `∂_Z G ≠ 0`. The reduced factor `R` is
`G` with every coefficient replaced by its `e`-th root (`exists_reducedFactor`):

* `R` is irreducible, `∂_Z R ≠ 0`, `1 ≤ yzDeg R ≤ yzDeg q` and `e ≤ deg_Z q`;
* if `q(X, α + β X, P) = 0` and `α'^e = α`, `β'^e = β`, then `R(X, α' + β' X, P(X^e)) = 0`, as
  `R(X, α' + β' X, P(X^e))^e = q(X, α + β X, P)(X^e)`.

`card_excludedLines_le`: for an irreducible `R` with `∂_Z R ≠ 0`, at most `h (h - 1)` pairs
`(α, β) ∈ F²` (`h = yzDeg R`) have a root `P(X^e)` of `R(X, α' + β' X, Z)` at which
`∂_Z R(X, α' + β' X, Z)` also vanishes: the resultant `Res_Z(R, ∂_Z R) ∈ L[X][Y]` is nonzero
(ArkLib's `resultant_derivative_ne_zero_of_irreducible`), vanishes at `Y = α' + β' X` there
(`map_resultant_eq_zero_of_common_root`), and has `Y`-degree at most `(2b - 1)h - b² ≤ h (h - 1)`
(`natDegree_resultant_derivative_padded_le_of_coeff_add_le`).
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Polynomial

@[expose] public section

variable {L : Type*} [Field L]

/-! ## Ring homs out of `L[X][Y][Z]` -/

theorem nested_ringHom_ext {S : Type*} [Semiring S] {f g : L[X][X][X] →+* S}
    (h0 : ∀ c : L, f (C (C (C c))) = g (C (C (C c)))) (h1 : f (C (C X)) = g (C (C X)))
    (h2 : f (C X) = g (C X)) (h3 : f X = g X) : f = g := by
  refine Polynomial.ringHom_ext (fun a ↦ ?_) h3
  have hC : f.comp C = g.comp C := by
    refine Polynomial.ringHom_ext (fun b ↦ ?_) h2
    have : (f.comp C).comp C = (g.comp C).comp C :=
      Polynomial.ringHom_ext (fun c ↦ h0 c) h1
    exact congrArg (fun φ : L[X] →+* S ↦ φ b) this
  exact congrArg (fun φ : L[X][X] →+* S ↦ φ a) hC

theorem trivEval_X_eq (y z : L[X]) (A : L[X][X][X]) :
    trivEval X y z A = (A.map (evalRingHom y)).eval z := by
  rw [eval_map]
  have : eval₂RingHom (eval₂RingHom (C : L →+* L[X]) X) y = evalRingHom y := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) (by simp)
    simp
  simp only [trivEval, coe_eval₂RingHom, this]

/-- `trivEval` commutes with every ring endomorphism of `L[X]` fixing `L`. -/
theorem map_trivEval (φ : L[X] →+* L[X]) (hφ : ∀ c, φ (C c) = C c) (x y z : L[X])
    (A : L[X][X][X]) : φ (trivEval x y z A) = trivEval (φ x) (φ y) (φ z) A := by
  have : φ.comp (trivEval x y z) = trivEval (φ x) (φ y) (φ z) :=
    nested_ringHom_ext (fun c ↦ by simp [trivEval, hφ]) (by simp [trivEval])
      (by simp [trivEval]) (by simp [trivEval])
  exact congrArg (fun ψ : L[X][X][X] →+* L[X] ↦ ψ A) this

theorem trivEval_expand (x y z : L[X]) (e : ℕ) (A : L[X][X][X]) :
    trivEval x y z (expand _ e A) = trivEval x y (z ^ e) A := by
  simp only [trivEval, coe_eval₂RingHom, expand_eq_comp_X_pow, eval₂_comp, eval₂_X_pow]

/-! ## The reduction -/

variable {p : ℕ} [Fact p.Prime] [CharP L p] [PerfectRing L p]

/-- **The Frobenius reduction of an irreducible factor** ([CWYZ26, Lemma 4.3, (4.6), (4.7)]). -/
theorem exists_reducedFactor (q : MvPolynomial (Fin 3) L) (hq : Irreducible q)
    (hZ : 0 < MvPolynomial.degreeOf 2 q) :
    ∃ (R : MvPolynomial (Fin 3) L) (κ : ℕ), Irreducible R ∧ MvPolynomial.pderiv 2 R ≠ 0 ∧
      1 ≤ yzDeg R ∧ yzDeg R ≤ yzDeg q ∧ p ^ κ ≤ MvPolynomial.degreeOf 2 q ∧
      ∀ (α β : L) (P : L[X]), MvPolynomial.aeval ![X, C α + C β * X, P] q = 0 →
        ∀ α' β' : L, α' ^ p ^ κ = α → β' ^ p ^ κ = β →
          MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ κ)] R = 0 := by
  classical
  set A := trivEquiv L q with hA
  have hAirr : Irreducible A := (MulEquiv.irreducible_iff (trivEquiv L).toMulEquiv).mpr hq
  -- `A` has positive degree in `Z`.
  have hApos : 0 < A.natDegree := by
    obtain ⟨m, hm, hm2⟩ : ∃ m ∈ q.support, 0 < m 2 := by
      by_contra h
      push Not at h
      have : MvPolynomial.degreeOf 2 q ≤ 0 := by
        rw [MvPolynomial.degreeOf_le_iff]; intro m hm; exact h m hm
      omega
    have hc : ((A.coeff (m 2)).coeff (m 1)).coeff (m 0) ≠ 0 := by
      rw [hA, coeff_trivEquiv]; exact MvPolynomial.mem_support_iff.mp hm
    exact lt_of_lt_of_le hm2 (le_natDegree_of_ne_zero (fun h ↦ hc (by rw [h]; simp)))
  obtain ⟨κ, G, hGd, hGA, -, hGpos, hGirr⟩ :=
    exists_irreducible_frobeniusContraction_expChar p hApos hAirr
  set e := p ^ κ with he
  have he0 : 0 < e := pow_pos (Fact.out : p.Prime).pos κ
  set σ : L ≃+* L := (iterateFrobeniusEquiv L p κ).symm
  set Ψ : L[X][X][X] ≃+* L[X][X][X] := mapEquiv (mapEquiv (mapEquiv σ))
  set R := (trivEquiv L).symm (Ψ G) with hRdef
  have hRt : trivEquiv L R = Ψ G := by simp [hRdef]
  -- Coefficients.
  have hcoeffR : ∀ m, R.coeff m = σ (((G.coeff (m 2)).coeff (m 1)).coeff (m 0)) := by
    intro m
    rw [← coeff_trivEquiv, hRt]
    simp [Ψ, coeff_map]
  have hcoeffq : ∀ i j k, q.coeff (tri k j (e * i)) = ((G.coeff i).coeff j).coeff k := by
    intro i j k
    rw [← coeff_trivEquiv, tri_two, tri_one, tri_zero, ← hA, ← hGA, coeff_expand_mul' he0]
  have hσ : ∀ c, σ c = 0 ↔ c = 0 := fun c ↦ map_eq_zero_iff σ σ.injective
  refine ⟨R, κ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hRdef]
    exact (MulEquiv.irreducible_iff (trivEquiv L).symm.toMulEquiv).mpr
      ((MulEquiv.irreducible_iff Ψ.toMulEquiv).mpr hGirr)
  · intro h0
    apply hGd
    have := congrArg (trivEquiv L) h0
    rw [trivEquiv_pderiv, hRt, map_zero] at this
    have hΨd : derivative (Ψ G) = Ψ (derivative G) := by
      simp [Ψ, derivative_map]
    rw [hΨd] at this
    exact (map_eq_zero_iff Ψ Ψ.injective).mp this
  · -- The top `Z`-coefficient of `G` gives a monomial of `R` with `Z`-exponent at least `1`.
    obtain ⟨j, hj⟩ : ∃ j, (G.coeff G.natDegree).coeff j ≠ 0 := by
      by_contra h; push Not at h
      exact (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hGpos))
        (AddMonoidAlgebra.ext (Finsupp.ext h))
    obtain ⟨k, hk⟩ : ∃ k, ((G.coeff G.natDegree).coeff j).coeff k ≠ 0 := by
      by_contra h; push Not at h
      exact hj (AddMonoidAlgebra.ext (Finsupp.ext h))
    have hmem : tri k j G.natDegree ∈ R.support := by
      rw [MvPolynomial.mem_support_iff, hcoeffR]
      simpa [hσ] using hk
    have := le_yzDeg hmem
    simp only [tri_one, tri_two] at this
    omega
  · rw [yzDeg_le_iff]
    intro m hm
    have hc : ((G.coeff (m 2)).coeff (m 1)).coeff (m 0) ≠ 0 := by
      have := MvPolynomial.mem_support_iff.mp hm
      rwa [hcoeffR, Ne, hσ] at this
    have hmq : tri (m 0) (m 1) (e * m 2) ∈ q.support := by
      rw [MvPolynomial.mem_support_iff, hcoeffq]; exact hc
    have := le_yzDeg hmq
    simp only [tri_one, tri_two] at this
    have : m 2 ≤ e * m 2 := Nat.le_mul_of_pos_left _ he0
    omega
  · obtain ⟨j, hj⟩ : ∃ j, (G.coeff G.natDegree).coeff j ≠ 0 := by
      by_contra h; push Not at h
      exact (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hGpos))
        (AddMonoidAlgebra.ext (Finsupp.ext h))
    obtain ⟨k, hk⟩ : ∃ k, ((G.coeff G.natDegree).coeff j).coeff k ≠ 0 := by
      by_contra h; push Not at h
      exact hj (AddMonoidAlgebra.ext (Finsupp.ext h))
    have hmq : tri k j (e * G.natDegree) ∈ q.support := by
      rw [MvPolynomial.mem_support_iff, hcoeffq]; exact hk
    have := MvPolynomial.monomial_le_degreeOf 2 hmq
    simp only [tri_two] at this
    exact le_trans (Nat.le_mul_of_pos_right _ hGpos) this
  · -- `R(X, α' + β' X, P(X^e))^e = q(X, α + β X, P)(X^e)`.
    intro α β P hqP α' β' hα hβ
    set frob : L[X] →+* L[X] := iterateFrobenius L[X] p κ
    have hfrob (x : L[X]) : frob x = x ^ e := rfl
    set cmp : L[X] →+* L[X] := compRingHom (X ^ e)
    have hRfrob : frob (MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R) =
        trivEval (X ^ e) (C α + C β * X ^ e) ((P.comp (X ^ e)) ^ e) G := by
      rw [← trivEval_trivEquiv, hRt]
      have : frob.comp ((trivEval X (C α' + C β' * X) (P.comp (X ^ e))).comp Ψ.toRingHom) =
          trivEval (X ^ e) (C α + C β * X ^ e) ((P.comp (X ^ e)) ^ e) := by
        refine nested_ringHom_ext (fun c ↦ ?_) ?_ ?_ ?_
        · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, Ψ,
            mapEquiv_apply, map_C, trivEval, coe_eval₂RingHom, eval₂_C, hfrob]
          rw [← C_pow, show σ c ^ e = c from (iterateFrobeniusEquiv L p κ).apply_symm_apply c]
        · simp [Ψ, trivEval, hfrob]
        · simp [Ψ, trivEval, hfrob, add_pow_char_pow, mul_pow, ← C_pow, hα, hβ, he]
        · simp [Ψ, trivEval, hfrob]
      exact congrArg (fun φ : L[X][X][X] →+* L[X] ↦ φ G) this
    have hqfrob : cmp (MvPolynomial.aeval ![X, C α + C β * X, P] q) =
        trivEval (X ^ e) (C α + C β * X ^ e) ((P.comp (X ^ e)) ^ e) G := by
      rw [← trivEval_trivEquiv, ← hA, ← hGA, trivEval_expand, map_trivEval cmp
        (fun c ↦ by simp [cmp])]
      simp [cmp, pow_comp]
    rw [hqP, map_zero, ← hRfrob, hfrob] at hqfrob
    exact pow_eq_zero_iff he0.ne' |>.mp hqfrob.symm

end

end LeanVM.Protocol.Whir.AffineCombiner

end

-- LeanVM/Protocol/ToArkLib/Whir/AffineCombinerExcluded.lean
section

/-!
# The excluded pairs of one factor

`card_excludedLines_le`: for an irreducible `R ∈ L[X, Y, Z]` with `∂_Z R ≠ 0` and `h = yzDeg R`,
at most `h (h - 1)` pairs `(α, β) ∈ F²` have `e`-th roots `α'`, `β'` and a root `P(X^e)` of
`R(X, α' + β' X, Z)` at which `∂_Z R(X, α' + β' X, Z)` also vanishes. The resultant
`Res_Z(R, ∂_Z R) ∈ L[X][Y]` is nonzero, vanishes at `Y = α' + β' X` for each such pair, and has
`Y`-degree at most `(2b - 1) h - b² ≤ h (h - 1)`, `b = deg_Z R ≤ h`.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial

@[expose] public section

variable {L : Type*} [Field L]

/-- The `Z`-coefficients of the nested form sit below the `(Y, Z)`-degree. -/
theorem add_natDegree_coeff_le (R : MvPolynomial (Fin 3) L) (i : ℕ)
    (hi : (trivEquiv L R).coeff i ≠ 0) :
    i + ((trivEquiv L R).coeff i).natDegree ≤ yzDeg R := by
  set j := ((trivEquiv L R).coeff i).natDegree
  obtain ⟨k, hk⟩ : ∃ k, (((trivEquiv L R).coeff i).coeff j).coeff k ≠ 0 := by
    by_contra h; push Not at h
    exact (leadingCoeff_ne_zero.mpr hi) (AddMonoidAlgebra.ext (Finsupp.ext h))
  have hmem : tri k j i ∈ R.support := by
    rw [MvPolynomial.mem_support_iff, ← coeff_trivEquiv]; simpa using hk
  have := le_yzDeg hmem
  simp only [tri_one, tri_two] at this
  omega

open Classical in
/-- **The excluded pairs of one factor** ([CWYZ26, Lemma 4.3]). -/
theorem card_excludedLines_le {F : Type*} [Field F] [Fintype F] [Algebra F L]
    (R : MvPolynomial (Fin 3) L) (hR : Irreducible R) (hd : MvPolynomial.pderiv 2 R ≠ 0)
    (e : ℕ) :
    (univ.filter fun ab : F × F ↦ ∃ (P : L[X]) (α' β' : L),
      α' ^ e = algebraMap F L ab.1 ∧ β' ^ e = algebraMap F L ab.2 ∧
      MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R = 0 ∧
      MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)]
        (MvPolynomial.pderiv 2 R) = 0).card ≤ yzDeg R * (yzDeg R - 1) := by
  classical
  set Rt := trivEquiv L R with hRt
  set b := Rt.natDegree
  set h := yzDeg R
  have hirr : Irreducible Rt := (MulEquiv.irreducible_iff (trivEquiv L).toMulEquiv).mpr hR
  have hder : derivative Rt ≠ 0 := by
    rw [hRt, ← trivEquiv_pderiv]
    exact (map_ne_zero_iff _ (trivEquiv L).injective).mpr hd
  have hb : b ≠ 0 := fun h0 ↦ hder (derivative_of_natDegree_zero h0)
  have hRt0 : Rt ≠ 0 := fun h0 ↦ hder (by rw [h0, derivative_zero])
  have hbh : b ≤ h := by
    have := add_natDegree_coeff_le R b (leadingCoeff_ne_zero.mpr hRt0)
    omega
  have htri : ∀ i ≤ b, i + (Rt.coeff i).natDegree ≤ h := by
    intro i hi
    by_cases hc : Rt.coeff i = 0
    · rw [hc, natDegree_zero]; omega
    · exact add_natDegree_coeff_le R i hc
  set Res := resultant Rt (derivative Rt) b (b - 1)
  have hRes : Res ≠ 0 := resultant_derivative_ne_zero_of_irreducible Rt hirr hder
  have hResdeg : Res.natDegree ≤ h * (h - 1) := by
    refine (natDegree_resultant_derivative_padded_le_of_coeff_add_le Rt b h htri).trans ?_
    have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb
    rw [Nat.sub_le_iff_le_add]
    zify [(by omega : 1 ≤ 2 * b), (by omega : 1 ≤ h)]
    nlinarith [sq_nonneg ((h : ℤ) - b)]
  -- Each excluded pair puts its line among the roots of `Res`.
  set S := univ.filter fun ab : F × F ↦ ∃ (P : L[X]) (α' β' : L),
    α' ^ e = algebraMap F L ab.1 ∧ β' ^ e = algebraMap F L ab.2 ∧
    MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R = 0 ∧
    MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] (MvPolynomial.pderiv 2 R) = 0
  have hex : ∀ ab ∈ S, ∃ (P : L[X]) (α' β' : L),
      α' ^ e = algebraMap F L ab.1 ∧ β' ^ e = algebraMap F L ab.2 ∧
      MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R = 0 ∧
      MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)]
        (MvPolynomial.pderiv 2 R) = 0 := fun ab hab ↦ (mem_filter.mp hab).2
  choose! P α' β' hα hβ h1 h2 using hex
  let line : F × F → L[X] := fun ab ↦ C (α' ab) + C (β' ab) * X
  have hroot : ∀ ab ∈ S, line ab ∈ Res.roots.toFinset := by
    intro ab hab
    rw [Multiset.mem_toFinset, mem_roots hRes, IsRoot.def, ← coe_evalRingHom]
    refine map_resultant_eq_zero_of_common_root (evalRingHom (line ab)) Rt (derivative Rt)
      le_rfl (natDegree_derivative_le Rt) (Or.inl hb) ((P ab).comp (X ^ e)) ?_ ?_
    · rw [← trivEval_X_eq, hRt, trivEval_trivEquiv]; exact h1 ab hab
    · rw [← trivEval_X_eq, hRt, ← trivEquiv_pderiv, trivEval_trivEquiv]; exact h2 ab hab
  have hinj : Set.InjOn line S := by
    intro ab hab ab' hab' heq
    have c0 := congrArg (·.coeff 0) heq
    have c1 := congrArg (·.coeff 1) heq
    simp only [line, coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one,
      mul_zero, add_zero, mul_one, coeff_C, one_ne_zero, ↓reduceIte, zero_add] at c0 c1
    refine Prod.ext ((algebraMap F L).injective ?_) ((algebraMap F L).injective ?_)
    · rw [← hα ab hab, ← hα ab' hab', c0]
    · rw [← hβ ab hab, ← hβ ab' hab', c1]
  calc S.card ≤ Res.roots.toFinset.card := card_le_card_of_injOn line hroot hinj
    _ ≤ Res.roots.card := Multiset.toFinset_card_le _
    _ ≤ Res.natDegree := card_roots' Res
    _ ≤ h * (h - 1) := hResdeg

end

end LeanVM.Protocol.Whir.AffineCombiner

end

-- LeanVM/Protocol/ToArkLib/Whir/AffineCombinerFactorCount.lean
section

/-!
# Counting the non-persistent pairs of one factor

See `AffineCombinerFactor` for the setting. This file adds:

* `aeval_chartCut_chartPoint`: at the chart point of a counted triple, the cut at `x` is
  `S^(2ed-1) (P(x) - f(x) - (α + β x) g(x))`, so it vanishes exactly at the agreement points.
* `persistent_of_two_points`: if two distinct points off the separant satisfy the same
  `B + 1` cuts, and one of them is the chart point of a counted triple, that triple is
  persistent. The second point gives a nonzero solution over `k` of the linear system of the
  `B + 1` agreement equations in `(a, b, P̂)`, hence one over `L`, whose difference
  `H(x) = (Δa + Δb x) g(x)` is the persistence certificate.
* `card_factorPairs_le`: the count.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial Polynomial.UniversalHenselNumerator

@[expose] public section

section Persist

variable {F L : Type*} [Field F] [Field L] [Algebra F L] {ι : Type*}
  (dom : ι ↪ F) (f g : ι → L) (R : MvPolynomial (Fin 3) L) (e d h : ℕ)
  {k : Type*} [Field k] [Algebra (RatFunc L) k] [Algebra L k] [IsScalarTower L (RatFunc L) k]

/-! ## The cuts at a counted triple -/

/-- **Cuts at a counted triple**: `cut_x(y) = S(y)^(2ed-1) (P(x) - f(x) - (α + β x) g(x))`. -/
theorem aeval_chartCut_chartPoint {p κ : ℕ} [Fact p.Prime] [CharP k p] (he : e = p ^ κ)
    (hR : ∀ m ∈ R.support, m 1 + m 2 ≤ h) (hh : 1 ≤ h) {α β : F} {α' β' : L} {P : L[X]}
    (hP : P.natDegree ≤ d) (hα : α' ^ e = algebraMap F L α) (hβ : β' ^ e = algebraMap F L β)
    (hroot : MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R = 0)
    (hs : MvPolynomial.aeval (chartPoint (k := k) e α' β' P) (chartA R 0 1) ≠ 0) (x : ι) :
    MvPolynomial.aeval (chartPoint (k := k) e α' β' P) (chartCut dom f g R e d h x) =
      MvPolynomial.aeval (chartPoint (k := k) e α' β' P) (chartA R 0 1) ^ (2 * e * d - 1) *
        algebraMap L k (P.eval (pt dom x) - f x - (linL α β).eval (pt dom x) * g x) := by
  have he1 : 1 ≤ e := by
    rw [he]; exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  rw [aeval_chartCut dom f g R e d h _ hs he1, hatP_eq R e d h he hR hh hP hroot hs]
  congr 1
  have ha : (chartPoint (k := k) e α' β' P 0 - chartPoint (k := k) e α' β' P 1 *
      algebraMap (RatFunc L) k RatFunc.X) ^ e = algebraMap L k (algebraMap F L α) := by
    have h0 : chartPoint (k := k) e α' β' P 0 - chartPoint (k := k) e α' β' P 1 *
        algebraMap (RatFunc L) k RatFunc.X = algebraMap L k α' := by simp [chartPoint]
    rw [h0, ← map_pow, hα]
  have hb : chartPoint (k := k) e α' β' P 1 ^ e = algebraMap L k (algebraMap F L β) := by
    rw [show chartPoint (k := k) e α' β' P 1 = algebraMap L k β' by simp [chartPoint], ← map_pow,
      hβ]
  rw [ha, hb]
  simp [eval_linL, Polynomial.eval_map_algebraMap, aeval_algebraMap_apply_eq_algebraMap_eval]

/-! ## Persistence on rich components -/

omit [Algebra L k] [IsScalarTower L (RatFunc L) k] in
/-- `P̂_z` has degree at most `d`. -/
theorem natDegree_hatP_le (z : Fin 3 → k) : (hatP R e d h z).natDegree ≤ d := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans ?_)
  rw [natDegree_X_sub_C, mul_one]
  exact (mem_Icc.mp hj).2

omit [Algebra L k] [IsScalarTower L (RatFunc L) k] in
/-- `P̂_z(T₀^e) = z₂`. -/
theorem eval_hatP_center (z : Fin 3 → k) :
    (hatP R e d h z).eval (algebraMap (RatFunc L) k RatFunc.X ^ e) = z 2 := by
  rw [hatP, eval_add, eval_C, eval_finsetSum, add_eq_left]
  refine sum_eq_zero fun j hj ↦ ?_
  simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self]
  rw [zero_pow (by have := (mem_Icc.mp hj).1; omega), mul_zero]

/-- **Persistence from a second point**: if two distinct points off the separant satisfy the same
`B + 1` cuts, and one is the chart point of a counted triple, that triple is persistent
([CWYZ26, Claim 4.8], case `c > B`). -/
theorem persistent_of_two_points [Fintype ι] [DecidableEq ι] {p κ : ℕ} [Fact p.Prime] [CharP k p]
    (he : e = p ^ κ) (hR : ∀ m ∈ R.support, m 1 + m 2 ≤ h) (hh : 1 ≤ h) {B : ℕ} (hdB : d + 1 < B)
    {α β : F} {α' β' : L} {P : L[X]} (hP : P.natDegree ≤ d)
    (hα : α' ^ e = algebraMap F L α) (hβ : β' ^ e = algebraMap F L β)
    (hroot : MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R = 0)
    (hs0 : MvPolynomial.aeval (chartPoint (k := k) e α' β' P) (chartA R 0 1) ≠ 0)
    (z₁ : Fin 3 → k) (hs1 : MvPolynomial.aeval z₁ (chartA R 0 1) ≠ 0)
    (hne : z₁ ≠ chartPoint (k := k) e α' β' P) (Cs : Finset ι) (hC : B + 1 ≤ Cs.card)
    (hcut0 : ∀ x ∈ Cs, MvPolynomial.aeval (chartPoint (k := k) e α' β' P)
      (chartCut dom f g R e d h x) = 0)
    (hcut1 : ∀ x ∈ Cs, MvPolynomial.aeval z₁ (chartCut dom f g R e d h x) = 0) :
    IsPersistent dom f g d B α β P := by
  classical
  set z₀ := chartPoint (k := k) e α' β' P with hz₀
  set T := algebraMap (RatFunc L) k RatFunc.X
  have he1 : 1 ≤ e := by rw [he]; exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  -- The agreement equations of `Φ(z) = ((z₀ - z₁ T)^e, z₁^e, P̂_z)` on `Cs`.
  have hΦ : ∀ z : Fin 3 → k, MvPolynomial.aeval z (chartA R 0 1) ≠ 0 →
      (∀ x ∈ Cs, MvPolynomial.aeval z (chartCut dom f g R e d h x) = 0) →
      ∀ x ∈ Cs, (hatP R e d h z).eval (algebraMap L k (pt dom x)) =
        algebraMap L k (f x) + ((z 0 - z 1 * T) ^ e + z 1 ^ e * algebraMap L k (pt dom x)) *
          algebraMap L k (g x) := by
    intro z hz hcut x hx
    have := hcut x hx
    rw [aeval_chartCut dom f g R e d h z hz he1] at this
    have := (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hz)
    linear_combination this
  have h0 := hΦ z₀ hs0 hcut0
  have h1 := hΦ z₁ hs1 hcut1
  -- The triple agrees on `Cs`.
  have hagree : Cs ⊆ agreeL dom f g P α β := by
    intro x hx
    have := hcut0 x hx
    rw [aeval_chartCut_chartPoint dom f g R e d h he hR hh hP hα hβ hroot hs0] at this
    have := (map_eq_zero_iff _ (algebraMap L k).injective).mp
      ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hs0))
    rw [mem_agreeL]
    linear_combination this
  -- `Φ(z₁) ≠ Φ(z₀)`.
  have hfrob : ∀ u v : k, u ^ e = v ^ e → u = v := by
    intro u v huv
    have : (u - v) ^ e = 0 := by rw [he, sub_pow_char_pow, ← he, huv, sub_self]
    exact sub_eq_zero.mp (pow_eq_zero_iff (by omega) |>.mp this)
  set Δa := (z₁ 0 - z₁ 1 * T) ^ e - (z₀ 0 - z₀ 1 * T) ^ e
  set Δb := z₁ 1 ^ e - z₀ 1 ^ e
  set ΔP := hatP R e d h z₁ - hatP R e d h z₀
  have hΔ : ¬ (Δa = 0 ∧ Δb = 0 ∧ ΔP = 0) := by
    rintro ⟨ha, hb, hP'⟩
    apply hne
    have e1 : z₁ 1 = z₀ 1 := hfrob _ _ (sub_eq_zero.mp hb)
    have e0 : z₁ 0 = z₀ 0 := by
      have := hfrob _ _ (sub_eq_zero.mp ha)
      rw [e1] at this
      exact sub_left_injective this
    have e2 : z₁ 2 = z₀ 2 := by
      rw [← eval_hatP_center R e d h z₁, ← eval_hatP_center R e d h z₀, sub_eq_zero.mp hP']
    funext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  have hΔdeg : ΔP.natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_hatP_le R e d h _) (natDegree_hatP_le R e d h _))
  have hΔeq : ∀ x ∈ Cs, ΔP.eval (algebraMap L k (pt dom x)) =
      (Δa + Δb * algebraMap L k (pt dom x)) * algebraMap L k (g x) := by
    intro x hx
    simp only [ΔP, eval_sub, h0 x hx, h1 x hx, Δa, Δb]
    ring
  -- The linear system over `L`, with a nonzero solution over `k`.
  let M : Matrix Cs (Fin 2 ⊕ Fin (d + 1)) L := Matrix.of fun x ↦
    Sum.elim ![-g x, -(g x * pt dom x)] fun i ↦ pt dom x ^ (i : ℕ)
  let v : Fin 2 ⊕ Fin (d + 1) → k := Sum.elim ![Δa, Δb] fun i ↦ ΔP.coeff i
  have hevalΔ : ∀ y : k, ΔP.eval y = ∑ i : Fin (d + 1), ΔP.coeff i * y ^ (i : ℕ) := by
    intro y
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hΔdeg), Fin.sum_univ_eq_sum_range
      (fun i ↦ ΔP.coeff i * y ^ i)]
  have hMv : (M.map (algebraMap L k)).mulVec v = 0 := by
    funext x
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Fintype.sum_sum_type,
      Fin.sum_univ_two, M, v, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_neg, map_mul, map_pow, Pi.zero_apply]
    have := hΔeq x x.2
    rw [hevalΔ] at this
    have hsum : ∑ i : Fin (d + 1), algebraMap L k (pt dom x) ^ (i : ℕ) * ΔP.coeff i =
        ∑ i : Fin (d + 1), ΔP.coeff i * algebraMap L k (pt dom x) ^ (i : ℕ) :=
      sum_congr rfl fun i _ ↦ mul_comm _ _
    linear_combination this + hsum
  have hv : v ≠ 0 := by
    intro hv0
    apply hΔ
    have ha : Δa = 0 := by simpa [v] using congrFun hv0 (Sum.inl 0)
    have hb : Δb = 0 := by simpa [v] using congrFun hv0 (Sum.inl 1)
    refine ⟨ha, hb, AddMonoidAlgebra.ext <| Finsupp.ext fun i ↦ ?_⟩
    rw [coeff_zero]
    by_cases hi : i ≤ d
    · simpa [v] using congrFun hv0 (Sum.inr ⟨i, Nat.lt_succ_of_le hi⟩)
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨w, hw, hMw⟩ := exists_ne_zero_mulVec_of_map M v hv hMv
  -- The persistence certificate.
  set Lp : L[X] := C (w (Sum.inl 0)) + C (w (Sum.inl 1)) * X
  set H : L[X] := ∑ i : Fin (d + 1), C (w (Sum.inr i)) * X ^ (i : ℕ)
  have hHdeg : H.natDegree ≤ d := natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_C_mul_le _ _).trans (by simpa using Nat.lt_succ_iff.mp i.2)
  have hLdeg : Lp.natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hHeq : ∀ x ∈ Cs, H.eval (pt dom x) = g x * Lp.eval (pt dom x) := by
    intro x hx
    have := congrFun hMw ⟨x, hx⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, M,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.zero_apply] at this
    simp only [H, Lp, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_add]
    have hsum : ∑ i : Fin (d + 1), w (Sum.inr i) * pt dom x ^ (i : ℕ) =
        ∑ i : Fin (d + 1), pt dom x ^ (i : ℕ) * w (Sum.inr i) :=
      sum_congr rfl fun i _ ↦ mul_comm _ _
    linear_combination this + hsum
  have hLp : Lp ≠ 0 := by
    intro hL0
    apply hw
    have hw0 : w (Sum.inl 0) = 0 := by simpa [Lp] using congrArg (·.coeff 0) hL0
    have hw1 : w (Sum.inl 1) = 0 := by simpa [Lp] using congrArg (·.coeff 1) hL0
    have hH0 : H = 0 := by
      by_contra hH
      have := card_le_natDegree_of_eval_eq_zero (pt_injective dom) hH Cs fun x hx ↦ by
        rw [hHeq x hx, hL0, eval_zero, mul_zero]
      omega
    funext c
    rcases c with c | i
    · fin_cases c
      · exact hw0
      · exact hw1
    · have := congrArg (·.coeff (i : ℕ)) hH0
      simp only [H, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at this
      rw [sum_eq_single i (fun j _ hji ↦ by
        simp only [ite_eq_right_iff]
        exact fun h ↦ absurd (Fin.ext h.symm) hji) (by simp)] at this
      simpa using this
  -- `I`: the points of `Cs` off the root of `Lp`.
  refine ⟨Cs.filter fun x ↦ Lp.eval (pt dom x) ≠ 0, H, Lp, (filter_subset _ _).trans hagree, ?_,
    hHdeg, hLp, hLdeg, fun x hx ↦ ?_⟩
  · have hroots := card_le_natDegree_of_eval_eq_zero (pt_injective dom) hLp
      (Cs.filter fun x ↦ Lp.eval (pt dom x) = 0) fun x hx ↦ (mem_filter.mp hx).2
    have hsplit : (Cs.filter fun x ↦ Lp.eval (pt dom x) = 0).card +
        (Cs.filter fun x ↦ Lp.eval (pt dom x) ≠ 0).card = Cs.card :=
      card_filter_add_card_filter_not _
    omega
  · obtain ⟨hxC, hx0⟩ := mem_filter.mp hx
    exact ⟨hx0, hHeq x hxC⟩

end Persist

/-! ## The count -/

section Count

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L] {ι : Type*} [Fintype ι]
  [DecidableEq ι] (dom : ι ↪ F) (f g : ι → L) (R : MvPolynomial (Fin 3) L) (e d h : ℕ)

open Classical in
/-- **The pairs counted for one factor `R`**: some `P` of degree at most `d` agrees with
`f + (α + β x) g` on at least `A` points, is not persistent, and `P(X^e)` is a simple root of
`R(X, α' + β' X, Z)` for `e`-th roots `α'`, `β'` of `α`, `β`. -/
noncomputable def factorPairs (A B : ℕ) : Finset (F × F) :=
  univ.filter fun ab ↦ ∃ (P : L[X]) (α' β' : L), P.natDegree ≤ d ∧
    A ≤ (agreeL dom f g P ab.1 ab.2).card ∧ ¬ IsPersistent dom f g d B ab.1 ab.2 P ∧
    α' ^ e = algebraMap F L ab.1 ∧ β' ^ e = algebraMap F L ab.2 ∧
    MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R = 0 ∧
    MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] (MvPolynomial.pderiv 2 R) ≠ 0

/-- **The non-persistent pairs of one factor** ([CWYZ26, Claims 4.8 and 4.9]): for a factor `R`
whose monomials `X^i Y^t Z^j` have `t + j ≤ h` and a Frobenius power `e = p^κ`, at most
`h (n · 2edh / (A - B))² = 4 d² e² h³ (n / (A - B))²` pairs, if `d + 1 < B < A ≤ n`. -/
theorem card_factorPairs_le {A B p κ : ℕ} [Fact p.Prime] [CharP L p] (he : e = p ^ κ)
    (hR : ∀ m ∈ R.support, m 1 + m 2 ≤ h) (hd : 1 ≤ d) (hh : 1 ≤ h) (hdB : d + 1 < B)
    (hBA : B < A) (hAn : A ≤ Fintype.card ι) :
    ((factorPairs dom f g R e d A B).card : ℚ) ≤
      h * (((Fintype.card ι * (2 * e * d * h) : ℕ) : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 := by
  classical
  set K := AlgebraicClosure (RatFunc L)
  have : CharP (RatFunc L) p :=
    charP_of_injective_algebraMap (algebraMap L (RatFunc L)).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc L) K).injective p
  have he1 : 1 ≤ e := by rw [he]; exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  set S := factorPairs dom f g R e d A B
  have hex : ∀ ab ∈ S, ∃ (P : L[X]) (α' β' : L), P.natDegree ≤ d ∧
      A ≤ (agreeL dom f g P ab.1 ab.2).card ∧ ¬ IsPersistent dom f g d B ab.1 ab.2 P ∧
      α' ^ e = algebraMap F L ab.1 ∧ β' ^ e = algebraMap F L ab.2 ∧
      MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] R = 0 ∧
      MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ e)] (MvPolynomial.pderiv 2 R) ≠ 0 :=
    fun ab hab ↦ (mem_filter.mp hab).2
  choose! P α' β' hPd hPA hPnp hα hβ hroot hsimple using hex
  let pt0 : F × F → (Fin 3 → K) := fun ab ↦ chartPoint (k := K) e (α' ab) (β' ab) (P ab)
  -- Distinct pairs have distinct chart points.
  have hinj : Set.InjOn pt0 S := by
    intro ab hab ab' hab' heq
    have h1 : algebraMap L K (β' ab) = algebraMap L K (β' ab') := by
      simpa [pt0, chartPoint] using congrFun heq 1
    have h0 := congrFun heq 0
    simp only [pt0, chartPoint, Matrix.cons_val_zero] at h0
    rw [h1] at h0
    have hβ' := (algebraMap L K).injective h1
    have hα' := (algebraMap L K).injective (add_right_cancel h0)
    have e2 : ab.2 = ab'.2 := (algebraMap F L).injective (by rw [← hβ ab hab, ← hβ ab' hab', hβ'])
    have e1 : ab.1 = ab'.1 := (algebraMap F L).injective (by rw [← hα ab hab, ← hα ab' hab', hα'])
    exact Prod.ext e1 e2
  set Spts := S.image pt0
  have hcard : S.card = Spts.card := (card_image_of_injOn hinj).symm
  rcases S.eq_empty_or_nonempty with hS0 | ⟨ab₀, hab₀⟩
  · rw [hS0, card_empty, Nat.cast_zero]; positivity
  have hs00 : MvPolynomial.aeval (pt0 ab₀) (chartA R 0 1) ≠ 0 :=
    aeval_chartA_one_chartPoint_ne_zero R e (hsimple ab₀ hab₀)
  have hsep : chartA R 0 1 ≠ 0 := fun h0 ↦ hs00 (by rw [h0, map_zero])
  have hg0 : chartA R 0 0 ≠ 0 := fun h0 ↦ hsep (chartA_zero_one_eq_zero R h0)
  -- The surface, the separant and the cuts over `K`.
  set ι' := algebraMap (RatFunc L) K
  set gk := MvPolynomial.map ι' (chartA R 0 0)
  set sk := MvPolynomial.map ι' (chartA R 0 1)
  let cutk : ι → MvPolynomial (Fin 3) K := fun x ↦ MvPolynomial.map ι' (chartCut dom f g R e d h x)
  have hmapinj : Function.Injective (MvPolynomial.map (σ := Fin 3) ι') :=
    MvPolynomial.map_injective _ ι'.injective
  have hgk : gk ≠ 0 := fun h0 ↦ hg0 (hmapinj (by rw [map_zero]; exact h0))
  have hdegmap (q : ChartRing L) : (MvPolynomial.map ι' q).totalDegree ≤ q.totalDegree :=
    Finset.sup_mono (MvPolynomial.support_map_subset _ _)
  have hv : gk.totalDegree ≤ h :=
    (hdegmap _).trans (by have := chartA_totalDegree_le R hR 0 0 (Nat.zero_le h); omega)
  have hdeg : ∀ x, (cutk x).totalDegree ≤ 2 * e * d * h := fun x ↦
    (hdegmap _).trans (totalDegree_chartCut_le dom f g e d hR hd he1 hh x)
  have haeval (z : Fin 3 → K) (q : ChartRing L) :
      MvPolynomial.aeval z (MvPolynomial.map ι' q) = MvPolynomial.aeval z q :=
    MvPolynomial.aeval_map_algebraMap K z q
  -- Counted points: on the surface, off the separant, on the cuts of their agreements.
  have hon : ∀ ab ∈ S, MvPolynomial.aeval (pt0 ab) gk = 0 ∧ MvPolynomial.aeval (pt0 ab) sk ≠ 0 := by
    intro ab hab
    rw [haeval, haeval]
    exact ⟨aeval_chartA_zero_chartPoint R e (hroot ab hab),
      aeval_chartA_one_chartPoint_ne_zero R e (hsimple ab hab)⟩
  have hcut0 : ∀ ab ∈ S, ∀ x ∈ agreeL dom f g (P ab) ab.1 ab.2,
      MvPolynomial.aeval (pt0 ab) (cutk x) = 0 := by
    intro ab hab x hx
    simp only [cutk]
    rw [haeval, aeval_chartCut_chartPoint dom f g R e d h he hR hh (hPd ab hab) (hα ab hab)
      (hβ ab hab) (hroot ab hab) (aeval_chartA_one_chartPoint_ne_zero R e (hsimple ab hab))]
    rw [(mem_agreeL dom f g _ _ _ x).mp hx, eval_linL]
    simp
  have key := MvPolynomial.card_le_of_agreement_off_excluded_of_hypersurface (k := K) (K := K)
    (σ := Fin 3) (ι := ι) hgk sk (v := h) (b := 2 * e * d * h) (A := A) (L := B + 1) hv []
    (by simp) cutk hdeg (by omega) (by omega) ((Spts : Set (Fin 3 → K))ᶜ) ?_ Spts ?_ ?_
  · rw [hcard]
    refine key.trans (le_of_eq ?_)
    rw [show A - (B + 1) + 1 = A - B by omega, Nat.card_eq_fintype_card, Fintype.card_fin]
  · -- A positive-dimensional component with at least `B + 1` cuts holds no counted point.
    intro J hJ hsJ _ _ hpos hcnt z hz hzS
    have hzS' : z ∈ S.image pt0 := hzS
    obtain ⟨ab, hab, rfl⟩ := mem_image.mp hzS'
    have := hJ
    have hreg : IsLeftRegular (Ideal.Quotient.mk J sk) := by
      refine isLeftRegular_iff_right_eq_zero_of_mul.mpr fun y hy ↦ ?_
      exact (mul_eq_zero.mp hy).resolve_left
        (fun h0 ↦ hsJ (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    have hinf : ¬ {x : Fin 3 → K | x ∈ MvPolynomial.zeroLocus K J ∧
        MvPolynomial.aeval x sk ≠ 0}.Finite := by
      rw [MvPolynomial.finite_principalOpen_iff_natDegree_affineHilbertPolynomial_eq_zero hreg]
      omega
    obtain ⟨z₁, hz₁, hne⟩ := (Set.Infinite.sdiff hinf (Set.finite_singleton (pt0 ab))).nonempty
    replace hne : z₁ ≠ pt0 ab := hne
    set Cs := univ.filter fun i ↦ cutk i ∈ J
    have hCs : B + 1 ≤ Cs.card := by
      rw [← Set.ncard_coe_finset]; simpa [Cs] using hcnt
    have hzJ (y : Fin 3 → K) (hy : y ∈ MvPolynomial.zeroLocus K J) (x : ι) (hx : x ∈ Cs) :
        MvPolynomial.aeval y (chartCut dom f g R e d h x) = 0 := by
      rw [← haeval]; exact (MvPolynomial.mem_zeroLocus_iff.mp hy) _ (mem_filter.mp hx).2
    apply hPnp ab hab
    refine persistent_of_two_points dom f g R e d h he hR hh hdB (hPd ab hab) (hα ab hab)
      (hβ ab hab) (hroot ab hab) ?_ z₁ ?_ hne Cs hCs (hzJ _ hz.1) (hzJ _ hz₁.1)
    · rw [← haeval]; exact hz.2
    · rw [← haeval]; exact hz₁.2
  · intro z hz
    obtain ⟨ab, hab, rfl⟩ := mem_image.mp hz
    exact ⟨(hon ab hab).1, (hon ab hab).2, by simp, by simpa using hz⟩
  · intro z hz
    obtain ⟨ab, hab, rfl⟩ := mem_image.mp hz
    refine (hPA ab hab).trans ?_
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard fun x hx ↦ hcut0 ab hab x hx

end Count

end

end LeanVM.Protocol.Whir.AffineCombiner

end

-- LeanVM/Protocol/ToArkLib/Whir/AffineCombinerFold.lean
section

/-!
# An affine fold round

Annex B of the leanVM specification
(`doc/leanvm/body/b-polynomial-commitment-scheme.tex`), `lem:fold-list`, after [CWYZ26],
Thm. 1.1 (Lemma 4.1). Fix an interleaved word with halves `f g : ρ → ι → F` (the lanes whose
folded bit is `0` and `1`), a degree `1 ≤ d`, a threshold `A` with `(A - 1)² > n d`, and
`L := jl n (A - 1) d`. The round's claim is `Λ₀ F + Λ₁ G = c` on pairs `(F, G)` of tuples, for
`F`-linear functionals `Λ₀ Λ₁` (the Annex's `⟨W₀, ·⟩` and `⟨W₁, ·⟩`; that coefficients of index
`2^κ` and above carry no weight is irrelevant here, only linearity is used).

* `foldW dom f g α β = g + (α + β x) f`, the affine fold (`def:affine-fold`).
* `card_foldBadR_le`, relativised to a predicate `Bp` on pairs, as the agreement-set extractor's
  invariant asks: if every pair of `lst(f, g; A - 1, d)` satisfying `Bp` violates the claim, then
  for every table `u₀ v c₀ c₁` (the claimed `⟨W₀, G⟩`, `⟨W₁ − W₀, F⟩`, `⟨W₀, XF⟩`, `⟨W₁, XF⟩`), at
  most `N + 2 L |F|` challenges `(α, β)` (`foldBadR`) let a tuple of `lst(fold; A, d)`, every near
  pair of whose agreement set (`NearPair`: both halves of degree at most `d`, agreeing with
  `(f, g)` there but at one point) satisfies `Bp`, satisfy the new claim
  `(1 - α) Λ₀ P + α Λ₁ P = u₀ + α (c - u₀) + α² v + β c₀ + α β (c₁ - c₀)`, where `N` is the
  number of exceptional pairs of the combiner for the words `g` and `f`. Divided by `|F|²`, this
  is the Annex's `ε_aff + 2L/|E|` when `N ≤ |F|² ε_aff`.

Outside the exceptional pairs, a tuple `P` of the fold's list is `U + (α + β X) V` with
`deg U ≤ d`, `deg V ≤ d - 1`, `U = g` and `V = f` off at most one agreement point, so `(V, U)` is
in `lst(f, g; A - 1, d)` at the same degree `d`. Its true value and the claimed one have the
same shape `a + α (c − a) + α² b + β d + α β e` (true: `a = Λ₀ U`, `c = Λ₀ V + Λ₁ U`,
`b = Λ₁ V − Λ₀ V`, `d = Λ₀ (X V)`, `e = Λ₁ (X V) − Λ₀ (X V)`), so their difference is a
polynomial of degree at most two in `(α, β)`; it is nonzero, for its constant coefficient would
force `a = u₀` and then its `α` coefficient `Λ₀ V + Λ₁ U = c`, which the pair violates. It
vanishes at most at `2 |F|` pairs (`card_quad_zero_le`). The two events are counted over the same
pairs; no independence of the weight's point from the combiner is needed.

In characteristic `2` the claim is the Annex's `u₀ + α (u₀ + c) + α² w + β c₀ + α β (c₀ + c₁)`,
`w = ⟨W₀ + W₁, F⟩`; the form here is the one valid in every characteristic. The weight
`mle W (α, ·)` of the Annex is `(1 - α) W₀ + α W₁`.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial

@[expose] public section

variable {F : Type*} [Field F] [Fintype F] {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]

/-! ## Counting zeros of a quadratic in two variables -/

section Quadratic

variable [DecidableEq F]

/-- A nonzero quadratic `a₀ + α a₁ + α² a₂` has at most two roots. -/
theorem card_quad_roots_le (a₀ a₁ a₂ : F) (h : ¬ (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0)) :
    (univ.filter fun α : F ↦ a₀ + α * a₁ + α ^ 2 * a₂ = 0).card ≤ 2 := by
  classical
  set p : F[X] := C a₀ + C a₁ * X + C a₂ * X ^ 2 with hp
  have hp0 : p ≠ 0 := by
    intro h0
    apply h
    have e := fun n ↦ congrArg (fun q : F[X] ↦ q.coeff n) h0
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    simp [hp, coeff_X, coeff_C, coeff_X_pow] at e0 e1 e2
    exact ⟨e0, e1, e2⟩
  have hdeg : p.natDegree ≤ 2 := by
    rw [hp]
    compute_degree!
  calc (univ.filter fun α : F ↦ a₀ + α * a₁ + α ^ 2 * a₂ = 0).card
      ≤ p.roots.toFinset.card := card_le_card fun α hα ↦ by
        rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot, hp]
        have := (mem_filter.mp hα).2
        simp only [eval_add, eval_mul, eval_C, eval_X, eval_pow]
        linear_combination this
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p
    _ ≤ 2 := hdeg

/-- **A quadratic in two variables.** If `a₀ + α a₁ + α² a₂ + β (b₀ + α b₁)` is not the zero
polynomial, it vanishes at no more than `2 |F|` pairs `(α, β)`: for each `α` it is affine in `β`,
and either `b₀ + α b₁` vanishes for at most one `α`, or the coefficient of `β` is zero and the
quadratic in `α` has at most two roots. -/
theorem card_quad_zero_le (a₀ a₁ a₂ b₀ b₁ : F)
    (h : ¬ (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0 ∧ b₀ = 0 ∧ b₁ = 0)) :
    (univ.filter fun t : F × F ↦
      a₀ + t.1 * a₁ + t.1 ^ 2 * a₂ + t.2 * (b₀ + t.1 * b₁) = 0).card ≤
      2 * Fintype.card F := by
  classical
  set q := Fintype.card F
  let cα : F → F := fun α ↦ a₀ + α * a₁ + α ^ 2 * a₂
  let eα : F → F := fun α ↦ b₀ + α * b₁
  let fib : F → Finset F := fun α ↦ univ.filter fun β ↦ cα α + β * eα α = 0
  have hsub : (univ.filter fun t : F × F ↦
      a₀ + t.1 * a₁ + t.1 ^ 2 * a₂ + t.2 * (b₀ + t.1 * b₁) = 0) ⊆
      univ.biUnion fun α ↦ (fib α).map ⟨fun β ↦ (α, β), fun β β' h ↦ (Prod.mk.inj h).2⟩ := by
    intro t ht
    have ht := (mem_filter.mp ht).2
    exact mem_biUnion.mpr ⟨t.1, mem_univ _, mem_map.mpr ⟨t.2, mem_filter.mpr ⟨mem_univ _, ht⟩,
      rfl⟩⟩
  -- A fiber with a nonzero `β` coefficient has at most one point.
  have hone : ∀ α, eα α ≠ 0 → (fib α).card ≤ 1 := fun α he ↦ card_le_one.mpr fun β hβ β' hβ' ↦ by
    have h1 := (mem_filter.mp hβ).2
    have h2 := (mem_filter.mp hβ').2
    exact mul_right_cancel₀ he (by linear_combination h1 - h2)
  -- A fiber with a zero `β` coefficient is empty or everything.
  have hzero : ∀ α, eα α = 0 → (fib α).card ≤ if cα α = 0 then q else 0 := fun α he ↦ by
    split_ifs with hc
    · exact (card_le_univ _)
    · refine le_of_eq (card_eq_zero.mpr (filter_eq_empty_iff.mpr fun β _ hβ ↦ hc ?_))
      simpa [he] using hβ
  have hsum : (univ.filter fun t : F × F ↦
      a₀ + t.1 * a₁ + t.1 ^ 2 * a₂ + t.2 * (b₀ + t.1 * b₁) = 0).card ≤ ∑ α, (fib α).card :=
    (card_le_card hsub).trans (card_biUnion_le.trans (by simp))
  by_cases hb : b₀ = 0 ∧ b₁ = 0
  · -- The `β` coefficient vanishes everywhere: the quadratic's roots, each a full fiber.
    have ha : ¬ (a₀ = 0 ∧ a₁ = 0 ∧ a₂ = 0) := fun ha ↦ h ⟨ha.1, ha.2.1, ha.2.2, hb.1, hb.2⟩
    have he : ∀ α, eα α = 0 := fun α ↦ by simp [eα, hb.1, hb.2]
    calc _ ≤ ∑ α, (fib α).card := hsum
      _ ≤ ∑ α, (if cα α = 0 then q else 0) := sum_le_sum fun α _ ↦ hzero α (he α)
      _ = (univ.filter fun α ↦ cα α = 0).card * q := by rw [← sum_filter, sum_const, smul_eq_mul]
      _ ≤ 2 * q := Nat.mul_le_mul_right _ (card_quad_roots_le a₀ a₁ a₂ ha)
  · -- The `β` coefficient vanishes for at most one `α`; elsewhere a fiber has one point.
    have hZ : (univ.filter fun α ↦ eα α = 0).card ≤ 1 := card_le_one.mpr fun α hα α' hα' ↦ by
      by_contra hne
      have h1 := (mem_filter.mp hα).2
      have h2 := (mem_filter.mp hα').2
      have hd : (α - α') * b₁ = 0 := by simp only [eα] at h1 h2; linear_combination h1 - h2
      have hb₁ : b₁ = 0 := (mul_eq_zero.mp hd).resolve_left (sub_ne_zero.mpr hne)
      have hb₀ : b₀ = 0 := by simp only [eα, hb₁, mul_zero, add_zero] at h1; exact h1
      exact hb ⟨hb₀, hb₁⟩
    have hfib : ∀ α, (fib α).card ≤ 1 + if eα α = 0 then q else 0 := fun α ↦ by
      by_cases he : eα α = 0
      · simp only [he, ↓reduceIte]
        exact (card_le_univ _).trans (Nat.le_add_left _ _)
      · simp only [he, ↓reduceIte, add_zero]
        exact hone α he
    calc _ ≤ ∑ α, (fib α).card := hsum
      _ ≤ ∑ α, (1 + if eα α = 0 then q else 0) := sum_le_sum fun α _ ↦ hfib α
      _ = q + (univ.filter fun α ↦ eα α = 0).card * q := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
          card_univ, mul_one]
      _ ≤ q + 1 * q := by gcongr
      _ = 2 * q := by ring

end Quadratic

/-! ## The fold -/

/-- **The affine fold** (Annex B, `def:affine-fold`): `g + (α + β x) f`, lane by lane. -/
def foldW (dom : ι ↪ F) (f g : ρ → ι → F) (α β : F) : ρ → ι → F :=
  comb dom g f α β

omit [Fintype F] [DecidableEq ι] [Fintype ρ] in
/-- The fold of a tuple is linear in the affine combiner: `Λ (G + (α + β X) H) =
Λ G + α Λ H + β Λ (X H)`. -/
theorem map_fold (Λ : (ρ → F[X]) →ₗ[F] F) (G H : ρ → F[X]) (α β : F) :
    Λ (fun r ↦ G r + lin α β * H r) = Λ G + α * Λ H + β * Λ (fun r ↦ X * H r) := by
  have : (fun r ↦ G r + lin α β * H r) = G + α • H + β • (fun r ↦ X * H r) := by
    funext r
    simp only [lin, Pi.add_apply, Pi.smul_apply, smul_eq_C_mul]
    ring
  rw [this, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- The claim after a fold round, the weight folded at `α`:
`(1 - α) Λ₀ P + α Λ₁ P = Σ_ι eq(α, ι) (u_ι + α v_ι + β c_ι)`. -/
def ClaimHolds (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (α β c u₀ v c₀ c₁ : F) (P : ρ → F[X]) : Prop :=
  (1 - α) * Λ₀ P + α * Λ₁ P = u₀ + α * (c - u₀) + α ^ 2 * v + β * c₀ + α * β * (c₁ - c₀)

open Classical in
/-- **A near pair**: `p = (F, G)` has both halves of degree at most `d`, and agrees with `(f, g)`
on all of `S` but at most one point. -/
def NearPair (dom : ι ↪ F) (f g : ρ → ι → F) (d : ℕ) (S : Finset ι)
    (p : (ρ → F[X]) × (ρ → F[X])) : Prop :=
  DegLE d p.1 ∧ DegLE d p.2 ∧
    (S.filter fun x ↦ ∃ r, (p.1 r).eval (dom x) ≠ f r x ∨ (p.2 r).eval (dom x) ≠ g r x).card ≤ 1

open Classical in
/-- **The fold round's relativised escapes**: the challenges `(α, β)` after which some tuple of
`lst(fold; A, d)`, every near pair of whose agreement set satisfies `Bp`, satisfies the new
claim. -/
noncomputable def foldBadR (dom : ι ↪ F) (f g : ρ → ι → F) (A d : ℕ)
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c u₀ v c₀ c₁ : F)
    (Bp : (ρ → F[X]) × (ρ → F[X]) → Prop) : Finset (F × F) :=
  univ.filter fun t ↦ ∃ P ∈ tupleList dom (foldW dom f g t.1 t.2) A d,
    (∀ p, NearPair dom f g d (agree dom P (foldW dom f g t.1 t.2)) p → Bp p) ∧
      ClaimHolds Λ₀ Λ₁ t.1 t.2 c u₀ v c₀ c₁ P

variable [DecidableEq F] (dom : ι ↪ F) (f g : ρ → ι → F) {A d : ℕ}

/-- **`lem:fold-list`, relativised.** Let every pair of `lst(f, g; A - 1, d)` satisfying `Bp`
violate the claim `Λ₀ F + Λ₁ G = c`. For every table `u₀ v c₀ c₁`, at most
`|excSet(g, f)| + 2 jl n (A - 1) d |F|` challenges `(α, β)` let a tuple of `lst(fold; A, d)`, all
of whose near pairs satisfy `Bp`, satisfy the new claim. -/
theorem card_foldBadR_le (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c : F) (Bp : (ρ → F[X]) × (ρ → F[X]) → Prop)
    (hviol : ∀ p ∈ pairList dom f g (A - 1) d, Bp p → Λ₀ p.1 + Λ₁ p.2 ≠ c) (u₀ v c₀ c₁ : F) :
    (foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp).card ≤
      (excSet dom g f d A).card + 2 * jl (Fintype.card ι) (A - 1) d * Fintype.card F := by
  classical
  set pairs := (pairList dom f g (A - 1) d).filter Bp
  let B2 : (ρ → F[X]) × (ρ → F[X]) → Finset (F × F) := fun p ↦ univ.filter fun t ↦
    ClaimHolds Λ₀ Λ₁ t.1 t.2 c u₀ v c₀ c₁ fun r ↦ p.2 r + lin t.1 t.2 * p.1 r
  have hB2 : ∀ p ∈ pairs, (B2 p).card ≤ 2 * Fintype.card F := by
    intro p hp
    obtain ⟨hp, hBp⟩ := mem_filter.mp hp
    refine le_trans (card_le_card ?_) (card_quad_zero_le (Λ₀ p.2 - u₀)
      ((Λ₀ p.1 + Λ₁ p.2 - Λ₀ p.2) - (c - u₀)) ((Λ₁ p.1 - Λ₀ p.1) - v)
      (Λ₀ (fun r ↦ X * p.1 r) - c₀)
      ((Λ₁ (fun r ↦ X * p.1 r) - Λ₀ (fun r ↦ X * p.1 r)) - (c₁ - c₀)) ?_)
    · intro t ht
      have ht := (mem_filter.mp ht).2
      simp only [ClaimHolds, map_fold] at ht
      exact mem_filter.mpr ⟨mem_univ _, by linear_combination ht⟩
    · rintro ⟨ha₀, ha₁, -, -, -⟩
      apply hviol p hp hBp
      linear_combination ha₁ + ha₀
  have hsub : foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp ⊆
      excSet dom g f d A ∪ pairs.biUnion B2 := by
    intro t ht
    obtain ⟨P, hP, hpull, hclaim⟩ := (mem_filter.mp ht).2
    rw [mem_tupleList] at hP
    by_cases hE : IsExceptional dom g f d A t.1 t.2
    · exact mem_union_left _ ((mem_excSet _ _ _ _ _ _).mpr hE)
    obtain ⟨U, V, hU, hV, hPUV, hloss⟩ : ∃ U V, IsWitness dom g f d t.1 t.2 P U V := by
      by_contra hw
      exact hE ⟨P, hP.1, hP.2, hw⟩
    let p : (ρ → F[X]) × (ρ → F[X]) := (V, U)
    set S := agree dom P (comb dom g f t.1 t.2) with hS
    have hagr : S.filter (fun x ↦ ¬ ∃ r, (U r).eval (dom x) ≠ g r x ∨
        (V r).eval (dom x) ≠ f r x) ⊆ agree dom p.1 f ∩ agree dom p.2 g := by
      intro x hx
      obtain ⟨-, hx⟩ := mem_filter.mp hx
      simp only [not_exists, not_or, not_not] at hx
      exact mem_inter.mpr ⟨(mem_agree _ _ _ _).mpr fun r ↦ (hx r).2,
        (mem_agree _ _ _ _).mpr fun r ↦ (hx r).1⟩
    have hcardS : A ≤ S.card := hP.2
    have hsplit := card_filter_add_card_filter_not (s := S) (fun x ↦ ∃ r,
      (U r).eval (dom x) ≠ g r x ∨ (V r).eval (dom x) ≠ f r x)
    have hloss' : (S.filter fun x ↦ ∃ r, (U r).eval (dom x) ≠ g r x ∨
        (V r).eval (dom x) ≠ f r x).card ≤ 1 := by
      convert hloss
    have hA1 : A - 1 ≤ (agree dom p.1 f ∩ agree dom p.2 g).card :=
      le_trans (by omega) (card_le_card hagr)
    have hdV : DegLE d V := fun r ↦ (hV r).trans (Nat.sub_le _ _)
    have hnear : NearPair dom f g d (agree dom P (foldW dom f g t.1 t.2)) p := by
      refine ⟨hdV, hU, le_trans (le_of_eq (congrArg Finset.card ?_)) hloss'⟩
      ext x
      simp only [mem_filter, hS, foldW]
      exact and_congr_right fun _ ↦ exists_congr fun r ↦ or_comm
    have hp : p ∈ pairs :=
      mem_filter.mpr ⟨(mem_pairList _ _ _ _ _ _).mpr ⟨hdV, hU, hA1⟩, hpull p hnear⟩
    refine mem_union_right _ (mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩)
    have hPeq : (fun r ↦ p.2 r + lin t.1 t.2 * p.1 r) = P := by
      funext r; exact (hPUV r).symm
    rw [hPeq]
    exact hclaim
  calc (foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp).card
      ≤ (excSet dom g f d A).card + (pairs.biUnion B2).card :=
        (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ (excSet dom g f d A).card + pairs.card * (2 * Fintype.card F) := by
        gcongr
        exact card_biUnion_le_card_mul _ _ _ hB2
    _ ≤ (excSet dom g f d A).card + jl (Fintype.card ι) (A - 1) d * (2 * Fintype.card F) := by
        gcongr
        exact (card_filter_le _ _).trans (card_pairList_le_jl dom f g (A - 1) d hgap)
    _ = _ := by ring

end
end LeanVM.Protocol.Whir.AffineCombiner

end

-- LeanVM/Protocol/ToArkLib/Whir/AffineCombinerPacking.lean
section

/-!
# Packing lanes

[CWYZ26], proof of Theorem 5.2 ("Higher-arity interleavings"): fix an extension `L` of `F`
and `F`-linearly independent `b : ρ → L`. A tuple of lanes `w : ρ → ι → F` packs into the word
`Σ_r w r · b r` over `L`, a tuple of polynomials `P : ρ → F[X]` into `Σ_r P r · b r ∈ L[X]`, and
agreement of the packed objects at a domain point is agreement of every lane. The challenges stay
in `F`.

`excSet_subset_excSetL`: an exceptional pair of the lanes is an exceptional pair of the packed
word. A witness `Ũ`, `Ṽ` over `L` for the packed tuple would project, coefficient by coefficient,
along an `F`-linear left inverse `π` of `c ↦ Σ_r c_r b_r`, to witnesses of the lanes
(`proj`, which commutes with evaluation at points of `F` and with multiplication by `α + β X`).

`exists_packing`: such `b` and `π` exist in `AlgebraicClosure F` for a finite field `F` (an
algebraically closed field is infinite, so infinite-dimensional over a finite `F`).
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial

@[expose] public section

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-! ## Projecting coefficients -/

section Proj

/-- Apply an `F`-linear map `φ : L → F` to every coefficient. -/
noncomputable def proj (φ : L →ₗ[F] F) (Q : L[X]) : F[X] :=
  ∑ k ∈ range (Q.natDegree + 1), C (φ (Q.coeff k)) * X ^ k

@[simp] theorem coeff_proj (φ : L →ₗ[F] F) (Q : L[X]) (k : ℕ) :
    (proj φ Q).coeff k = φ (Q.coeff k) := by
  simp only [proj, finsetSum_coeff, coeff_C_mul_X_pow, sum_ite_eq, mem_range]
  split
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

theorem natDegree_proj_le (φ : L →ₗ[F] F) (Q : L[X]) : (proj φ Q).natDegree ≤ Q.natDegree :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_proj, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hk), map_zero]

theorem proj_add (φ : L →ₗ[F] F) (Q Q' : L[X]) : proj φ (Q + Q') = proj φ Q + proj φ Q' := by
  ext k; simp

theorem proj_linL_mul (φ : L →ₗ[F] F) (α β : F) (Q : L[X]) :
    proj φ (linL α β * Q) = lin α β * proj φ Q := by
  ext k
  simp only [coeff_proj, linL, lin, add_mul, coeff_add, coeff_C_mul, mul_assoc]
  rcases k with _ | k
  · simp [← Algebra.smul_def]
  · simp only [coeff_X_mul, ← Algebra.smul_def, map_add, map_smul, smul_eq_mul, coeff_proj]

theorem eval_proj (φ : L →ₗ[F] F) (Q : L[X]) (a : F) :
    (proj φ Q).eval a = φ (Q.eval (algebraMap F L a)) := by
  rw [eval_eq_sum_range' (n := Q.natDegree + 1) (Nat.lt_succ_of_le (natDegree_proj_le φ Q)),
    eval_eq_sum_range, map_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [coeff_proj, ← map_pow, mul_comm (Q.coeff k), ← Algebra.smul_def, map_smul, smul_eq_mul,
    mul_comm]

end Proj

/-! ## Packing -/

section Packing

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]

/-- The packed word `Σ_r w r · b r`. -/
def packW (b : ρ → L) (w : ρ → ι → F) : ι → L := fun x ↦ ∑ r, algebraMap F L (w r x) * b r

/-- The packed polynomial `Σ_r P r · b r`. -/
noncomputable def packP (b : ρ → L) (P : ρ → F[X]) : L[X] :=
  ∑ r, (P r).map (algebraMap F L) * C (b r)

theorem natDegree_packP_le (b : ρ → L) {d : ℕ} {P : ρ → F[X]} (hP : DegLE d P) :
    (packP b P).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun r _ ↦ ?_
  exact (natDegree_mul_le).trans (by simpa using hP r)

theorem eval_packP (b : ρ → L) (P : ρ → F[X]) (a : F) :
    (packP b P).eval (algebraMap F L a) = ∑ r, algebraMap F L ((P r).eval a) * b r := by
  simp [packP, eval_finsetSum, eval_map, eval₂_at_apply]

theorem coeff_packP (b : ρ → L) (P : ρ → F[X]) (k : ℕ) :
    (packP b P).coeff k = ∑ r, algebraMap F L ((P r).coeff k) * b r := by
  simp [packP, coeff_mul_C]

variable (dom : ι ↪ F) (b : ρ → L) (π : L →ₗ[F] (ρ → F))
  (hπ : ∀ c : ρ → F, π (∑ r, algebraMap F L (c r) * b r) = c)

include hπ in
theorem proj_packP (P : ρ → F[X]) (r : ρ) :
    proj ((LinearMap.proj r).comp π) (packP b P) = P r := by
  ext k
  rw [coeff_proj, coeff_packP]
  exact congrFun (hπ fun s ↦ (P s).coeff k) r

omit [DecidableEq ι] in
include hπ in
/-- **Packing** ([CWYZ26], proof of Thm. 5.2): every exceptional pair of the lanes `(f, g)` is an
exceptional pair of the packed word. -/
theorem excSet_subset_excSetL [Fintype F] (f g : ρ → ι → F) (d A : ℕ) :
    excSet dom f g d A ⊆ excSetL dom (packW b f) (packW b g) d A := by
  classical
  intro p hp
  obtain ⟨P, hP, hA, hno⟩ := (mem_excSet _ _ _ _ _ _).mp hp
  -- Lane agreement implies packed agreement.
  have hsub : agree dom P (comb dom f g p.1 p.2) ⊆
      agreeL dom (packW b f) (packW b g) (packP b P) p.1 p.2 := by
    intro x hx
    rw [mem_agree] at hx
    rw [mem_agreeL, pt, eval_packP, eval_linL, packW, packW, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [hx r, comb]
    simp only [map_add, map_mul]
    ring
  refine mem_filter.mpr ⟨mem_univ _, packP b P, natDegree_packP_le b hP,
    hA.trans (card_le_card hsub), ?_⟩
  rintro ⟨U, V, hU, hV, hPUV, hloss⟩
  apply hno
  let πr : ρ → L →ₗ[F] F := fun r ↦ (LinearMap.proj r).comp π
  refine ⟨fun r ↦ proj (πr r) U, fun r ↦ proj (πr r) V, fun r ↦ (natDegree_proj_le _ _).trans hU,
    fun r ↦ (natDegree_proj_le _ _).trans hV, fun r ↦ ?_, ?_⟩
  · rw [← proj_packP b π hπ P r, hPUV, proj_add, proj_linL_mul]
  · refine le_trans (card_le_card fun x hx ↦ ?_) hloss
    obtain ⟨hx, hbad⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hsub hx, ?_⟩
    by_contra hgood
    push Not at hgood
    obtain ⟨r, hr⟩ := hbad
    have hf : π (packW b f x) = fun s ↦ f s x := hπ fun s ↦ f s x
    have hg : π (packW b g x) = fun s ↦ g s x := hπ fun s ↦ g s x
    rcases hr with hr | hr
    · apply hr
      rw [eval_proj, ← pt, hgood.1]
      exact congrFun hf r
    · apply hr
      rw [eval_proj, ← pt, hgood.2]
      exact congrFun hg r

end Packing

/-! ## Existence of a packing -/

/-- **A packing exists**: over a finite field `F`, the algebraic closure contains `|ρ|`
`F`-independent elements `b`, with an `F`-linear left inverse `π` of `c ↦ Σ_r c_r b_r`. -/
theorem exists_packing {ρ : Type*} [Fintype ρ] [Finite F] :
    ∃ (b : ρ → AlgebraicClosure F) (π : AlgebraicClosure F →ₗ[F] (ρ → F)),
      ∀ c : ρ → F, π (∑ r, algebraMap F (AlgebraicClosure F) (c r) * b r) = c := by
  classical
  set K := AlgebraicClosure F
  -- `K` is infinite, hence not finite-dimensional over the finite field `F`.
  have hinf : ¬ Module.Finite F K := fun h ↦ by
    have := h
    have : Finite K := Module.finite_of_finite F
    exact not_finite K
  -- An injective linear map from `ρ → F`.
  obtain ⟨b, hb⟩ : ∃ b : ρ → K, LinearIndependent F b := by
    have hrank : (Fintype.card ρ : Cardinal) ≤ Module.rank F K := by
      by_contra h
      exact hinf (Module.rank_lt_aleph0_iff.mp ((not_le.mp h).trans Cardinal.natCast_lt_aleph0))
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hrank
    exact ⟨v ∘ Fintype.equivFin ρ, hv.comp _ (Fintype.equivFin ρ).injective⟩
  let φ : (ρ → F) →ₗ[F] K := Fintype.linearCombination F b
  have hφ : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact linearIndependent_iff_injective_fintypeLinearCombination.mp hb
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective φ hφ
  refine ⟨b, π, fun c ↦ ?_⟩
  have := LinearMap.congr_fun hπ c
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
  have e : φ c = ∑ r, algebraMap F K (c r) * b r := by
    simp [φ, Fintype.linearCombination_apply, Algebra.smul_def]
  rw [← e]
  exact this

end
end LeanVM.Protocol.Whir.AffineCombiner

end

-- LeanVM/Protocol/ToArkLib/Whir/AffineCombinerInterpolation.lean
section

/-!
# Interpolation along affine lines

[CWYZ26], Lemma 4.2, with the interpolation inequality of Annex B, `def:epsaff` (ii).
Fix words `f g : ι → L` on the points `pt x`, integers `1 ≤ d`, `1 ≤ m`, `A`, `D`, and
`M = bigM d A m D`. If `equations n d A m D < unknowns d A m D`, there is a nonzero
`Q ∈ L[X, Y, Z]` (`MvPolynomial (Fin 3) L`, variables `0, 1, 2`) whose monomials `X^i Y^t Z^j`
have `t + j ≤ D`, `j ≤ M` and `i + t + d j < m A`, such that for every line `a + b X` and every `P`
of degree at most `d` agreeing with `f + (a + b x) g` on at least `A` points,
`Q(X, a + b X, P(X)) = 0` (`exists_interpolant`).

The unknowns are the coefficients `c_{i,t,j}`, `j ≤ M`, `i < m A - D - d j`, `t ≤ D - j`
(`idxSet`, of size `unknowns`). For a point `x` with values `f_x, g_x`, write
`Q(X, Y, Z) = Σ_{r, s} E_{x, r, s}(Y) (X - x)^r (Z - f_x - Y g_x)^s`; the constraints say that
`E_{x, r, s} = 0` for `r + s < m` (`eqSet`, `D - s + 1` coefficients each, `equations` in all,
since `deg E_{x, r, s} ≤ D - s` and `E_{x, r, s} = 0` for `s > M`). Then `(X - x)^m` divides
`Q(X, a + b X, P(X))` at every agreement point `x`, since `X - x` divides
`P - f_x - (a + b X) g_x` there (`dvd_evalSum_of_ePoly`), and a nonzero `Q(X, a + bX, P(X))` has
degree below `m A`.

The proof is univariate: `E_{x, r, s}` is written out (`ePoly`), and the identity above is the
binomial expansion of `X^i = ((X - x) + x)^i` and `P^j = ((P - w) + w)^j`
(`evalSum_eq_sum_ePoly`).
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial

@[expose] public section

variable {L : Type*} [Field L]

/-! ## Index sets -/

/-- The unknowns `(j, (i, t))`: `j ≤ M`, `i < m A - D - d j`, `t ≤ D - j`. -/
def idxSet (d A m D : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (range (bigM d A m D + 1)).sigma fun j ↦ range (m * A - D - d * j) ×ˢ range (D - j + 1)

/-- The constraints `(s, (r, k))` at one point: `s ≤ min(m - 1, M)`, `r < m - s`, `k ≤ D - s`. -/
def eqSet (d A m D : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (range (min (m - 1) (bigM d A m D) + 1)).sigma fun s ↦ range (m - s) ×ˢ range (D - s + 1)

theorem card_idxSet (d A m D : ℕ) : (idxSet d A m D).card = unknowns d A m D := by
  simp [idxSet, unknowns, card_sigma, card_product]

theorem card_eqSet (d A m D : ℕ) :
    (eqSet d A m D).card = ∑ s ∈ range (min (m - 1) (bigM d A m D) + 1), (m - s) * (D - s + 1) := by
  simp [eqSet, card_sigma, card_product]

theorem mem_idxSet {d A m D : ℕ} {e : Σ _ : ℕ, ℕ × ℕ} (he : e ∈ idxSet d A m D) :
    e.1 ≤ bigM d A m D ∧ e.2.1 + d * e.1 < m * A - D ∧ e.2.2 + e.1 ≤ D := by
  simp only [idxSet, mem_sigma, mem_range, mem_product] at he
  refine ⟨by omega, by omega, ?_⟩
  have : e.1 ≤ D := (Nat.lt_succ_iff.mp he.1).trans (min_le_left _ _)
  omega

/-! ## The polynomials `E_{x, r, s}` -/

/-- The term of the unknown `e = (j, (i, t))` in `E_{x, r, s}(Y)`:
`C(i, r) x^(i - r) C(j, s) Y^t (f_x + Y g_x)^(j - s)`. -/
noncomputable def eTerm (x fx gx : L) (s r : ℕ) (e : Σ _ : ℕ, ℕ × ℕ) : L[X] :=
  C ((e.2.1.choose r : L) * x ^ (e.2.1 - r) * (e.1.choose s : L)) * X ^ e.2.2 *
    (C fx + X * C gx) ^ (e.1 - s)

/-- `E_{x, r, s}(Y) = Σ_e c_e · eTerm`. -/
noncomputable def ePoly {d A m D : ℕ} (c : idxSet d A m D → L) (x fx gx : L) (s r : ℕ) : L[X] :=
  ∑ e : idxSet d A m D, C (c e) * eTerm x fx gx s r e

theorem natDegree_eTerm_le {d A m D : ℕ} (x fx gx : L) (s r : ℕ) {e : Σ _ : ℕ, ℕ × ℕ}
    (he : e ∈ idxSet d A m D) : (eTerm x fx gx s r e).natDegree ≤ D - s := by
  obtain ⟨-, -, hD⟩ := mem_idxSet he
  by_cases hs : s ≤ e.1
  · unfold eTerm
    refine (natDegree_mul_le).trans ?_
    have h1 : (C fx + X * C gx : L[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_mul_le).trans (by simp)))
    have h2 := (natDegree_pow_le (p := (C fx + X * C gx : L[X])) (n := e.1 - s)).trans
      (Nat.mul_le_mul_left _ h1)
    have h3 : (C ((e.2.1.choose r : L) * x ^ (e.2.1 - r) * (e.1.choose s : L)) *
        X ^ e.2.2 : L[X]).natDegree ≤ e.2.2 := (natDegree_C_mul_le _ _).trans (by simp)
    omega
  · have : (e.1.choose s : L) = 0 := by rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    simp [eTerm, this]

theorem natDegree_ePoly_le {d A m D : ℕ} (c : idxSet d A m D → L) (x fx gx : L) (s r : ℕ) :
    (ePoly c x fx gx s r).natDegree ≤ D - s :=
  natDegree_sum_le_of_forall_le _ _ fun e _ ↦
    (natDegree_C_mul_le _ _).trans (natDegree_eTerm_le x fx gx s r e.2)

/-- `E_{x, r, s} = 0` when `s > M`: every unknown has `j ≤ M < s`. -/
theorem ePoly_eq_zero_of_lt {d A m D : ℕ} (c : idxSet d A m D → L) (x fx gx : L) {s : ℕ}
    (r : ℕ) (hs : bigM d A m D < s) : ePoly c x fx gx s r = 0 := by
  refine sum_eq_zero fun e _ ↦ ?_
  have : (e.1.1.choose s : L) = 0 := by
    rw [Nat.choose_eq_zero_of_lt (by have := (mem_idxSet e.2).1; omega), Nat.cast_zero]
  simp [eTerm, this]

/-! ## The binomial regrouping -/

/-- `Q(X, ℓ, P) = Σ_e c_e X^i ℓ^t P^j`. -/
noncomputable def evalSum {d A m D : ℕ} (c : idxSet d A m D → L) (ℓ P : L[X]) : L[X] :=
  ∑ e : idxSet d A m D, C (c e) * X ^ e.1.2.1 * ℓ ^ e.1.2.2 * P ^ e.1.1

/-- Extending a binomial sum `Σ_{r ≤ i}` to `Σ_{r < R}`, `i < R`. -/
private theorem add_pow_extend (a b : L[X]) (i R : ℕ) (hR : i < R) :
    (a + b) ^ i = ∑ r ∈ range R, a ^ r * b ^ (i - r) * (i.choose r : L[X]) := by
  rw [add_pow]
  refine sum_subset (fun r hr ↦ mem_range.mpr ((mem_range.mp hr).trans_le hR)) fun r _ hr ↦ ?_
  rw [Nat.choose_eq_zero_of_lt (by simpa using hr), Nat.cast_zero, mul_zero]

/-- **The regrouping**: `Q(X, ℓ, P) = Σ_{s ≤ M} Σ_{r < m A} E_{x, r, s}(ℓ) (X - x)^r (P - w)^s`,
with `w = f_x + ℓ g_x`. -/
theorem evalSum_eq_sum_ePoly {d A m D : ℕ} (c : idxSet d A m D → L) (x fx gx : L) (ℓ P : L[X]) :
    evalSum c ℓ P = ∑ s ∈ range (bigM d A m D + 1), ∑ r ∈ range (m * A),
      (ePoly c x fx gx s r).comp ℓ * (X - C x) ^ r * (P - (C fx + ℓ * C gx)) ^ s := by
  set w := C fx + ℓ * C gx
  have hterm (e : idxSet d A m D) : C (c e) * X ^ e.1.2.1 * ℓ ^ e.1.2.2 * P ^ e.1.1 =
      ∑ s ∈ range (bigM d A m D + 1), ∑ r ∈ range (m * A),
        C (c e) * (eTerm x fx gx s r e.1).comp ℓ * (X - C x) ^ r * (P - w) ^ s := by
    obtain ⟨hj, hi, -⟩ := mem_idxSet e.2
    have hX : (X : L[X]) ^ e.1.2.1 = ((X - C x) + C x) ^ e.1.2.1 := by rw [sub_add_cancel]
    have hP : P ^ e.1.1 = ((P - w) + w) ^ e.1.1 := by rw [sub_add_cancel]
    rw [hX, hP, add_pow_extend _ _ _ (m * A) (by omega),
      add_pow_extend _ _ _ (bigM d A m D + 1) (by omega)]
    simp only [mul_sum, sum_mul]
    refine sum_congr rfl fun s _ ↦ sum_congr rfl fun r _ ↦ ?_
    simp only [eTerm, w, mul_comp, C_comp, X_comp, pow_comp, add_comp, map_mul, map_pow,
      map_natCast, natCast_comp]
    ring
  rw [evalSum, sum_congr rfl fun e _ ↦ hterm e, sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [← sum_mul, ← sum_mul]
  congr 2
  simp only [ePoly, Polynomial.sum_comp, mul_comp, C_comp]

/-- **Vanishing to order `m`**: if `E_{x, r, s} = 0` for `r + s < m` and `P(x) = f_x + ℓ(x) g_x`,
then `(X - x)^m` divides `Q(X, ℓ, P)`. -/
theorem dvd_evalSum_of_ePoly {d A m D : ℕ} (c : idxSet d A m D → L) (x fx gx : L) (ℓ P : L[X])
    (hE : ∀ s r, r + s < m → ePoly c x fx gx s r = 0)
    (hx : P.eval x = fx + ℓ.eval x * gx) : (X - C x) ^ m ∣ evalSum c ℓ P := by
  rw [evalSum_eq_sum_ePoly c x fx gx]
  refine dvd_sum fun s _ ↦ dvd_sum fun r _ ↦ ?_
  by_cases hrs : r + s < m
  · rw [hE s r hrs]; simp
  · have hroot : X - C x ∣ P - (C fx + ℓ * C gx) := by
      rw [dvd_iff_isRoot]
      simp [hx]
    have : (X - C x) ^ m ∣ (X - C x) ^ r * (P - (C fx + ℓ * C gx)) ^ s :=
      (pow_dvd_pow _ (not_lt.mp hrs)).trans (by
        rw [pow_add]; exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hroot s))
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right this _

/-- The degree of `Q(X, ℓ, P)` is below `m A` when `deg ℓ ≤ 1` and `deg P ≤ d`. -/
theorem natDegree_evalSum_lt {d A m D : ℕ} (hmA : 0 < m * A) (c : idxSet d A m D → L)
    (ℓ P : L[X]) (hℓ : ℓ.natDegree ≤ 1) (hP : P.natDegree ≤ d) :
    (evalSum c ℓ P).natDegree < m * A := by
  refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := m * A - 1) fun e _ ↦ ?_)
    (by omega)
  obtain ⟨-, hi, hD⟩ := mem_idxSet e.2
  refine (natDegree_mul_le).trans ?_
  have h1 := (natDegree_mul_le (p := C (c e) * X ^ e.1.2.1) (q := ℓ ^ e.1.2.2))
  have h2 : (C (c e) * X ^ e.1.2.1 : L[X]).natDegree ≤ e.1.2.1 :=
    (natDegree_C_mul_le _ _).trans (by simp)
  have h3 := (natDegree_pow_le (p := ℓ) (n := e.1.2.2)).trans (Nat.mul_le_mul_left _ hℓ)
  have h4 := (natDegree_pow_le (p := P) (n := e.1.1)).trans (Nat.mul_le_mul_left _ hP)
  have : e.1.2.1 + e.1.2.2 + d * e.1.1 ≤ m * A - 1 := by
    have : e.1.1 ≤ D := by omega
    rw [mul_comm d] at hi ⊢
    omega
  rw [mul_comm e.1.1 d] at h4
  omega

/-! ## The linear system -/

variable {F : Type*} [Field F] [Algebra F L] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The constraint map: the coefficient of `Y^k` in `E_{x, r, s}` at every point and every
`(s, (r, k)) ∈ eqSet`. -/
noncomputable def constraintMap (dom : ι ↪ F) (f g : ι → L) (d A m D : ℕ) :
    (idxSet d A m D → L) →ₗ[L] (ι × eqSet d A m D → L) where
  toFun c q := (ePoly c (pt dom q.1) (f q.1) (g q.1) q.2.1.1 q.2.1.2.1).coeff q.2.1.2.2
  map_add' c c' := by
    funext q
    simp [ePoly, add_mul, sum_add_distrib]
  map_smul' a c := by
    funext q
    simp [ePoly, mul_assoc, mul_sum]

omit [Fintype ι] [DecidableEq ι] in
/-- **Lemma 4.2, the polynomial identity**: a solution of the constraints vanishes along every
line `ℓ` of degree at most `1` and every candidate of degree at most `d` agreeing with
`f + ℓ g` on at least `A` points. -/
theorem evalSum_eq_zero (dom : ι ↪ F) (f g : ι → L) {d A m D : ℕ} (hm : 1 ≤ m)
    (c : idxSet d A m D → L) (hc : constraintMap dom f g d A m D c = 0) (ℓ P : L[X])
    (hℓ : ℓ.natDegree ≤ 1) (hP : P.natDegree ≤ d)
    (S : Finset ι) (hS : A ≤ S.card) (hagree : ∀ x ∈ S, P.eval (pt dom x) = f x + ℓ.eval (pt dom x) * g x) :
    evalSum c ℓ P = 0 := by
  classical
  -- At every point, `E_{x, r, s} = 0` for `r + s < m`.
  have hE : ∀ x, ∀ s r, r + s < m → ePoly c (pt dom x) (f x) (g x) s r = 0 := by
    intro x s r hrs
    by_cases hsM : s ≤ bigM d A m D
    · refine AddMonoidAlgebra.ext <| Finsupp.ext fun k ↦ ?_
      rw [coeff_zero]
      by_cases hk : k ≤ D - s
      · have hq : (⟨s, (r, k)⟩ : Σ _ : ℕ, ℕ × ℕ) ∈ eqSet d A m D := by
          simp only [eqSet, mem_sigma, mem_range, mem_product]
          refine ⟨?_, by omega, by omega⟩
          have : s ≤ m - 1 := by omega
          exact Nat.lt_succ_of_le (le_min this hsM)
        exact congrFun hc (x, ⟨_, hq⟩)
      · exact coeff_eq_zero_of_natDegree_lt ((natDegree_ePoly_le c _ _ _ s r).trans_lt
          (by omega))
    · exact ePoly_eq_zero_of_lt c _ _ _ r (by omega)
  by_contra hne
  have hdvd : ∏ x ∈ S, (X - C (pt dom x)) ^ m ∣ evalSum c ℓ P := by
    refine Finset.prod_dvd_of_coprime ?_ fun x hx ↦
      dvd_evalSum_of_ePoly c _ _ _ ℓ P (hE x) (hagree x hx)
    intro x _ y _ hxy
    exact ((pairwise_coprime_X_sub_C (pt_injective dom)) hxy).pow
  have hdeg := natDegree_le_of_dvd hdvd hne
  rw [natDegree_prod _ _ fun x _ ↦ pow_ne_zero _ (X_sub_C_ne_zero _)] at hdeg
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, sum_const, smul_eq_mul] at hdeg
  have hmA : 0 < m * A ∨ A = 0 := by
    rcases Nat.eq_zero_or_pos A with h | h
    · exact Or.inr h
    · exact Or.inl (Nat.mul_pos (by omega) h)
  rcases hmA with hmA | hA0
  · have := natDegree_evalSum_lt hmA c ℓ P hℓ hP
    have : m * A ≤ S.card * m := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hS
    omega
  · -- `A = 0`: no unknowns, since `m A - D - d j = 0`.
    apply hne
    refine sum_eq_zero fun e _ ↦ ?_
    have := (mem_idxSet e.2).2.1
    have h0 : m * A - D = 0 := by simp [hA0]
    omega

omit [DecidableEq ι] in
/-- **Lemma 4.2, existence**: if the interpolation inequality holds, the constraint map has a
nonzero solution. -/
theorem exists_ne_zero_constraint (dom : ι ↪ F) (f g : ι → L) {d A m D : ℕ}
    (hineq : equations (Fintype.card ι) d A m D < unknowns d A m D) :
    ∃ c : idxSet d A m D → L, c ≠ 0 ∧ constraintMap dom f g d A m D c = 0 := by
  have hrank : Module.finrank L (ι × eqSet d A m D → L) <
      Module.finrank L (idxSet d A m D → L) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, card_idxSet, card_eqSet]
    exact hineq
  obtain ⟨c, hc, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := constraintMap dom f g d A m D) hrank)
  exact ⟨c, hne, hc⟩

/-! ## The interpolating polynomial -/

/-- The exponent `X^i Y^t Z^j` of the unknown `(j, (i, t))`. -/
noncomputable def expo (e : Σ _ : ℕ, ℕ × ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 e.2.1 + Finsupp.single 1 e.2.2 + Finsupp.single 2 e.1

@[simp] theorem expo_zero (e : Σ _ : ℕ, ℕ × ℕ) : expo e 0 = e.2.1 := by simp [expo]
@[simp] theorem expo_one (e : Σ _ : ℕ, ℕ × ℕ) : expo e 1 = e.2.2 := by simp [expo]
@[simp] theorem expo_two (e : Σ _ : ℕ, ℕ × ℕ) : expo e 2 = e.1 := by simp [expo]

theorem expo_injective : Function.Injective expo := by
  intro e e' h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  have h2 := congrArg (· 2) h
  simp only [expo_zero, expo_one, expo_two] at h0 h1 h2
  obtain ⟨j, i, t⟩ := e
  obtain ⟨j', i', t'⟩ := e'
  simp only at h0 h1 h2
  subst h0 h1 h2
  rfl

/-- The polynomial `Q = Σ_e c_e X^i Y^t Z^j`. -/
noncomputable def interpolant {d A m D : ℕ} (c : idxSet d A m D → L) : MvPolynomial (Fin 3) L :=
  ∑ e : idxSet d A m D, MvPolynomial.monomial (expo e.1) (c e)

theorem coeff_interpolant {d A m D : ℕ} (c : idxSet d A m D → L) (e : idxSet d A m D) :
    (interpolant c).coeff (expo e.1) = c e := by
  classical
  rw [interpolant, MvPolynomial.coeff_sum]
  rw [sum_eq_single e (fun e' _ hne ↦ by
      rw [MvPolynomial.coeff_monomial]
      split_ifs with h
      · exact absurd (Subtype.ext (expo_injective h)) hne
      · rfl) (by simp)]
  simp

theorem interpolant_ne_zero {d A m D : ℕ} {c : idxSet d A m D → L} (hc : c ≠ 0) :
    interpolant c ≠ 0 := by
  intro h
  apply hc
  funext e
  rw [← coeff_interpolant c e, h]
  simp

theorem aeval_interpolant {d A m D : ℕ} (c : idxSet d A m D → L) (ℓ P : L[X]) :
    MvPolynomial.aeval ![X, ℓ, P] (interpolant c) = evalSum c ℓ P := by
  rw [interpolant, map_sum, evalSum]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [MvPolynomial.aeval_monomial, expo, Finsupp.prod_add_index' (by simp) (by simp [pow_add]),
    Finsupp.prod_add_index' (by simp) (by simp [pow_add]), Finsupp.prod_single_index (by simp),
    Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp)]
  simp only [Polynomial.algebraMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Algebra.algebraMap_self,
    RingHom.id_apply]
  ring

theorem support_interpolant {d A m D : ℕ} (c : idxSet d A m D → L) :
    ∀ s ∈ (interpolant c).support,
      s 1 + s 2 ≤ D ∧ s 2 ≤ bigM d A m D ∧ s 0 + s 1 + d * s 2 < m * A := by
  classical
  intro s hs
  obtain ⟨e, -, he⟩ := mem_biUnion.mp (MvPolynomial.support_sum hs)
  have hse : s = expo e.1 := by
    by_contra hne
    refine (MvPolynomial.mem_support_iff.mp he) ?_
    rw [MvPolynomial.coeff_monomial]
    split_ifs with h
    · exact absurd h.symm hne
    · rfl
  subst hse
  obtain ⟨hj, hi, hD⟩ := mem_idxSet e.2
  simp only [expo_zero, expo_one, expo_two]
  refine ⟨by omega, hj, ?_⟩
  have : e.1.2.2 ≤ D := by omega
  omega

omit [DecidableEq ι] in
/-- **[CWYZ26, Lemma 4.2]**: if `1 ≤ m` and the interpolation inequality holds, a nonzero
`Q ∈ L[X, Y, Z]` with monomials `X^i Y^t Z^j`, `t + j ≤ D`, `j ≤ M`, `i + t + d j < m A`, vanishes
at `(X, ℓ, P)` for every `ℓ` of degree at most `1` and every `P` of degree at most `d` agreeing with
`f + ℓ g` on at least `A` points. -/
theorem exists_interpolant (dom : ι ↪ F) (f g : ι → L) {d A m D : ℕ} (hm : 1 ≤ m)
    (hineq : equations (Fintype.card ι) d A m D < unknowns d A m D) :
    ∃ Q : MvPolynomial (Fin 3) L, Q ≠ 0 ∧
      (∀ s ∈ Q.support, s 1 + s 2 ≤ D ∧ s 2 ≤ bigM d A m D ∧ s 0 + s 1 + d * s 2 < m * A) ∧
      ∀ ℓ P : L[X], ℓ.natDegree ≤ 1 → P.natDegree ≤ d → ∀ S : Finset ι, A ≤ S.card →
        (∀ x ∈ S, P.eval (pt dom x) = f x + ℓ.eval (pt dom x) * g x) →
        MvPolynomial.aeval ![X, ℓ, P] Q = 0 := by
  obtain ⟨c, hc, hker⟩ := exists_ne_zero_constraint dom f g hineq
  refine ⟨interpolant c, interpolant_ne_zero hc, support_interpolant c,
    fun ℓ P hℓ hP S hS hagree ↦ ?_⟩
  rw [aeval_interpolant]
  exact evalSum_eq_zero dom f g hm c hker ℓ P hℓ hP S hS hagree

end
end LeanVM.Protocol.Whir.AffineCombiner

end

-- LeanVM/Protocol/ToArkLib/Whir/AffineCombinerMca.lean
section

/-!
# Affine MCA and the fold round, assembled

Annex B of the leanVM specification, `thm:mca-affine` and `lem:fold-list`, in
counting form, over a finite field `F` with `q = |F|`, a domain of `n` points, and words with any
finite number of lanes.

* `card_excSet_le_persistent_add`: the exceptional pairs of the lanes number at most the
  persistent term `jl n B (d + 1) max(q, C(n, 2))` plus the non-persistent exceptional pairs of the
  packed word over any packing field ([CWYZ26], Lemmas 4.4 and 4.5, and the proof of Theorem 5.2).
* `NonpersistentCount L dom d A m D B`: every word pair over `L` has at most
  `D² + 4 d² M² D³ (n/(A - B))²` non-persistent exceptional pairs ([CWYZ26, Lemmas 4.2, 4.3 and
  4.7]); `nonpersistentCount_of_interpolant` derives it, through Lemma 4.2
  (`exists_interpolant`), from `InterpolantCount`, the statement of Lemmas 4.3 and 4.7 for the
  interpolant, proved as `lemma43` (`AffineCombinerLemma43.lean`).
* `card_excSet_le_nAff` (`thm:mca-affine`): under `InterpolantCount` over the algebraic closure,
  at most `nAff q n d A m D B = q² ε_aff` exceptional pairs.
* The escapes `(α, β)` of a fold round (`lem:fold-list`) number at most `nAff + 2 L q`, that is
  the Annex's `ε_aff + 2L/|E|` times `q²` (`card_foldBadR_le_nAff'`, `AffineCombinerLemma43.lean`).
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial

@[expose] public section

variable {F : Type*} [Field F] [Fintype F] {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]

/-- **The exceptional pairs, persistent part proved**: for any packing `b`, `π` into `L`, at most
`jl n B (d + 1) max(q, C(n, 2))` plus the non-persistent exceptional pairs of the packed word. -/
theorem card_excSet_le_persistent_add {L : Type*} [Field L] [Algebra F L] (dom : ι ↪ F)
    (b : ρ → L) (π : L →ₗ[F] (ρ → F))
    (hπ : ∀ c : ρ → F, π (∑ r, algebraMap F L (c r) * b r) = c)
    (f g : ρ → ι → F) {d A B : ℕ} (hgap : Fintype.card ι * (d + 1) < B * B) :
    (excSet dom f g d A).card ≤ nAffPersistent (Fintype.card F) (Fintype.card ι) d B +
      (nonpersSet dom (packW b f) (packW b g) d A B).card := by
  refine (card_le_card (excSet_subset_excSetL dom b π hπ f g d A)).trans
    ((card_excSetL_le dom _ _ d A B).trans ?_)
  exact Nat.add_le_add_right (card_persSet_le dom _ _ hgap) _

/-- **The non-persistent count** ([CWYZ26, Lemmas 4.2, 4.3 and 4.7]) over a field `L` of words:
every pair of words `f g : ι → L` has at most `D² + 4 d² M² D³ (n / (A - B))²` pairs `(α, β)` with
a non-persistent exceptional triple. -/
def NonpersistentCount (L : Type*) [Field L] [Algebra F L] (dom : ι ↪ F) (d A m D B : ℕ) : Prop :=
  ∀ f g : ι → L, ((nonpersSet dom f g d A B).card : ℚ) ≤ nAffRest (Fintype.card ι) d A m D B

/-- **The excluded and non-persistent counts** ([CWYZ26, Lemmas 4.3 and 4.7]) over a field `L` of
words: for every pair of words `f g : ι → L` and every nonzero `Q ∈ L[X, Y, Z]` with
`deg_{Y,Z} Q ≤ D` and `deg_Z Q ≤ M` that vanishes along every exceptional triple
(`Q(X, α + β X, P(X)) = 0`), at most `D² + 4 d² M² D³ (n / (A - B))²` pairs `(α, β)` have a
non-persistent exceptional triple. Lemma 4.2 (`exists_interpolant`) supplies `Q`, so this implies
`NonpersistentCount` (`nonpersistentCount_of_interpolant`). -/
def InterpolantCount (L : Type*) [Field L] [Algebra F L] (dom : ι ↪ F) (d A m D B : ℕ) : Prop :=
  ∀ (f g : ι → L) (Q : MvPolynomial (Fin 3) L), Q ≠ 0 →
    (∀ s ∈ Q.support, s 1 + s 2 ≤ D ∧ s 2 ≤ bigM d A m D) →
    (∀ α β P, IsExcTriple dom f g d A α β P → MvPolynomial.aeval ![X, linL α β, P] Q = 0) →
    ((nonpersSet dom f g d A B).card : ℚ) ≤ nAffRest (Fintype.card ι) d A m D B

omit [DecidableEq ι] in
/-- Lemma 4.2 reduces the non-persistent count to `InterpolantCount`. -/
theorem nonpersistentCount_of_interpolant {L : Type*} [Field L] [Algebra F L] (dom : ι ↪ F)
    {d A m D B : ℕ} (hadm : Admissible (Fintype.card ι) d A m D B)
    (hQ : InterpolantCount L dom d A m D B) : NonpersistentCount L dom d A m D B := by
  intro f g
  obtain ⟨Q, hQ0, hsupp, hvan⟩ := exists_interpolant dom f g hadm.2.2.1 hadm.2.2.2.2.1
  refine hQ f g Q hQ0 (fun s hs ↦ ⟨(hsupp s hs).1, (hsupp s hs).2.1⟩) fun α β P hP ↦ ?_
  exact hvan (linL α β) P (natDegree_linL_le α β) hP.1 _ hP.2.1 fun x hx ↦
    (mem_agreeL dom f g P α β x).mp hx

/-- **Affine MCA, counting form** (Annex B, `thm:mca-affine`; [CWYZ26, Thm. 4.10 and the proof of
Thm. 5.2]): at admissible `(m, D, B)`, and given Lemmas 4.3 and 4.7 (`InterpolantCount`) over the
algebraic closure of `F`, every pair of interleaved words has at most `nAff q n d A m D B` exceptional
pairs. -/
theorem card_excSet_le_nAff (dom : ι ↪ F) {d A m D B : ℕ}
    (hadm : Admissible (Fintype.card ι) d A m D B)
    (hN : InterpolantCount (AlgebraicClosure F) dom d A m D B) (f g : ρ → ι → F) :
    ((excSet dom f g d A).card : ℚ) ≤ nAff (Fintype.card F) (Fintype.card ι) d A m D B := by
  obtain ⟨b, π, hπ⟩ := exists_packing (F := F) (ρ := ρ)
  have hN := nonpersistentCount_of_interpolant dom hadm hN
  have h := card_excSet_le_persistent_add dom b π hπ f g (d := d) (A := A) hadm.2.2.2.2.2.2.2
  unfold nAff
  calc ((excSet dom f g d A).card : ℚ)
      ≤ (nAffPersistent (Fintype.card F) (Fintype.card ι) d B : ℚ) +
          ((nonpersSet dom (packW b f) (packW b g) d A B).card : ℚ) := by exact_mod_cast h
    _ ≤ _ := by gcongr; exact hN _ _

end
end LeanVM.Protocol.Whir.AffineCombiner

end

-- LeanVM/Protocol/ToArkLib/Whir/AffineCombinerReduction.lean
section

/-!
# The non-persistent count from a factorization

[CWYZ26], proof of Lemma 4.7, with Lemma 4.3 as its input. A
`ExcludedFactorization Q p D M` records what the paper's Lemma 4.3 and (4.6) extract from the
interpolant `Q ∈ L[X, Y, Z]`, `L` of characteristic `p`:

* a polynomial `C(X, Y)` (`cpoly`, the product of the factors without `Z`) and Frobenius-reduced
  factors `R_i` with exponents `e_i = p^κ_i` and `(Y, Z)`-degrees `h_i ≥ 1` (`R_i` is the
  paper's `R_i`, with `Q_i(X^e, Y^e, Z) = R_i^e`);
* `deg_Y C + Σ h_i ≤ D` and `e_i ≤ M` ((4.6));
* every root `P` of `Q(X, α + β X, Z)` has `C(X, α + β X) = 0` or is a root `P(X^e_i)` of some
  `R_i(X, α' + β' X, Z)`, `α'^e_i = α`, `β'^e_i = β` ((4.7));
* at most `deg_Y C` pairs of `F²` have `C(X, α + β X) = 0`, and for each `i` at most
  `h_i (h_i - 1)` pairs have a root `P(X^e_i)` of `R_i` along the line at which `∂_Z R_i` also
  vanishes (the two halves of `|E| ≤ D²`, Lemma 4.3).

`card_nonpersSet_le_of_factorization`: such a factorization of an interpolant that vanishes on
every exceptional triple bounds the non-persistent pairs by `D² + 4 d² M² D³ (n / (A - B))²`:
each such pair lies on `C`, in an excluded set, or in `factorPairs` of some `R_i`
(`card_factorPairs_le`, Claims 4.8 and 4.9), and
`deg_Y C + Σ h_i (h_i - 1) ≤ D²`, `Σ e_i² h_i³ ≤ M² D³`.

`interpolantCount_of_factorization`: if every interpolant admits such a factorization (Lemma 4.3),
`InterpolantCount` holds.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial

@[expose] public section

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

open Classical in
/-- **A factorization of the interpolant with bounded excluded pairs** ([CWYZ26, Lemma 4.3 and
(4.6), (4.7)]), over a field `L` of characteristic `p`, with the challenges in `F`. -/
structure ExcludedFactorization (Q : MvPolynomial (Fin 3) L) (p D M : ℕ) where
  /-- The number of factors with positive `Z`-degree. -/
  r : ℕ
  /-- The Frobenius-reduced factors. -/
  R : Fin r → MvPolynomial (Fin 3) L
  /-- Their Frobenius exponents `e_i = p^κ_i`. -/
  κ : Fin r → ℕ
  /-- Their `(Y, Z)`-degrees. -/
  h : Fin r → ℕ
  /-- The factor without `Z`, in `X` and `Y`. -/
  cpoly : MvPolynomial (Fin 2) L
  /-- Its `Y`-degree bound. -/
  cY : ℕ
  deg_R : ∀ i, ∀ m ∈ (R i).support, m 1 + m 2 ≤ h i
  one_le_h : ∀ i, 1 ≤ h i
  e_le : ∀ i, p ^ κ i ≤ M
  deg_sum : cY + ∑ i, h i ≤ D
  cover : ∀ (α β : L) (P : L[X]), MvPolynomial.aeval ![X, C α + C β * X, P] Q = 0 →
    MvPolynomial.aeval ![X, C α + C β * X] cpoly = 0 ∨
      ∃ i, ∃ α' β' : L, α' ^ p ^ κ i = α ∧ β' ^ p ^ κ i = β ∧
        MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ κ i)] (R i) = 0
  card_line : (univ.filter fun ab : F × F ↦ MvPolynomial.aeval
    ![X, C (algebraMap F L ab.1) + C (algebraMap F L ab.2) * X] cpoly = 0).card ≤ cY
  card_excluded : ∀ i, (univ.filter fun ab : F × F ↦ ∃ (P : L[X]) (α' β' : L),
    α' ^ p ^ κ i = algebraMap F L ab.1 ∧ β' ^ p ^ κ i = algebraMap F L ab.2 ∧
    MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ κ i)] (R i) = 0 ∧
    MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ κ i)]
      (MvPolynomial.pderiv 2 (R i)) = 0).card ≤ h i * (h i - 1)

theorem sum_cube_le_cube_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    ∑ i ∈ s, a i ^ 3 ≤ (∑ i ∈ s, a i) ^ 3 := by
  calc ∑ i ∈ s, a i ^ 3 ≤ ∑ i ∈ s, a i * (∑ j ∈ s, a j) ^ 2 := by
        refine sum_le_sum fun i hi ↦ ?_
        rw [pow_succ']
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (single_le_sum (fun _ _ ↦ Nat.zero_le _)
          hi) 2)
    _ = (∑ i ∈ s, a i) ^ 3 := by rw [← sum_mul]; ring

theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (a : ι → ℕ) :
    ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  calc ∑ i ∈ s, a i ^ 2 ≤ ∑ i ∈ s, a i * (∑ j ∈ s, a j) := by
        refine sum_le_sum fun i hi ↦ ?_
        rw [sq]
        exact Nat.mul_le_mul_left _ (single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
    _ = (∑ i ∈ s, a i) ^ 2 := by rw [← sum_mul]; ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 4.7 from Lemma 4.3**: an interpolant vanishing on every exceptional triple, with an
excluded factorization, leaves at most `D² + 4 d² M² D³ (n / (A - B))²` non-persistent pairs. -/
theorem card_nonpersSet_le_of_factorization {p : ℕ} [Fact p.Prime] [CharP L p] (dom : ι ↪ F)
    (f g : ι → L) {d A m D B : ℕ} (hd : 1 ≤ d) (hdB : d + 1 < B) (hBA : B < A)
    (hAn : A ≤ Fintype.card ι) (Q : MvPolynomial (Fin 3) L)
    (hvan : ∀ α β P, IsExcTriple dom f g d A α β P →
      MvPolynomial.aeval ![X, linL α β, P] Q = 0)
    (fac : ExcludedFactorization (F := F) Q p D (bigM d A m D)) :
    ((nonpersSet dom f g d A B).card : ℚ) ≤ nAffRest (Fintype.card ι) d A m D B := by
  classical
  set n := Fintype.card ι
  set M := bigM d A m D
  set Cs := univ.filter fun ab : F × F ↦ MvPolynomial.aeval
    ![X, C (algebraMap F L ab.1) + C (algebraMap F L ab.2) * X] fac.cpoly = 0
  set Es : Fin fac.r → Finset (F × F) := fun i ↦ univ.filter fun ab : F × F ↦
    ∃ (P : L[X]) (α' β' : L), α' ^ p ^ fac.κ i = algebraMap F L ab.1 ∧
      β' ^ p ^ fac.κ i = algebraMap F L ab.2 ∧
      MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ fac.κ i)] (fac.R i) = 0 ∧
      MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ fac.κ i)]
        (MvPolynomial.pderiv 2 (fac.R i)) = 0
  set Fs : Fin fac.r → Finset (F × F) := fun i ↦
    factorPairs dom f g (fac.R i) (p ^ fac.κ i) d A B
  have hsub : nonpersSet dom f g d A B ⊆
      Cs ∪ (univ.biUnion Es ∪ univ.biUnion Fs) := by
    intro ab hab
    obtain ⟨P, hexc, hnp⟩ := (mem_filter.mp hab).2
    have hQ := hvan ab.1 ab.2 P hexc
    rcases fac.cover _ _ P (by simpa [linL] using hQ) with hC | ⟨i, α', β', hα, hβ, hR⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hC⟩)
    · refine mem_union_right _ ?_
      by_cases hZ : MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ fac.κ i)]
          (MvPolynomial.pderiv 2 (fac.R i)) = 0
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i, mem_univ _,
          mem_filter.mpr ⟨mem_univ _, P, α', β', hα, hβ, hR, hZ⟩⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _,
          mem_filter.mpr ⟨mem_univ _, P, α', β', hexc.1, hexc.2.1, hnp, hα, hβ, hR, hZ⟩⟩)
  -- Each factor's count.
  have hF : ∀ i, ((Fs i).card : ℚ) ≤
      4 * d ^ 2 * (p ^ fac.κ i : ℕ) ^ 2 * fac.h i ^ 3 * ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 := by
    intro i
    have := card_factorPairs_le dom f g (fac.R i) (p ^ fac.κ i) d (fac.h i) (κ := fac.κ i) rfl
      (fac.deg_R i) hd (fac.one_le_h i) hdB hBA hAn
    refine this.trans (le_of_eq ?_)
    push_cast
    ring
  -- Totals.
  have hcard : ((nonpersSet dom f g d A B).card : ℚ) ≤
      (fac.cY + ∑ i, fac.h i * (fac.h i - 1) : ℕ) +
        ∑ i, 4 * d ^ 2 * (p ^ fac.κ i : ℕ) ^ 2 * fac.h i ^ 3 *
          ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 := by
    have h1 := card_le_card hsub
    have h2 := card_union_le Cs (univ.biUnion Es ∪ univ.biUnion Fs)
    have h3 := card_union_le (univ.biUnion Es) (univ.biUnion Fs)
    have h4 : (univ.biUnion Es).card ≤ ∑ i, fac.h i * (fac.h i - 1) :=
      card_biUnion_le.trans (sum_le_sum fun i _ ↦ fac.card_excluded i)
    have h5 : ((univ.biUnion Fs).card : ℚ) ≤ ∑ i, ((Fs i).card : ℚ) := by
      exact_mod_cast card_biUnion_le
    have h6 : ((nonpersSet dom f g d A B).card : ℚ) ≤
        (Cs.card + (univ.biUnion Es).card : ℕ) + ((univ.biUnion Fs).card : ℚ) := by
      exact_mod_cast (h1.trans (h2.trans (by omega)))
    have h7 : (Cs.card + (univ.biUnion Es).card : ℕ) ≤ fac.cY + ∑ i, fac.h i * (fac.h i - 1) :=
      add_le_add fac.card_line h4
    calc _ ≤ _ := h6
      _ ≤ _ := add_le_add (by exact_mod_cast h7) (h5.trans (sum_le_sum fun i _ ↦ hF i))
  refine hcard.trans ?_
  unfold nAffRest
  -- `deg_Y C + Σ h_i (h_i - 1) ≤ D²`.
  have hE : (fac.cY + ∑ i, fac.h i * (fac.h i - 1) : ℕ) ≤ D ^ 2 := by
    have hsq := sum_sq_le_sq_sum univ fac.h
    have hle : ∑ i, fac.h i * (fac.h i - 1) ≤ ∑ i, fac.h i ^ 2 :=
      sum_le_sum fun i _ ↦ by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hcY : fac.cY ≤ fac.cY ^ 2 := by rw [sq]; exact Nat.le_mul_self _
    calc fac.cY + ∑ i, fac.h i * (fac.h i - 1) ≤ fac.cY ^ 2 + (∑ i, fac.h i) ^ 2 :=
          add_le_add hcY (hle.trans hsq)
      _ ≤ (fac.cY + ∑ i, fac.h i) ^ 2 := by rw [add_sq]; omega
      _ ≤ D ^ 2 := Nat.pow_le_pow_left fac.deg_sum 2
  -- `Σ e_i² h_i³ ≤ M² D³`.
  have hN : (∑ i, (p ^ fac.κ i : ℕ) ^ 2 * fac.h i ^ 3 : ℕ) ≤ M ^ 2 * D ^ 3 := by
    calc ∑ i, (p ^ fac.κ i) ^ 2 * fac.h i ^ 3 ≤ ∑ i, M ^ 2 * fac.h i ^ 3 :=
          sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (fac.e_le i) 2)
      _ = M ^ 2 * ∑ i, fac.h i ^ 3 := by rw [mul_sum]
      _ ≤ M ^ 2 * (∑ i, fac.h i) ^ 3 := Nat.mul_le_mul_left _ (sum_cube_le_cube_sum _ _)
      _ ≤ M ^ 2 * D ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (le_trans (Nat.le_add_left _ _) fac.deg_sum) 3)
  have hEq : (((fac.cY + ∑ i, fac.h i * (fac.h i - 1) : ℕ)) : ℚ) ≤ (D : ℚ) ^ 2 := by
    exact_mod_cast hE
  have hNq : ((∑ i, (p ^ fac.κ i : ℕ) ^ 2 * fac.h i ^ 3 : ℕ) : ℚ) ≤
      (M : ℚ) ^ 2 * (D : ℚ) ^ 3 := by exact_mod_cast hN
  have hv : (0 : ℚ) ≤ ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 := by positivity
  have hsumq : ∑ i, 4 * (d : ℚ) ^ 2 * ((p ^ fac.κ i : ℕ) : ℚ) ^ 2 * (fac.h i : ℚ) ^ 3 *
      ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 = 4 * (d : ℚ) ^ 2 *
        ((∑ i, (p ^ fac.κ i : ℕ) ^ 2 * fac.h i ^ 3 : ℕ) : ℚ) * ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 := by
    push_cast
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsumq]
  have : 4 * (d : ℚ) ^ 2 * ((∑ i, (p ^ fac.κ i : ℕ) ^ 2 * fac.h i ^ 3 : ℕ) : ℚ) *
      ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 ≤
      4 * (d : ℚ) ^ 2 * ((M : ℚ) ^ 2 * (D : ℚ) ^ 3) * ((n : ℚ) / ((A - B : ℕ) : ℚ)) ^ 2 := by
    gcongr
  linarith

/-- **The non-persistent count from Lemma 4.3**: if every nonzero interpolant over `L` (degree
bounds `deg_{Y,Z} ≤ D`, `deg_Z ≤ M`) has an excluded factorization, then `InterpolantCount`
holds at admissible parameters. -/
theorem interpolantCount_of_factorization {p : ℕ} [Fact p.Prime] [CharP L p] (dom : ι ↪ F)
    {d A m D B : ℕ} (hadm : Admissible (Fintype.card ι) d A m D B)
    (hfac : ∀ Q : MvPolynomial (Fin 3) L, Q ≠ 0 →
      (∀ s ∈ Q.support, s 1 + s 2 ≤ D ∧ s 2 ≤ bigM d A m D) →
      Nonempty (ExcludedFactorization (F := F) Q p D (bigM d A m D))) :
    InterpolantCount L dom d A m D B := by
  intro f g Q hQ hsupp hvan
  obtain ⟨fac⟩ := hfac Q hQ hsupp
  obtain ⟨hd, hAn, -, -, -, hdB, hBA, -⟩ := hadm
  exact card_nonpersSet_le_of_factorization dom f g hd hdB hBA hAn Q hvan fac

/-- **Lemma 4.3 for the interpolants over the algebraic closure** ([CWYZ26, Lemma 4.3] with (4.6)
and (4.7)): every nonzero `Q ∈ F̄[X, Y, Z]` with `deg_{Y,Z} Q ≤ D` and `deg_Z Q ≤ M` has an
excluded factorization. The affine MCA count below takes it as a hypothesis, which `lemma43`
(`AffineCombinerLemma43.lean`) discharges. -/
def Lemma43 (F : Type*) [Field F] [Fintype F] (p D M : ℕ) : Prop :=
  ∀ Q : MvPolynomial (Fin 3) (AlgebraicClosure F), Q ≠ 0 →
    (∀ s ∈ Q.support, s 1 + s 2 ≤ D ∧ s 2 ≤ M) →
    Nonempty (ExcludedFactorization (F := F) Q p D M)

/-- **Affine MCA, counting form, from Lemma 4.3** (Annex B, `thm:mca-affine`): at admissible
`(m, D, B)`, every pair of interleaved words has at most `nAff q n d A m D B = q² ε_aff`
exceptional pairs. -/
theorem card_excSet_le_nAff_of_lemma43 {p : ℕ} [Fact p.Prime] [CharP F p] {ρ : Type*}
    [Fintype ρ] (dom : ι ↪ F) {d A m D B : ℕ} (hadm : Admissible (Fintype.card ι) d A m D B)
    (h43 : Lemma43 F p D (bigM d A m D)) (f g : ρ → ι → F) :
    ((excSet dom f g d A).card : ℚ) ≤ nAff (Fintype.card F) (Fintype.card ι) d A m D B := by
  have : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  exact card_excSet_le_nAff dom hadm (interpolantCount_of_factorization dom hadm h43) f g

end

end LeanVM.Protocol.Whir.AffineCombiner

end

-- LeanVM/Protocol/ToArkLib/Whir/AffineCombinerLemma43.lean
section

/-!
# Lemma 4.3

`lemma43`: for a finite field `F` of characteristic `p`, every nonzero `Q ∈ F̄[X, Y, Z]` with
`deg_{Y,Z} Q ≤ D` and `deg_Z Q ≤ M` has an `ExcludedFactorization`. Factor `Q` into irreducibles;
the factors without `Z` multiply to `C`, and each factor with `Z` is replaced by its Frobenius
reduction (`exists_reducedFactor`). The `(Y, Z)`-degrees add up to at most `yzDeg Q ≤ D`
(`yzDeg_prod`, `yzDeg_le_of_dvd`), the Frobenius exponents are at most `deg_Z Q ≤ M`, `C` vanishes
on at most `deg_Y C` lines, and each reduced factor has at most `h (h - 1)` excluded lines
(`card_excludedLines_le`).

`card_excSet_le_nAff'` and `card_foldBadR_le_nAff'`: the affine MCA count and the fold round's
relativised escape count (`card_foldBadR_le`), with no hypothesis beyond admissibility.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

open Finset Polynomial

@[expose] public section

section L43

open Classical in
/-- The lines on which a nonzero `c(X, Y) ∈ L[X][Y]` vanishes: at most `deg_Y c`. -/
theorem card_lines_le {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
    {c : L[X][X]} (hc : c ≠ 0) :
    (univ.filter fun ab : F × F ↦
      c.eval (C (algebraMap F L ab.1) + C (algebraMap F L ab.2) * X) = 0).card ≤ c.natDegree := by
  classical
  let line : F × F → L[X] := fun ab ↦ C (algebraMap F L ab.1) + C (algebraMap F L ab.2) * X
  calc _ ≤ c.roots.toFinset.card := by
        refine card_le_card_of_injOn line (fun ab hab ↦ ?_) fun ab _ ab' _ heq ↦ ?_
        · rw [mem_coe, Multiset.mem_toFinset, mem_roots hc]
          exact (mem_filter.mp hab).2
        · have c0 := congrArg (·.coeff 0) heq
          have c1 := congrArg (·.coeff 1) heq
          simp only [line, coeff_add, coeff_C_mul, coeff_X_zero, coeff_X_one, mul_zero, add_zero,
            mul_one, coeff_C, one_ne_zero, ↓reduceIte, zero_add] at c0 c1
          exact Prod.ext ((algebraMap F L).injective c0) ((algebraMap F L).injective c1)
    _ ≤ c.roots.card := Multiset.toFinset_card_le _
    _ ≤ c.natDegree := card_roots' c

variable {F : Type*} [Field F] [Fintype F] {p : ℕ} [hp : Fact p.Prime] [CharP F p]

/-- **[CWYZ26, Lemma 4.3]** over the algebraic closure of a finite field. -/
theorem lemma43 (D M : ℕ) : Lemma43 F p D M := by
  classical
  intro Q hQ hsupp
  set L := AlgebraicClosure F
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  -- Factors.
  set nf := UniqueFactorizationMonoid.factors Q
  set s := nf.toFinset
  have hirr : ∀ q ∈ s, Irreducible q := fun q hq ↦
    UniqueFactorizationMonoid.irreducible_of_factor q (Multiset.mem_toFinset.mp hq)
  have hne : ∀ q ∈ s, q ≠ 0 := fun q hq ↦ (hirr q hq).ne_zero
  have hassoc := UniqueFactorizationMonoid.factors_prod hQ
  have hsdvd : ∏ q ∈ s, q ∣ Q := by
    have h1 : ∏ q ∈ s, q ∣ nf.prod := by
      rw [prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.map_id']
      exact Multiset.prod_dvd_prod_of_le (Multiset.dedup_le nf)
    exact h1.trans hassoc.dvd
  set sZ := s.filter fun q ↦ MvPolynomial.degreeOf 2 q = 0
  set sP := s.filter fun q ↦ ¬ MvPolynomial.degreeOf 2 q = 0
  have hred : ∀ q ∈ sP, ∃ (R : MvPolynomial (Fin 3) L) (κ : ℕ), Irreducible R ∧
      MvPolynomial.pderiv 2 R ≠ 0 ∧ 1 ≤ yzDeg R ∧ yzDeg R ≤ yzDeg q ∧
      p ^ κ ≤ MvPolynomial.degreeOf 2 q ∧
      ∀ (α β : L) (P : L[X]), MvPolynomial.aeval ![X, C α + C β * X, P] q = 0 →
        ∀ α' β' : L, α' ^ p ^ κ = α → β' ^ p ^ κ = β →
          MvPolynomial.aeval ![X, C α' + C β' * X, P.comp (X ^ p ^ κ)] R = 0 := by
    intro q hq
    obtain ⟨hqs, hq0⟩ := mem_filter.mp hq
    exact exists_reducedFactor q (hirr q hqs) (Nat.pos_of_ne_zero hq0)
  choose! Rf κf hRirr hRd hR1 hRle hκ hcov using hred
  set r := sP.card
  set eq := sP.equivFin
  -- The `Z`-free part.
  set Cf := ∏ q ∈ sZ, q
  have hCf0 : Cf ≠ 0 := prod_ne_zero_iff.mpr fun q hq ↦ hne q (mem_filter.mp hq).1
  have hCfZ : MvPolynomial.degreeOf 2 Cf = 0 := by
    refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_prod_le 2 _ _).trans ?_)
    exact (sum_eq_zero fun q hq ↦ (mem_filter.mp hq).2).le
  set c0 := (trivEquiv L Cf).coeff 0
  have hCt : trivEquiv L Cf = C c0 := by
    refine eq_C_of_natDegree_eq_zero (natDegree_eq_zero_iff_degree_le_zero.mpr ?_)
    refine degree_le_of_natDegree_le (natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_)
    ext j k
    have h := coeff_trivEquiv Cf (tri k j i)
    simp only [tri_zero, tri_one, tri_two] at h
    rw [h]
    simp only [coeff_zero]
    by_contra hc
    have := MvPolynomial.monomial_le_degreeOf 2 (MvPolynomial.mem_support_iff.mpr hc)
    simp only [tri_two] at this
    have : 0 < i := hi
    omega
  have hc0 : c0 ≠ 0 := fun h ↦ hCf0 ((trivEquiv L).injective (by rw [hCt, h, C_0, map_zero]))
  have hCeval (y z : L[X]) : MvPolynomial.aeval ![X, y, z] Cf = c0.eval y := by
    rw [← trivEval_trivEquiv, hCt, trivEval_X_eq]; simp
  set cpoly : MvPolynomial (Fin 2) L :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0] Cf
  have hcpoly (y : L[X]) : MvPolynomial.aeval ![X, y] cpoly = c0.eval y := by
    have : MvPolynomial.aeval ![X, y] cpoly = MvPolynomial.aeval ![X, y, 0] Cf := by
      have hf : (fun i ↦ MvPolynomial.aeval ![X, y]
          (![MvPolynomial.X 0, MvPolynomial.X 1, 0] i : MvPolynomial (Fin 2) L)) = ![X, y, 0] := by
        funext i; fin_cases i <;> simp
      rw [show cpoly = MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0] Cf from rfl,
        ← AlgHom.comp_apply, MvPolynomial.comp_aeval, hf]
    rw [this, hCeval]
  have hcY : c0.natDegree ≤ yzDeg Cf := by
    have := add_natDegree_coeff_le Cf 0 (by rw [hCt, coeff_C_zero]; exact hc0)
    simpa [c0] using this
  -- Degree bookkeeping.
  have hQD : yzDeg Q ≤ D := yzDeg_le_iff.mpr fun m hm ↦ (hsupp m hm).1
  have hQM : MvPolynomial.degreeOf 2 Q ≤ M := by
    rw [MvPolynomial.degreeOf_le_iff]; exact fun m hm ↦ (hsupp m hm).2
  have hdegZ : ∀ q ∈ s, MvPolynomial.degreeOf 2 q ≤ MvPolynomial.degreeOf 2 Q := by
    intro q hq
    obtain ⟨c, hc⟩ := (dvd_prod_of_mem (fun q ↦ q) hq).trans hsdvd
    have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; exact hQ hc
    rw [hc, MvPolynomial.degreeOf_mul_eq (hne q hq) hc0]
    omega
  have hsum : yzDeg Cf + ∑ q ∈ sP, yzDeg q ≤ D := by
    rw [yzDeg_prod _ _ fun q hq ↦ hne q (mem_filter.mp hq).1, sum_filter_add_sum_filter_not,
      ← yzDeg_prod _ _ hne]
    exact (yzDeg_le_of_dvd hsdvd hQ).trans hQD
  refine ⟨{
    r := r
    R := fun i ↦ Rf (eq.symm i)
    κ := fun i ↦ κf (eq.symm i)
    h := fun i ↦ yzDeg (Rf (eq.symm i))
    cpoly := cpoly
    cY := c0.natDegree
    deg_R := fun i m hm ↦ le_yzDeg hm
    one_le_h := fun i ↦ hR1 _ (eq.symm i).2
    e_le := fun i ↦ ((hκ _ (eq.symm i).2).trans (hdegZ _ (mem_filter.mp (eq.symm i).2).1)).trans
      hQM
    deg_sum := ?_
    cover := ?_
    card_line := ?_
    card_excluded := fun i ↦ card_excludedLines_le _ (hRirr _ (eq.symm i).2)
      (hRd _ (eq.symm i).2) _ }⟩
  · calc c0.natDegree + ∑ i, yzDeg (Rf (eq.symm i))
        ≤ yzDeg Cf + ∑ q ∈ sP, yzDeg q := by
          refine add_le_add hcY ?_
          rw [Equiv.sum_comp eq.symm (fun x ↦ yzDeg (Rf x)), ← sum_coe_sort sP]
          exact sum_le_sum fun x _ ↦ hRle _ x.2
      _ ≤ D := hsum
  · intro α β P hQP
    -- Some factor vanishes along the line.
    obtain ⟨u, hu⟩ := hassoc
    have hprod : MvPolynomial.aeval ![X, C α + C β * X, P] nf.prod = 0 := by
      have := congrArg (MvPolynomial.aeval ![X, C α + C β * X, P]) hu
      rw [map_mul, hQP] at this
      exact (mul_eq_zero.mp this).resolve_right (u.isUnit.map _).ne_zero
    rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
    obtain ⟨q, hqnf, hq0⟩ := hprod
    have hqs : q ∈ s := Multiset.mem_toFinset.mpr hqnf
    by_cases hZq : MvPolynomial.degreeOf 2 q = 0
    · left
      rw [hcpoly, ← hCeval _ P, map_prod]
      exact prod_eq_zero (mem_filter.mpr ⟨hqs, hZq⟩) hq0
    · right
      have hqP : q ∈ sP := mem_filter.mpr ⟨hqs, hZq⟩
      refine ⟨eq ⟨q, hqP⟩, (iterateFrobeniusEquiv L p (κf q)).symm α,
        (iterateFrobeniusEquiv L p (κf q)).symm β, ?_, ?_, ?_⟩
      · simp only [Equiv.symm_apply_apply]
        exact (iterateFrobeniusEquiv L p (κf q)).apply_symm_apply α
      · simp only [Equiv.symm_apply_apply]
        exact (iterateFrobeniusEquiv L p (κf q)).apply_symm_apply β
      · simp only [Equiv.symm_apply_apply]
        exact hcov q hqP α β P hq0 _ _ ((iterateFrobeniusEquiv L p (κf q)).apply_symm_apply α)
          ((iterateFrobeniusEquiv L p (κf q)).apply_symm_apply β)
  · simp only [hcpoly]
    exact card_lines_le hc0

end L43

section Final

variable {F : Type*} [Field F] [Fintype F] {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]

/-- **Affine MCA, counting form, unconditional** (Annex B, `thm:mca-affine`). -/
theorem card_excSet_le_nAff' (p : ℕ) [Fact p.Prime] [CharP F p] (dom : ι ↪ F) {d A m D B : ℕ}
    (hadm : Admissible (Fintype.card ι) d A m D B) (f g : ρ → ι → F) :
    ((excSet dom f g d A).card : ℚ) ≤ nAff (Fintype.card F) (Fintype.card ι) d A m D B :=
  card_excSet_le_nAff_of_lemma43 dom hadm (lemma43 (p := p) D _) f g

/-- **One affine fold round, relativised and unconditional**: at most
`nAff + 2 jl n (A - 1) d |F|` escapes. -/
theorem card_foldBadR_le_nAff' [DecidableEq F] (dom : ι ↪ F) (f g : ρ → ι → F) {A d : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP F p] {m D B : ℕ}
    (hgap : Fintype.card ι * d < (A - 1) * (A - 1))
    (hadm : Admissible (Fintype.card ι) d A m D B)
    (Λ₀ Λ₁ : (ρ → F[X]) →ₗ[F] F) (c : F) (Bp : (ρ → F[X]) × (ρ → F[X]) → Prop)
    (hviol : ∀ q ∈ pairList dom f g (A - 1) d, Bp q → Λ₀ q.1 + Λ₁ q.2 ≠ c) (u₀ v c₀ c₁ : F) :
    ((foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp).card : ℚ) ≤
      nAff (Fintype.card F) (Fintype.card ι) d A m D B +
        2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F : ℚ) := by
  have h := card_foldBadR_le dom f g hgap Λ₀ Λ₁ c Bp hviol u₀ v c₀ c₁
  have hmca := card_excSet_le_nAff' p dom hadm g f
  calc ((foldBadR dom f g A d Λ₀ Λ₁ c u₀ v c₀ c₁ Bp).card : ℚ)
      ≤ ((excSet dom g f d A).card : ℚ) +
          2 * jl (Fintype.card ι) (A - 1) d * (Fintype.card F : ℚ) := by exact_mod_cast h
    _ ≤ _ := by gcongr

end Final

end

end LeanVM.Protocol.Whir.AffineCombiner

end

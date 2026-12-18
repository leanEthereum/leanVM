module

public import LeanVM.Parameters.Field
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Free
public import Spec.Schemes.LeanPcsVerifier
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# The Frobenius of `E` over `K`, the trace, and what words of `K` reach in `E`

`E` is a cubic extension of `K` (`finrank_K_E`). Its Frobenius `frob x = x ^ 2^64` is a
`K`-algebra map of order three (`frob_iter_three`) whose fixed points are exactly `K`
(`frob_eq_self_iff`). `inK` decides membership in `K` (`inK_iff`).

* **The trace** `trK : E →ₗ[K] K`, `ofK (trK x) = x + φ x + φ² x` (`algebraMap_trK`), is not zero
  (`exists_trK_ne_zero`), so every `K`-linear form on `E` is `x ↦ trK (θ x)` for one `θ`
  (`exists_unique_trK_repr`), and every `x` is recovered from its traces against a dual basis
  (`exists_trace_dual_basis`).
* **Words of `K` reach `E^κ`** (`combo_surjective`): for vectors `e_k` over `E`, the `K`-linear map
  `x ↦ (Σ_n x_n e_k(n))_k` is onto as soon as the vectors `φ^t ∘ e_k`, `t < 3`, are linearly
  independent over `E`.
* **The relations over `K` span the orthogonal of the conjugates** (`span_rel_eq_annih`): for
  weights `w` over `E`, the `E`-span of `{ν over K : Σ_u ν_u w_u = 0}` is
  `{ℓ over E : Σ_u ℓ_u φ^t(w_u) = 0, t < 3}`.
-/

@[expose] public section

namespace LeanPcs.ZkAlg

open Polynomial LeanVM.Parameters

/-! ## The degree, and membership in `K` -/

/-- **`E` has dimension three over `K`.** -/
theorem finrank_K_E : Module.finrank K E = 3 := by
  have : Module.Finite K E := Module.Finite.of_finite
  have h := Module.card_eq_pow_finrank (K := K) (V := E)
  rw [E.card, K.card, ← pow_mul] at h
  have := Nat.pow_right_injective (le_refl 2) h
  omega

/-- **`inK` decides membership in `K`.** -/
theorem inK_iff (x : E) : inK x = true ↔ x ∈ Set.range (algebraMap K E) := by
  rw [inK, decide_eq_true_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨x.c0, ?_⟩
    rw [algebraMap_apply_eq_ofK, ofK_def]
    cases x
    simp_all
  · rintro ⟨a, rfl⟩
    rw [algebraMap_apply_eq_ofK, ofK_def]
    exact ⟨rfl, rfl⟩

/-- A coordinate that `inK` refuses is outside `K`. -/
theorem notMem_range_of_inK_eq_false {x : E} (h : inK x = false) :
    x ∉ Set.range (algebraMap K E) := fun hx ↦ by
  rw [(inK_iff x).mpr hx] at h
  exact Bool.noConfusion h

/-! ## The Frobenius -/

/-- **The Frobenius of `E` over `K`**: `x ↦ x ^ |K|`, a `K`-algebra endomorphism of `E`. -/
noncomputable def frob : E →ₐ[K] E := FiniteField.frobeniusAlgHom K E

/-- The Frobenius is the power `|K|`. -/
theorem frob_apply (x : E) : frob x = x ^ Fintype.card K := FiniteField.frobeniusAlgHom_apply K E x

/-- The `t`-th iterate of the Frobenius is the power `|K|^t`. -/
theorem frob_iter_apply (t : ℕ) (x : E) : frob^[t] x = x ^ Fintype.card K ^ t := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, frob_apply, ← pow_mul, pow_succ]

/-- The Frobenius fixes `K`. -/
theorem frob_algebraMap (a : K) : frob (algebraMap K E a) = algebraMap K E a :=
  (frob).commutes a

/-- `φ^t` is a `K`-algebra map too. -/
theorem frob_iter_algebraMap (t : ℕ) (a : K) : frob^[t] (algebraMap K E a) = algebraMap K E a := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, frob_algebraMap]

/-- The iterates of the Frobenius are additive. -/
theorem frob_iter_add (t : ℕ) (x y : E) : frob^[t] (x + y) = frob^[t] x + frob^[t] y := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

/-- The iterates of the Frobenius are multiplicative. -/
theorem frob_iter_mul (t : ℕ) (x y : E) : frob^[t] (x * y) = frob^[t] x * frob^[t] y := by
  simp only [frob_iter_apply, mul_pow]

/-- The iterates of the Frobenius fix `0`. -/
theorem frob_iter_zero (t : ℕ) : frob^[t] (0 : E) = 0 := by
  rw [frob_iter_apply, zero_pow (pow_ne_zero _ Fintype.card_ne_zero)]

/-- The iterates of the Frobenius fix `1`. -/
theorem frob_iter_one (t : ℕ) : frob^[t] (1 : E) = 1 := by
  rw [frob_iter_apply, one_pow]

/-- The iterates of the Frobenius commute with subtraction. -/
theorem frob_iter_sub (t : ℕ) (x y : E) : frob^[t] (x - y) = frob^[t] x - frob^[t] y := by
  have h := frob_iter_add t (x - y) y
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-- The iterates of the Frobenius commute with finite sums. -/
theorem frob_iter_sum {ι : Type*} (s : Finset ι) (t : ℕ) (f : ι → E) :
    frob^[t] (∑ i ∈ s, f i) = ∑ i ∈ s, frob^[t] (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, frob_iter_add, ih]

/-- The iterates of the Frobenius commute with finite products. -/
theorem frob_iter_prod {ι : Type*} (s : Finset ι) (t : ℕ) (f : ι → E) :
    frob^[t] (∏ i ∈ s, f i) = ∏ i ∈ s, frob^[t] (f i) := by
  simp only [frob_iter_apply, Finset.prod_pow]

/-- `φ^t (a • y) = a • φ^t y` for `a ∈ K`. -/
theorem frob_iter_smul (t : ℕ) (a : K) (y : E) : frob^[t] (a • y) = a • frob^[t] y := by
  rw [Algebra.smul_def, frob_iter_mul, frob_iter_algebraMap, ← Algebra.smul_def]

/-- The Frobenius is injective. -/
theorem frob_injective : Function.Injective (frob) := (frob).toRingHom.injective

/-- The iterates of the Frobenius are injective. -/
theorem frob_iter_injective (t : ℕ) : Function.Injective (frob^[t]) :=
  Function.Injective.iterate frob_injective t

/-- `|E| = |K|^3`. -/
theorem card_E_eq : Fintype.card E = Fintype.card K ^ 3 := by
  rw [Module.card_eq_pow_finrank (K := K) (V := E), finrank_K_E]

/-- **`φ³ = id`**: `x ^ (q³) = x ^ |E| = x`. -/
theorem frob_iter_three (x : E) : frob^[3] x = x := by
  rw [frob_iter_apply, ← card_E_eq]; exact FiniteField.pow_card x

/-- Three applications of the Frobenius are the identity. -/
theorem frob_frob_frob (x : E) : frob (frob (frob x)) = x := frob_iter_three x

/-- `φ^(t + 3) = φ^t`. -/
theorem frob_iter_add_three (t : ℕ) (x : E) : frob^[t + 3] x = frob^[t] x := by
  rw [Function.iterate_add_apply, frob_iter_three]

/-- The iterates of the Frobenius depend on `t` modulo three. -/
theorem frob_iter_mod_three (t : ℕ) (x : E) : frob^[t % 3] x = frob^[t] x := by
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < 3
    · rw [Nat.mod_eq_of_lt ht]
    · obtain ⟨s, rfl⟩ : ∃ s, t = s + 3 := ⟨t - 3, by omega⟩
      rw [frob_iter_add_three, Nat.add_mod_right, ih s (by omega)]

/-- `K` has at least two elements. -/
theorem two_le_card_K : 2 ≤ Fintype.card K := Fintype.one_lt_card

/-- **The fixed points of the Frobenius are exactly `K`.** -/
theorem frob_eq_self_iff (x : E) : frob x = x ↔ x ∈ Set.range (algebraMap K E) := by
  classical
  constructor
  · intro hx
    by_contra hxK
    set q := Fintype.card K
    have hq := two_le_card_K
    set P : E[X] := X ^ q - X
    have hdeg : P.natDegree = q := by
      simp only [P]; rw [natDegree_sub_eq_left_of_natDegree_lt] <;> simp; omega
    have hP0 : P ≠ 0 := by
      intro h; rw [h, natDegree_zero] at hdeg; omega
    have hroot : ∀ y : E, y ^ q = y → y ∈ P.roots := fun y hy ↦ by
      rw [mem_roots hP0]; simp [P, hy]
    let S : Finset E := insert x (Finset.univ.image (algebraMap K E))
    have hS : S ⊆ P.roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset]
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact hroot _ (by rwa [frob_apply] at hx)
      · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hy
        exact hroot _ (by rw [← map_pow, FiniteField.pow_card])
    have hcard : S.card = q + 1 := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (algebraMap K E).injective,
        Finset.card_univ]
      intro hmem
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hmem
      exact hxK ⟨a, rfl⟩
    have := (Finset.card_le_card hS).trans ((Multiset.toFinset_card_le _).trans (card_roots' P))
    omega
  · rintro ⟨a, rfl⟩; exact frob_algebraMap a

/-- The Frobenius moves every element outside `K`. -/
theorem frob_ne_self_of_notMem {x : E} (hx : x ∉ Set.range (algebraMap K E)) : frob x ≠ x :=
  fun h ↦ hx ((frob_eq_self_iff x).1 h)

/-- For `x ∉ K`, `φ² x ≠ x` too (else `φ x = φ³ x = x`). -/
theorem frob_frob_ne_self_of_notMem {x : E} (hx : x ∉ Set.range (algebraMap K E)) :
    frob (frob x) ≠ x := by
  intro h
  apply frob_ne_self_of_notMem hx
  have := congrArg (frob) h
  rwa [frob_frob_frob, eq_comm] at this

/-! ## The trace -/

/-- **The trace** `Tr x = x + φ x + φ² x`, as a map `E → E`. -/
noncomputable def tr (x : E) : E := x + frob x + frob (frob x)

/-- The trace as a sum of the three conjugates. -/
theorem tr_def (x : E) : tr x = x + frob x + frob (frob x) := rfl

/-- The Frobenius fixes a trace. -/
theorem frob_tr (x : E) : frob (tr x) = tr x := by
  simp only [tr, map_add, frob_frob_frob]; ring

/-- A trace lies in `K`. -/
theorem tr_mem_range (x : E) : tr x ∈ Set.range (algebraMap K E) :=
  (frob_eq_self_iff _).1 (frob_tr x)

/-- **The trace `E → K`**, `K`-linear. -/
noncomputable def trK : E →ₗ[K] K where
  toFun x := (tr_mem_range x).choose
  map_add' x y := by
    apply (algebraMap K E).injective
    rw [map_add, (tr_mem_range x).choose_spec, (tr_mem_range y).choose_spec,
      (tr_mem_range (x + y)).choose_spec]
    simp only [tr, map_add]; ring
  map_smul' a x := by
    apply (algebraMap K E).injective
    rw [RingHom.id_apply, smul_eq_mul, map_mul, (tr_mem_range x).choose_spec,
      (tr_mem_range (a • x)).choose_spec]
    simp only [tr, Algebra.smul_def, map_mul, frob_algebraMap]; ring

/-- `ofK (trK x) = x + φ x + φ² x`. -/
theorem algebraMap_trK (x : E) : algebraMap K E (trK x) = x + frob x + frob (frob x) :=
  (tr_mem_range x).choose_spec

/-- The trace as a sum over the three iterates. -/
theorem algebraMap_trK_eq_sum (x : E) :
    algebraMap K E (trK x) = ∑ t : Fin 3, frob^[t] x := by
  rw [algebraMap_trK, Fin.sum_univ_three]; rfl

/-- **The trace is not zero.** -/
theorem exists_trK_ne_zero : ∃ x : E, trK x ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  set q := Fintype.card K
  have hq := two_le_card_K
  set P : E[X] := X + X ^ q + X ^ (q ^ 2)
  have hcoeff : P.coeff 1 = 1 := by
    have h1 : q ≠ 1 := by omega
    have h2 : q ^ 2 ≠ 1 := by
      have : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
      omega
    simp [P, coeff_X_pow, Ne.symm h1, Ne.symm h2]
  have hP0 : P ≠ 0 := fun h ↦ by rw [h, coeff_zero] at hcoeff; exact zero_ne_one hcoeff
  have hdeg : P.natDegree ≤ q ^ 2 := by
    have h1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
    have h2 : q ≤ q ^ 2 := Nat.le_self_pow (by norm_num) q
    simp only [P]
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
    · simpa using h1
    · simpa using h2
    · simp
  have hsub : (Finset.univ : Finset E) ⊆ P.roots.toFinset := by
    intro y _
    rw [Multiset.mem_toFinset, mem_roots hP0]
    have hy := algebraMap_trK y
    rw [hall y, map_zero, frob_apply, frob_apply, ← pow_mul, ← sq] at hy
    simp only [P, IsRoot, eval_add, eval_X, eval_pow]
    exact hy.symm
  have h := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ((card_roots'
      P).trans hdeg))
  rw [Finset.card_univ, card_E_eq] at h
  have : q ^ 2 < q ^ 3 := Nat.pow_lt_pow_right (by omega) (by norm_num)
  exact (not_le.2 this) h

/-- For `θ ≠ 0`, `x ↦ trK (θ x)` is not zero. -/
theorem exists_trK_mul_ne_zero {θ : E} (hθ : θ ≠ 0) : ∃ x : E, trK (θ * x) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_trK_ne_zero
  exact ⟨θ⁻¹ * x, by rwa [← mul_assoc, mul_inv_cancel₀ hθ, one_mul]⟩

/-- The trace form: `θ ↦ (x ↦ trK (θ x))`. -/
noncomputable def trForm : E →ₗ[K] Module.Dual K E where
  toFun θ := trK ∘ₗ LinearMap.mulLeft K θ
  map_add' θ θ' := by ext x; simp [add_mul]
  map_smul' a θ := by ext x; simp

/-- The trace form of `θ` at `x` is `trK (θ x)`. -/
theorem trForm_apply (θ x : E) : trForm θ x = trK (θ * x) := rfl

/-- The trace form is injective. -/
theorem trForm_injective : Function.Injective (trForm) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro θ hθ
  by_contra hne
  obtain ⟨x, hx⟩ := exists_trK_mul_ne_zero hne
  exact hx (by rw [← trForm_apply, hθ, LinearMap.zero_apply])

/-- The trace form is a bijection from `E` to its `K`-linear forms. -/
theorem trForm_bijective : Function.Bijective (trForm) := by
  have : FiniteDimensional K E := Module.Finite.of_finite
  refine ⟨trForm_injective, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1
    trForm_injective

/-- **Every `K`-linear form on `E` is `x ↦ trK (θ x)`**, for exactly one `θ`. -/
theorem exists_unique_trK_repr (ℓ : Module.Dual K E) : ∃! θ : E, ∀ x, ℓ x = trK (θ * x) := by
  obtain ⟨θ, hθ⟩ := trForm_bijective.2 ℓ
  refine ⟨θ, fun x ↦ by rw [← hθ, trForm_apply], fun θ' h' ↦ trForm_injective ?_⟩
  rw [hθ]; ext x; rw [trForm_apply, h']

/-- Every `K`-linear form on `E` is `x ↦ trK (θ x)` for some `θ`. -/
theorem exists_trK_repr (ℓ : Module.Dual K E) : ∃ θ : E, ∀ x, ℓ x = trK (θ * x) :=
  (exists_unique_trK_repr ℓ).exists

/-- **A trace-dual basis**: every `x` is `Σ_j ofK (trK (θ_j x)) b_j`. -/
theorem exists_trace_dual_basis :
    ∃ b θ : Fin 3 → E, ∀ x : E, x = ∑ j, algebraMap K E (trK (θ j * x)) * b j := by
  have : FiniteDimensional K E := Module.Finite.of_finite
  let B := Module.finBasisOfFinrankEq K E (finrank_K_E)
  choose θ hθ using fun j ↦ exists_trK_repr (B.coord j)
  refine ⟨B, θ, fun x ↦ ?_⟩
  conv_lhs => rw [← B.sum_repr x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Algebra.smul_def, ← hθ j x, Module.Basis.coord_apply]


/-! ## Words of `K` reach `E^κ` -/

section A

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The `K`-linear map `x ↦ (Σ_n x_n e_k(n))_k`. -/
def combo (e : κ → ι → E) : (ι → K) →ₗ[K] (κ → E) where
  toFun x k := ∑ n, x n • e k n
  map_add' x y := by funext k; simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by funext k; simp [Finset.smul_sum, smul_smul]

omit [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- The map `combo e` in coordinates. -/
theorem combo_apply (e : κ → ι → E) (x : ι → K) (k : κ) :
    combo e x k = ∑ n, algebraMap K E (x n) * e k n := by
  simp [combo, Algebra.smul_def]

/-- A `K`-linear form on `E^κ` is the sum of its restrictions to the coordinates. -/
theorem dual_pi_sum (f : Module.Dual K (κ → E)) (y : κ → E) :
    f y = ∑ k, f (Pi.single k (y k)) := by
  conv_lhs => rw [← Finset.univ_sum_single y]
  rw [map_sum]

/-- **Every `K`-linear form on `E^κ` is `y ↦ Σ_k trK (θ_k y_k)`.** -/
theorem dual_pi_repr (f : Module.Dual K (κ → E)) :
    ∃ θ : κ → E, ∀ y, f y = ∑ k, trK (θ k * y k) := by
  choose θ hθ using fun k ↦ exists_trK_repr (f ∘ₗ LinearMap.single K (fun _ : κ ↦ E) k)
  refine ⟨θ, fun y ↦ ?_⟩
  rw [dual_pi_sum f y]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← hθ k (y k)]; rfl

/-- **Words of `K` reach `E^κ`.** If the vectors `φ^t ∘ e_k` (`k ∈ κ`, `t < 3`) are linearly
independent over `E`, then `x ↦ (Σ_n x_n e_k(n))_k` maps `K^ι` onto `E^κ`. -/
theorem combo_surjective (e : κ → ι → E)
    (h : LinearIndependent E (fun p : κ × Fin 3 ↦ fun n ↦ frob^[p.2] (e p.1 n))) :
    Function.Surjective (combo e) := by
  by_contra hns
  have hlt : LinearMap.range (combo e) < ⊤ :=
    lt_top_iff_ne_top.2 fun htop ↦ hns (LinearMap.range_eq_top.1 htop)
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hlt inferInstance
  obtain ⟨θ, hθ⟩ := dual_pi_repr f
  -- `f` vanishes on the image of every basis vector.
  have hvan : ∀ n, ∑ k, trK (θ k * e k n) = 0 := by
    intro n
    have : f (combo e (Pi.single n 1)) = 0 := by
      have h' : f (combo e (Pi.single n 1)) ∈ Submodule.map f (LinearMap.range (combo e)) :=
        ⟨_, ⟨_, rfl⟩, rfl⟩
      rw [hf] at h'; exact h'
    rw [hθ] at this
    convert this using 2 with k
    congr 1
    rw [combo_apply, Finset.sum_eq_single n (fun b _ hb ↦ by simp [hb]) (by simp)]
    simp
  -- So the conjugates satisfy an `E`-linear relation with coefficients `φ^t (θ_k)`.
  have hrel : ∑ p : κ × Fin 3, frob^[p.2] (θ p.1) • (fun n ↦ frob^[p.2] (e p.1 n)) = 0 := by
    funext n
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [Fintype.sum_prod_type]
    have := congrArg (algebraMap K E) (hvan n)
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [algebraMap_trK_eq_sum]
    exact Finset.sum_congr rfl fun t _ ↦ (frob_iter_mul _ _ _).symm
  have hz := Fintype.linearIndependent_iff.1 h _ hrel
  apply hf0
  refine LinearMap.ext fun y ↦ ?_
  rw [hθ]
  simp only [LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have : θ k = 0 := hz (k, 0)
  rw [this, zero_mul, map_zero]

end A

/-! ## The relations over `K` and the orthogonal of the conjugates -/

section C

variable {U : Type*} [Fintype U]

/-- `ν ↦ Σ_u ν_u w_u`. -/
def relMap (w : U → E) : (U → K) →ₗ[K] E where
  toFun ν := ∑ u, ν u • w u
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
      RingHom.id_apply]

/-- The `K`-relations of `w`: `N = {ν ∈ K^U : Σ_u ν_u w_u = 0}`. -/
def rel (w : U → E) : Submodule K (U → K) := LinearMap.ker (relMap w)

/-- A vector over `K` is a relation of `w` when its combination of `w` is zero. -/
theorem mem_rel {w : U → E} {ν : U → K} : ν ∈ rel w ↔ ∑ u, algebraMap K E (ν u) * w u = 0 := by
  simp [rel, relMap, Algebra.smul_def]

/-- A vector of `K^U` in `E^U`. -/
def liftE (ν : U → K) : U → E := fun u ↦ algebraMap K E (ν u)

/-- The conjugate pairings `ℓ ↦ (Σ_u ℓ_u φ^t(w_u))_{t < 3}`, `E`-linear. -/
noncomputable def conjMap (w : U → E) : (U → E) →ₗ[E] (Fin 3 → E) where
  toFun ℓ t := ∑ u, ℓ u * frob^[t] (w u)
  map_add' x y := by funext t; simp [add_mul, Finset.sum_add_distrib]
  map_smul' a x := by funext t; simp [Finset.mul_sum, mul_assoc]

/-- `{ℓ ∈ E^U : Σ_u ℓ_u φ^t(w_u) = 0, t < 3}`. -/
noncomputable def annih (w : U → E) : Submodule E (U → E) := LinearMap.ker (conjMap w)

/-- A vector over `E` is orthogonal to the conjugates of `w` when its pairing with each is zero. -/
theorem mem_annih {w : U → E} {ℓ : U → E} :
    ℓ ∈ annih w ↔ ∀ t : Fin 3, ∑ u, ℓ u * frob^[t] (w u) = 0 := by
  simp only [annih, LinearMap.mem_ker, conjMap, LinearMap.coe_mk, AddHom.coe_mk, funext_iff,
      Pi.zero_apply]

/-- For `ℓ` in the annihilator, `u ↦ trK (θ ℓ_u)` is a relation of `w`. -/
theorem trK_mem_rel {w : U → E} {ℓ : U → E} (hℓ : ℓ ∈ annih w) (θ : E) :
    (fun u ↦ trK (θ * ℓ u)) ∈ rel w := by
  rw [mem_annih] at hℓ
  rw [mem_rel]
  simp only [algebraMap_trK]
  have h0 := hℓ 0
  have h1 := hℓ 1
  have h2 := hℓ 2
  simp only [Fin.val_zero, Function.iterate_zero, id_eq, Fin.val_one, Function.iterate_one,
      Fin.val_two]
    at h0 h1 h2
  -- the `φ`-part is `φ` of the `t = 2` sum, the `φ²`-part `φ²` of the `t = 1` sum
  have e1 : ∑ u, frob (θ * ℓ u) * w u = frob θ * frob (∑ u, ℓ u * frob^[2] (w u)) := by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hw : frob (frob^[2] (w u)) = w u := frob_frob_frob (w u)
    rw [map_mul, map_mul, hw]; ring
  have e2 : ∑ u, frob (frob (θ * ℓ u)) * w u =
      frob (frob θ) * frob (frob (∑ u, ℓ u * frob (w u))) := by
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [map_mul]
    rw [frob_frob_frob]; ring
  have e0 : ∑ u, θ * ℓ u * w u = θ * ∑ u, ℓ u * w u := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ ↦ by ring
  calc ∑ u, (θ * ℓ u + frob (θ * ℓ u) + frob (frob (θ * ℓ u))) * w u
      = ∑ u, θ * ℓ u * w u + ∑ u, frob (θ * ℓ u) * w u +
          ∑ u, frob (frob (θ * ℓ u)) * w u := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun u _ ↦ by ring
    _ = 0 := by rw [e0, e1, e2, h0, h2, h1]; simp

/-- **The relations over `K` span the orthogonal of the conjugates**: the `E`-span of the
`K`-relations of `w` is the orthogonal of the three conjugates of `w`. -/
theorem span_rel_eq_annih (w : U → E) :
    Submodule.span E (liftE '' (rel w : Set (U → K))) = annih w := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨ν, hν, rfl⟩
    rw [SetLike.mem_coe, mem_annih]
    intro t
    rw [SetLike.mem_coe, mem_rel] at hν
    have := congrArg (frob^[t]) hν
    rw [frob_iter_sum, frob_iter_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [frob_iter_mul, frob_iter_algebraMap]; rfl
  · intro ℓ hℓ
    obtain ⟨b, θ, hb⟩ := exists_trace_dual_basis
    have hsum : ℓ = ∑ j, b j • liftE (fun u ↦ trK (θ j * ℓ u)) := by
      funext u
      rw [hb (ℓ u)]
      simp only [Finset.sum_apply, Pi.smul_apply, liftE, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨_, trK_mem_rel hℓ (θ j), rfl⟩

end C


end LeanPcs.ZkAlg

end

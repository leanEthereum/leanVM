module

public import ArkLib.Data.Polynomial.UniversalHenselNumerator
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import Mathlib.Logic.Equiv.PartialEquiv

/-!
# The chart of a factor

[CWYZ26], Lemma 3.11 and Claim 4.9: the degree bound on a factor's Hensel numerators, applied in
the chart at a generic point. In order:

* Hensel numerators: a root's coefficients are the numerators, of bounded degree
  (`totalDegree_numerators_le`);
* the chart of a factor `R` and its coefficients (`chartRs`, `chartA`), which meet the numerators'
  hypotheses, the separant being `∂_Z R`.
-/

namespace LeanVM.Protocol.Whir.AffineCombiner

@[expose] public section

/-!
## Hensel numerators

Let `Rs : A[W][U]` be a polynomial in a root increment `U` (outer variable) with coefficients in
`A[W]`, `W` a parameter increment, and write `A_{a,b}` for the coefficient of `W^a U^b` and
`s = A_{0,1}` for the separant. ArkLib's `Polynomial.UniversalHenselNumerator.numerators Rs s d`
(`N_n`) is the recurrence `N_n = -Σ_{a ≤ n, b ≤ d} A_{a,b} s^(2a+b-2) [w^(n-a)] (Σ_{1 ≤ i < n} N_i w^i)^b`.
It is [CWYZ26], Lemma 3.11, after the substitution `W = s² w`, `U = s ε(w)`, which
clears every denominator: a root `E(W) = Σ e_i W^i` of `Rs(W, E(W)) = 0` gives
`ε(w) = E(s² w)/s`, `ε_i = e_i s^(2i-1)`.

* `eq_numerators_of_root` (correctness, over a field): if `s ≠ 0`, `deg_U Rs ≤ d`, `1 ≤ d`,
  `ε(0) = 0` and `Rs(s² w, s ε(w)) = 0`, then `ε_n = N_n` for every `n ≥ 1`.
* `totalDegree_numerators_le` (degrees, coefficients in `MvPolynomial σ K`): if
  `deg A_{a,b} + b ≤ h` for `b ≤ d`, `deg s ≤ h - 1`, `d ≤ h` and `1 ≤ h`, then
  `deg N_n ≤ 1 + (2n - 1)(h - 1)`, the bound of Lemma 3.11.
-/

section

open Finset Polynomial Polynomial.UniversalHenselNumerator

/-! ### Correctness -/

section Correctness

variable {K : Type*} [Field K]

/-- Scaling the variable scales the coefficients: `(p (c X))_a = c^a p_a`. -/
theorem coeff_comp_C_mul_X (p : K[X]) (c : K) (a : ℕ) :
    (p.comp (C c * X)).coeff a = c ^ a * p.coeff a := by
  rw [comp, eval₂_eq_sum_range, finsetSum_coeff]
  simp only [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split
  · ring
  · rw [coeff_eq_zero_of_natDegree_lt (by simp_all), mul_zero]

/-- Two polynomials without constant term that agree below `n` have equal `b`-th powers below
`n + b - 1`. -/
theorem coeff_pow_eq_of_agree {ε π : K[X]} (hε : ε.coeff 0 = 0) (hπ : π.coeff 0 = 0) {n : ℕ}
    (hagree : ∀ i < n, ε.coeff i = π.coeff i) {b m : ℕ} (hb : 1 ≤ b) (hm : m + 1 < n + b) :
    (ε ^ b).coeff m = (π ^ b).coeff m := by
  have hX : X ∣ ε := X_dvd_iff.mpr hε
  have hX' : X ∣ π := X_dvd_iff.mpr hπ
  have hdiff : X ^ n ∣ ε - π := X_pow_dvd_iff.mpr fun i hi ↦ by
    rw [coeff_sub, hagree i hi, sub_self]
  have hgeom : X ^ (b - 1) ∣ ∑ i ∈ range b, ε ^ i * π ^ (b - 1 - i) := dvd_sum fun i hi ↦ by
    have hi := mem_range.mp hi
    have hsplit : (X : K[X]) ^ (b - 1) = X ^ i * X ^ (b - 1 - i) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hX i) (pow_dvd_pow_of_dvd hX' _)
  have hdvd : X ^ (n + (b - 1)) ∣ ε ^ b - π ^ b := by
    have := mul_dvd_mul hgeom hdiff
    rwa [← pow_add, add_comm (b - 1), geom_sum₂_mul] at this
  have := (X_pow_dvd_iff.mp hdvd) m (by omega)
  rwa [coeff_sub, sub_eq_zero] at this

/-- The coefficients of `Rs(s² w, s ε(w))`. -/
theorem coeff_eval_scaled (Rs : Polynomial K[X]) (s : K) {d : ℕ} (hd : Rs.natDegree ≤ d)
    (ε : K[X]) (n : ℕ) :
    ((Rs.map (compRingHom (C (s ^ 2) * X))).eval (C s * ε)).coeff n =
      ∑ a ∈ range (n + 1), ∑ b ∈ range (d + 1),
        (Rs.coeff b).coeff a * s ^ (2 * a + b) * (ε ^ b).coeff (n - a) := by
  rw [eval_eq_sum_range' (n := d + 1) (lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_of_le hd)),
    finsetSum_coeff, sum_comm]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [coeff_map, coe_compRingHom, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [coeff_comp_C_mul_X, mul_pow, ← C_pow, coeff_C_mul]
  ring

/-- **Correctness of the Hensel numerators** ([CWYZ26, Lemma 3.11], uniqueness): if
`s = A_{0,1} ≠ 0` and `ε` without constant term satisfies `Rs(s² w, s ε(w)) = 0`, then
`ε_n = N_n` for every `n ≥ 1`. -/
theorem eq_numerators_of_root (Rs : Polynomial K[X]) (s : K) (hs : s ≠ 0)
    (h01 : (Rs.coeff 1).coeff 0 = s) {d : ℕ} (hd : Rs.natDegree ≤ d) (hd1 : 1 ≤ d)
    (ε : K[X]) (hε0 : ε.coeff 0 = 0)
    (hroot : (Rs.map (compRingHom (C (s ^ 2) * X))).eval (C s * ε) = 0) :
    ∀ n, 1 ≤ n → ε.coeff n = numerators Rs s d n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  set prior : ℕ → K := fun i ↦ if i ≤ t then numerators Rs s d i else 0
  set π := positivePrefix prior (t + 1)
  have hπ0 : π.coeff 0 = 0 := by simp [π, positivePrefix_coeff]
  have hagree : ∀ i < t + 1, ε.coeff i = π.coeff i := by
    intro i hi
    rw [positivePrefix_coeff]
    by_cases hi0 : i = 0
    · simp [hi0, hε0]
    · have hc : 0 < i ∧ i < t + 1 := ⟨by omega, hi⟩
      have hit : i ≤ t := by omega
      simp only [hc, hit, prior, and_self, ↓reduceIte]
      exact ih i hi (by omega)
  -- Termwise: `A s^(2a+b) (ε^b)_(n-a) = s² (A s^(2a+b-2) (π^b)_(n-a)) + [a = 0, b = 1] s² ε_n`.
  have hterm : ∀ a ∈ range (t + 1 + 1), ∀ b ∈ range (d + 1),
      (Rs.coeff b).coeff a * s ^ (2 * a + b) * (ε ^ b).coeff (t + 1 - a) =
        s ^ 2 * residualTerm Rs s (t + 1) a b prior +
          if a = 0 ∧ b = 1 then s ^ 2 * ε.coeff (t + 1) else 0 := by
    intro a _ b _
    simp only [residualTerm]
    by_cases h0 : a = 0 ∧ b = 1
    · obtain ⟨rfl, rfl⟩ := h0
      simp only [and_self, ↓reduceIte, Nat.sub_zero, pow_one, h01, positivePrefix_coeff_self]
      ring
    · simp only [h0, ↓reduceIte, add_zero]
      by_cases hab : 2 ≤ 2 * a + b
      · have hcoeff : (ε ^ b).coeff (t + 1 - a) = (π ^ b).coeff (t + 1 - a) := by
          rcases Nat.eq_zero_or_pos b with hb | hb
          · subst hb; simp
          · exact coeff_pow_eq_of_agree hε0 hπ0 hagree hb (by omega)
        have hp : s ^ (2 * a + b) = s ^ 2 * s ^ (2 * a + b - 2) := by
          rw [← pow_add]; congr 1; omega
        rw [hcoeff, hp]
        ring
      · have ha : a = 0 := by omega
        have hb : b = 0 := by omega
        subst ha hb
        simp [coeff_one]
  have hsum := coeff_eval_scaled Rs s hd ε (t + 1)
  rw [hroot, coeff_zero, sum_congr rfl fun a ha ↦ sum_congr rfl fun b hb ↦ hterm a ha b hb] at hsum
  simp only [sum_add_distrib, ← mul_sum] at hsum
  have hite : ∑ a ∈ range (t + 1 + 1), ∑ b ∈ range (d + 1),
      (if a = 0 ∧ b = 1 then s ^ 2 * ε.coeff (t + 1) else 0) = s ^ 2 * ε.coeff (t + 1) := by
    rw [sum_eq_single 0 (fun a _ ha ↦ sum_eq_zero fun b _ ↦ by simp [ha]) (by simp),
      sum_eq_single 1 (fun b _ hb ↦ by simp [hb]) (fun h ↦ absurd (mem_range.mpr (by omega)) h)]
    simp
  rw [hite] at hsum
  have hN : numerators Rs s d (t + 1) =
      -∑ a ∈ range (t + 1 + 1), ∑ b ∈ range (d + 1), residualTerm Rs s (t + 1) a b prior := by
    rw [numerators_succ, numeratorStep]
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  rw [hN]
  have : s ^ 2 * (ε.coeff (t + 1) + ∑ a ∈ range (t + 1 + 1), ∑ b ∈ range (d + 1),
      residualTerm Rs s (t + 1) a b prior) = 0 := by linear_combination -hsum
  have := (mul_eq_zero.mp this).resolve_left hs2
  linear_combination this

end Correctness

/-! ### Degrees -/

section Degrees

variable {σ K : Type*} [Field K]

/-- The coefficients of a power of a prefix without constant term: a nonzero coefficient at `m`
of `π^b` has `b ≤ m` and degree at most `b + (2m - b)(h - 1)`, when every nonzero coefficient
`π_i` has `1 ≤ i` and degree at most `1 + (2i - 1)(h - 1)`. -/
theorem totalDegree_coeff_pow_le (π : Polynomial (MvPolynomial σ K)) (h : ℕ)
    (hπ : ∀ i, π.coeff i ≠ 0 → 1 ≤ i ∧ (π.coeff i).totalDegree ≤ 1 + (2 * i - 1) * (h - 1))
    (b : ℕ) : ∀ m, (π ^ b).coeff m ≠ 0 →
      b ≤ m ∧ ((π ^ b).coeff m).totalDegree ≤ b + (2 * m - b) * (h - 1) := by
  induction b with
  | zero =>
    intro m hm
    rw [pow_zero, coeff_one] at hm ⊢
    split_ifs at hm with h0
    · subst h0; simp
    · exact absurd rfl hm
  | succ b ih =>
    intro m hm
    rw [pow_succ, coeff_mul] at hm ⊢
    -- Every nonzero term `(π^b)_i π_j` has `b ≤ i`, `1 ≤ j` and the degree bound.
    have hterm : ∀ x ∈ antidiagonal m, (π ^ b).coeff x.1 * π.coeff x.2 ≠ 0 →
        b + 1 ≤ m ∧ ((π ^ b).coeff x.1 * π.coeff x.2).totalDegree ≤
          b + 1 + (2 * m - (b + 1)) * (h - 1) := by
      intro x hx hne
      have hx := mem_antidiagonal.mp hx
      obtain ⟨hb, hdb⟩ := ih x.1 (left_ne_zero_of_mul hne)
      obtain ⟨hj, hdj⟩ := hπ x.2 (right_ne_zero_of_mul hne)
      refine ⟨by omega, (MvPolynomial.totalDegree_mul _ _).trans ?_⟩
      have harith : (2 * x.1 - b) + (2 * x.2 - 1) = 2 * m - (b + 1) := by omega
      calc _ ≤ b + (2 * x.1 - b) * (h - 1) + (1 + (2 * x.2 - 1) * (h - 1)) := add_le_add hdb hdj
        _ = b + 1 + ((2 * x.1 - b) + (2 * x.2 - 1)) * (h - 1) := by ring
        _ = _ := by rw [harith]
    obtain ⟨x, hx, hne⟩ := exists_ne_zero_of_sum_ne_zero hm
    refine ⟨(hterm x hx hne).1, (MvPolynomial.totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun y hy ↦ ?_)⟩
    by_cases hy0 : (π ^ b).coeff y.1 * π.coeff y.2 = 0
    · rw [hy0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
    · exact (hterm y hy hy0).2

/-- **Degree of the Hensel numerators** ([CWYZ26, Lemma 3.11]): if `deg A_{a,b} + b ≤ h` for
`b ≤ d`,
`deg s ≤ h - 1`, `d ≤ h` and `1 ≤ h`, then `deg N_n ≤ 1 + (2n - 1)(h - 1)` for `n ≥ 1`. -/
theorem totalDegree_numerators_le (Rs : Polynomial (Polynomial (MvPolynomial σ K)))
    (s : MvPolynomial σ K) {d h : ℕ} (hdh : d ≤ h)
    (hA : ∀ a b, b ≤ d → ((Rs.coeff b).coeff a).totalDegree + b ≤ h)
    (hs : s.totalDegree ≤ h - 1) :
    ∀ n, 1 ≤ n → (numerators Rs s d n).totalDegree ≤ 1 + (2 * n - 1) * (h - 1) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  set prior : ℕ → MvPolynomial σ K := fun i ↦ if i ≤ t then numerators Rs s d i else 0
  set π := positivePrefix prior (t + 1)
  have hπ : ∀ i, π.coeff i ≠ 0 → 1 ≤ i ∧ (π.coeff i).totalDegree ≤ 1 + (2 * i - 1) * (h - 1) := by
    intro i hi
    rw [positivePrefix_coeff] at hi ⊢
    split_ifs at hi ⊢ with hc
    · simp only [prior, show i ≤ t by omega, ↓reduceIte] at hi ⊢
      exact ⟨hc.1, ih i (by omega) hc.1⟩
    · exact absurd rfl hi
  rw [numerators_succ, numeratorStep, MvPolynomial.totalDegree_neg]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha ↦ ?_)
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb ↦ ?_)
  have ha := mem_range.mp ha
  have hb := mem_range.mp hb
  simp only [residualTerm]
  by_cases hz : (π ^ b).coeff (t + 1 - a) = 0
  · rw [hz, mul_zero, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  obtain ⟨hbm, hdeg⟩ := totalDegree_coeff_pow_le π h hπ b _ hz
  -- `2a + b ≥ 2`: the terms `(0, 0)` and `(0, 1)` vanish.
  have hab : 2 ≤ 2 * a + b := by
    rcases Nat.eq_zero_or_pos a with ha0 | ha0
    · subst ha0
      rcases Nat.lt_or_ge b 2 with hb2 | hb2
      · interval_cases b
        · simp [coeff_one] at hz
        · exact absurd (by simp [π]) hz
      · omega
    · omega
  have hAb := hA a b (by omega)
  calc ((Rs.coeff b).coeff a * s ^ (2 * a + b - 2) * (π ^ b).coeff (t + 1 - a)).totalDegree
      ≤ (h - b) + (2 * a + b - 2) * (h - 1) + (b + (2 * (t + 1 - a) - b) * (h - 1)) := by
        refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ hdeg)
        refine (MvPolynomial.totalDegree_mul _ _).trans
          (add_le_add (show ((Rs.coeff b).coeff a).totalDegree ≤ h - b by omega) ?_)
        exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hs)
    _ = h + ((2 * a + b - 2) + (2 * (t + 1 - a) - b)) * (h - 1) := by
        have : h - b + b = h := by omega
        rw [add_mul]; omega
    _ ≤ 1 + (2 * (t + 1) - 1) * (h - 1) := by
        rw [show (2 * a + b - 2) + (2 * (t + 1 - a) - b) = 2 * (t + 1) - 2 by omega]
        rcases Nat.eq_zero_or_pos (h - 1) with h1 | h1
        · rw [h1]; simp; omega
        · have : h = (h - 1) + 1 := by omega
          rw [show 2 * (t + 1) - 1 = (2 * (t + 1) - 2) + 1 by omega, add_mul, one_mul]
          omega

end Degrees

end

/-!
## The chart of a factor

[CWYZ26], Claim 4.9, in the coordinates of its proof: for `R ∈ L[X, Y, Z]`, the center
is the indeterminate `T₀` of `K₀ = L(T₀)`, and the chart ring is `K₀[Y, V, Z]` (`ChartRing L`,
variables `0, 1, 2`). The shifted polynomial `chartRs R = R(T₀ + W, Y + V W, Z + U)` lies in
`ChartRing[W][U]`, with `U` outer; `chartA R a b` is its coefficient of `W^a U^b`.

* `goodDeg_chartRs`: if every monomial `X^i Y^t Z^j` of `R` has `t + j ≤ h`, a nonzero
  `A_{a,b}` has `deg A_{a,b} + b ≤ h` (degrees in `Y, V, Z`), so the hypotheses of
  `totalDegree_numerators_le` hold with `d = h`.
* `map_chartRs`: at a point `y`, `chartRs R` specializes to `R(T₀ + W, y₀ + y₁ W, y₂ + U)`.
* `coeff_aeval_add_X`: the coefficients of `U⁰` and `U¹` in `R(c₀, c₁, c₂ + U)` are `R(c)` and
  `∂_Z R(c)`, so the separant `A_{0,1}` is `∂_Z R(T₀, Y, Z)`.
* `chartA_zero_one_eq_zero`: if the hypersurface `A_{0,0} = R(T₀, Y, Z)` vanishes identically,
  so does the separant.
-/

section

open Finset Polynomial

variable {L : Type*} [Field L]

/-- The chart ring `L(T₀)[Y, V, Z]`. -/
abbrev ChartRing (L : Type*) [Field L] := MvPolynomial (Fin 3) (RatFunc L)

/-- The substitution `X ↦ T₀ + W`, `Y ↦ Y + V W`, `Z ↦ Z + U`. -/
noncomputable def chartSubst : Fin 3 → Polynomial (Polynomial (ChartRing L)) :=
  ![C (C (MvPolynomial.C RatFunc.X) + X), C (C (MvPolynomial.X 0) + C (MvPolynomial.X 1) * X),
    C (C (MvPolynomial.X 2)) + X]

/-- **The shifted polynomial** `R(T₀ + W, Y + V W, Z + U)`. -/
noncomputable def chartRs (R : MvPolynomial (Fin 3) L) : Polynomial (Polynomial (ChartRing L)) :=
  MvPolynomial.aeval chartSubst R

/-- The coefficient `A_{a,b}` of `W^a U^b`. -/
noncomputable def chartA (R : MvPolynomial (Fin 3) L) (a b : ℕ) : ChartRing L :=
  ((chartRs R).coeff b).coeff a

/-! ### A ring hom through `aeval` -/

/-- A ring hom compatible with the structure maps from `L` commutes with `aeval`. -/
theorem map_aeval_of_comm {S S' : Type*} [CommRing S] [CommRing S'] [Algebra L S]
    [Algebra L S'] (φ : S →+* S') (hφ : ∀ c : L, φ (algebraMap L S c) = algebraMap L S' c)
    {σ : Type*} (f : σ → S) (R : MvPolynomial σ L) :
    φ (MvPolynomial.aeval f R) = MvPolynomial.aeval (fun i ↦ φ (f i)) R := by
  induction R using MvPolynomial.induction_on with
  | C c => simp [hφ]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- `map_aeval_of_comm` with the image of the substitution given. -/
theorem map_aeval_eq {S S' : Type*} [CommRing S] [CommRing S'] [Algebra L S] [Algebra L S']
    (φ : S →+* S') (hφ : ∀ c : L, φ (algebraMap L S c) = algebraMap L S' c) {σ : Type*}
    (f : σ → S) (g : σ → S') (hfg : ∀ i, φ (f i) = g i) (R : MvPolynomial σ L) :
    φ (MvPolynomial.aeval f R) = MvPolynomial.aeval g R := by
  rw [map_aeval_of_comm φ hφ, show (fun i ↦ φ (f i)) = g from funext hfg]

/-! ### Degrees -/

section Degrees

/-- Every coefficient of `p ∈ ChartRing[W]` has degree at most `w`. -/
def InnerDeg (p : Polynomial (ChartRing L)) (w : ℕ) : Prop := ∀ a, (p.coeff a).totalDegree ≤ w

/-- A nonzero coefficient `A_{a,b}` of `Φ` has `deg A_{a,b} + b ≤ w`. -/
def GoodDeg (Φ : Polynomial (Polynomial (ChartRing L))) (w : ℕ) : Prop :=
  ∀ a b, (Φ.coeff b).coeff a ≠ 0 → ((Φ.coeff b).coeff a).totalDegree + b ≤ w

/-- The degree of a nonzero sum, plus `b`, from its nonzero terms. -/
theorem totalDegree_sum_add_le {ι σ R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) {b w : ℕ} (hne : ∑ i ∈ s, f i ≠ 0)
    (hf : ∀ i ∈ s, f i ≠ 0 → (f i).totalDegree + b ≤ w) :
    (∑ i ∈ s, f i).totalDegree + b ≤ w := by
  obtain ⟨i₀, hi₀, h₀⟩ := exists_ne_zero_of_sum_ne_zero hne
  have hbw : b ≤ w := le_trans (Nat.le_add_left _ _) (hf i₀ hi₀ h₀)
  have : (∑ i ∈ s, f i).totalDegree ≤ w - b := by
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi ↦ ?_)
    by_cases hz : f i = 0
    · rw [hz, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
    · have := hf i hi hz; omega
  omega

theorem InnerDeg.add {p q : Polynomial (ChartRing L)} {w : ℕ} (hp : InnerDeg p w)
    (hq : InnerDeg q w) : InnerDeg (p + q) w := fun a ↦ by
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp a) (hq a))

theorem innerDeg_C {x : ChartRing L} {w : ℕ} (hx : x.totalDegree ≤ w) : InnerDeg (C x) w :=
  fun a ↦ by
    rw [coeff_C]; split_ifs
    · exact hx
    · simp

theorem innerDeg_C_mul_X {x : ChartRing L} {w : ℕ} (hx : x.totalDegree ≤ w) :
    InnerDeg (C x * X) w := fun a ↦ by
  rw [coeff_C_mul_X]; split_ifs
  · exact hx
  · simp

theorem innerDeg_X : InnerDeg (X : Polynomial (ChartRing L)) 0 := fun a ↦ by
  rw [coeff_X]; split_ifs <;> simp

theorem GoodDeg.mono {Φ : Polynomial (Polynomial (ChartRing L))} {w w' : ℕ} (h : GoodDeg Φ w)
    (hw : w ≤ w') : GoodDeg Φ w' := fun a b hne ↦ (h a b hne).trans hw

theorem GoodDeg.add {Φ Ψ : Polynomial (Polynomial (ChartRing L))} {w : ℕ} (hΦ : GoodDeg Φ w)
    (hΨ : GoodDeg Ψ w) : GoodDeg (Φ + Ψ) w := by
  intro a b hne
  rw [coeff_add, coeff_add] at hne ⊢
  by_cases h1 : (Φ.coeff b).coeff a = 0
  · rw [h1, zero_add] at hne ⊢; exact hΨ a b hne
  by_cases h2 : (Ψ.coeff b).coeff a = 0
  · rw [h2, add_zero] at hne ⊢; exact hΦ a b hne
  have e1 := hΦ a b h1
  have e2 := hΨ a b h2
  have e3 := MvPolynomial.totalDegree_add ((Φ.coeff b).coeff a) ((Ψ.coeff b).coeff a)
  omega

theorem goodDeg_C {p : Polynomial (ChartRing L)} {w : ℕ} (hp : InnerDeg p w) :
    GoodDeg (C p) w := by
  intro a b hne
  rw [coeff_C] at hne ⊢
  split_ifs at hne ⊢ with hb
  · subst hb; simpa using hp a
  · simp at hne

theorem goodDeg_X : GoodDeg (X : Polynomial (Polynomial (ChartRing L))) 1 := by
  intro a b hne
  rw [coeff_X] at hne ⊢
  split_ifs at hne ⊢ with hb
  · subst hb
    rw [coeff_one] at hne ⊢
    split_ifs at hne ⊢ <;> simp_all
  · simp at hne

theorem GoodDeg.mul {Φ Ψ : Polynomial (Polynomial (ChartRing L))} {w₁ w₂ : ℕ}
    (hΦ : GoodDeg Φ w₁) (hΨ : GoodDeg Ψ w₂) : GoodDeg (Φ * Ψ) (w₁ + w₂) := by
  intro a b hne
  rw [coeff_mul, finsetSum_coeff] at hne ⊢
  refine totalDegree_sum_add_le _ _ hne fun x hx hxne ↦ ?_
  have hx := mem_antidiagonal.mp hx
  rw [coeff_mul] at hxne ⊢
  have : b = x.1 + x.2 := hx.symm
  rw [this]
  refine totalDegree_sum_add_le _ _ hxne fun y _ hyne ↦ ?_
  have h1 := hΦ y.1 x.1 (left_ne_zero_of_mul hyne)
  have h2 := hΨ y.2 x.2 (right_ne_zero_of_mul hyne)
  have := MvPolynomial.totalDegree_mul ((Φ.coeff x.1).coeff y.1) ((Ψ.coeff x.2).coeff y.2)
  omega

theorem goodDeg_one : GoodDeg (1 : Polynomial (Polynomial (ChartRing L))) 0 :=
  goodDeg_C (innerDeg_C (by simp))

theorem GoodDeg.pow {Φ : Polynomial (Polynomial (ChartRing L))} {w : ℕ} (hΦ : GoodDeg Φ w)
    (n : ℕ) : GoodDeg (Φ ^ n) (n * w) := by
  induction n with
  | zero => simpa using goodDeg_one
  | succ n ih =>
    rw [pow_succ, add_mul, one_mul]
    exact ih.mul hΦ

theorem goodDeg_chartSubst_zero : GoodDeg (chartSubst (L := L) 0) 0 :=
  goodDeg_C ((innerDeg_C (by simp)).add (by simpa using innerDeg_X))

theorem goodDeg_chartSubst_one : GoodDeg (chartSubst (L := L) 1) 1 :=
  goodDeg_C ((innerDeg_C (by simp)).add (innerDeg_C_mul_X (by simp)))

theorem goodDeg_chartSubst_two : GoodDeg (chartSubst (L := L) 2) 1 :=
  (goodDeg_C (innerDeg_C (by simp))).add goodDeg_X

/-- **Coefficient degrees of the chart**: if every monomial `X^i Y^t Z^j` of `R` has
`t + j ≤ h`, then `deg A_{a,b} + b ≤ h` for every nonzero `A_{a,b}`. -/
theorem goodDeg_chartRs (R : MvPolynomial (Fin 3) L) {h : ℕ}
    (hR : ∀ m ∈ R.support, m 1 + m 2 ≤ h) : GoodDeg (chartRs R) h := by
  classical
  rw [chartRs, R.as_sum, map_sum]
  intro a b hne
  rw [finsetSum_coeff, finsetSum_coeff] at hne ⊢
  refine totalDegree_sum_add_le _ _ hne fun m hm hmne ↦ ?_
  have hterm : GoodDeg (MvPolynomial.aeval (chartSubst (L := L)) (MvPolynomial.monomial m (R.coeff m)))
      (m 1 + m 2) := by
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_three]
    have hc : GoodDeg (algebraMap L (Polynomial (Polynomial (ChartRing L))) (R.coeff m)) 0 := by
      rw [Polynomial.algebraMap_apply, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_apply]
      exact goodDeg_C (innerDeg_C (by simp))
    have := ((hc.mul (goodDeg_chartSubst_zero.pow (m 0))).mul
      (goodDeg_chartSubst_one.pow (m 1))).mul (goodDeg_chartSubst_two.pow (m 2))
    simpa [mul_assoc] using this
  exact (hterm.mono (hR m hm)) a b hmne

/-- The outer degree of the chart is at most `h`. -/
theorem natDegree_chartRs_le (R : MvPolynomial (Fin 3) L) {h : ℕ}
    (hR : ∀ m ∈ R.support, m 1 + m 2 ≤ h) : (chartRs R).natDegree ≤ h := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun b hb ↦
    AddMonoidAlgebra.ext <| Finsupp.ext fun a ↦ ?_
  by_contra hne
  have := goodDeg_chartRs R hR a b hne
  have hbh : b ≤ h := by omega
  exact absurd hb (not_lt.mpr (by exact_mod_cast hbh))

/-- The Hensel hypotheses: `deg A_{a,b} + b ≤ h` for `b ≤ h`. -/
theorem chartA_totalDegree_le (R : MvPolynomial (Fin 3) L) {h : ℕ}
    (hR : ∀ m ∈ R.support, m 1 + m 2 ≤ h) (a b : ℕ) (hb : b ≤ h) :
    (chartA R a b).totalDegree + b ≤ h := by
  by_cases hz : chartA R a b = 0
  · rw [hz, MvPolynomial.totalDegree_zero]; omega
  · exact goodDeg_chartRs R hR a b hz

end Degrees

/-! ### Specialization -/

section Specialization

variable {K' : Type*} [Field K'] [Algebra (RatFunc L) K'] [Algebra L K']
  [IsScalarTower L (RatFunc L) K']

/-- **The chart at a point** `y`: `R(T₀ + W, y₀ + y₁ W, y₂ + U)`. -/
theorem map_chartRs (R : MvPolynomial (Fin 3) L) (y : Fin 3 → K') :
    (chartRs R).map (mapRingHom (MvPolynomial.aeval y).toRingHom) =
      MvPolynomial.aeval ![C (C (algebraMap (RatFunc L) K' RatFunc.X) + X),
        C (C (y 0) + C (y 1) * X), C (C (y 2)) + X] R := by
  rw [chartRs, ← coe_mapRingHom]
  refine map_aeval_eq (S := (ChartRing L)[X][X]) (S' := K'[X][X])
    (mapRingHom (mapRingHom (MvPolynomial.aeval (R := RatFunc L) y).toRingHom)) (fun c ↦ ?_) _ _
    (fun i ↦ ?_) R
  · simp [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_apply,
      IsScalarTower.algebraMap_apply L (RatFunc L) K']
  · fin_cases i <;> simp [chartSubst]

/-- **The coefficients of `R(c₀, c₁, c₂ + U)`**: `U⁰` gives `R(c)`, `U¹` gives `∂_Z R(c)`. -/
theorem coeff_aeval_add_X {S : Type*} [CommRing S] [Algebra L S] (R : MvPolynomial (Fin 3) L)
    (c : Fin 3 → S) :
    (MvPolynomial.aeval ![C (c 0), C (c 1), C (c 2) + X] R).coeff 0 = MvPolynomial.aeval c R ∧
      (MvPolynomial.aeval ![C (c 0), C (c 1), C (c 2) + X] R).coeff 1 =
        MvPolynomial.aeval c (MvPolynomial.pderiv 2 R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply, coeff_C]
  | add p q hp hq => simp [hp.1, hp.2, hq.1, hq.2]
  | mul_X p i hp =>
    refine ⟨?_, ?_⟩
    · rw [map_mul, MvPolynomial.aeval_X, mul_coeff_zero, hp.1, map_mul, MvPolynomial.aeval_X]
      fin_cases i <;> simp
    · rw [map_mul, MvPolynomial.aeval_X, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self]
      rw [hp.1, hp.2, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        MvPolynomial.aeval_X]
      fin_cases i <;> simp [MvPolynomial.pderiv_X, coeff_C, coeff_X] <;> ring

/-- At a point, the separant `A_{0,1}` is `∂_Z R(T₀, y₀, y₂)` and `A_{0,0}` is `R(T₀, y₀, y₂)`. -/
theorem aeval_chartA_zero (R : MvPolynomial (Fin 3) L) (y : Fin 3 → K') :
    MvPolynomial.aeval y (chartA R 0 0) =
        MvPolynomial.aeval ![algebraMap (RatFunc L) K' RatFunc.X, y 0, y 2] R ∧
      MvPolynomial.aeval y (chartA R 0 1) =
        MvPolynomial.aeval ![algebraMap (RatFunc L) K' RatFunc.X, y 0, y 2]
          (MvPolynomial.pderiv 2 R) := by
  set c : Fin 3 → K' := ![algebraMap (RatFunc L) K' RatFunc.X, y 0, y 2]
  -- Setting `W = 0` in the chart at `y` leaves `R(T₀, y₀, y₂ + U)`.
  have hW : ((chartRs R).map (mapRingHom (MvPolynomial.aeval y).toRingHom)).map
      (evalRingHom 0) = MvPolynomial.aeval ![C (c 0), C (c 1), C (c 2) + X] R := by
    rw [map_chartRs, ← coe_mapRingHom]
    refine map_aeval_eq (S := K'[X][X]) (S' := K'[X]) (mapRingHom (evalRingHom (0 : K')))
      (fun a ↦ ?_) _ _ (fun i ↦ ?_) R
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i <;> simp [c]
  have hcoeff (b : ℕ) : (((chartRs R).map (mapRingHom (MvPolynomial.aeval y).toRingHom)).map
      (evalRingHom 0)).coeff b = MvPolynomial.aeval y (chartA R 0 b) := by
    simp [chartA, coeff_map, ← coeff_zero_eq_eval_zero]
  have hc := coeff_aeval_add_X R c
  rw [← hW, hcoeff, hcoeff] at hc
  exact hc

/-- If the hypersurface `A_{0,0} = R(T₀, Y, Z)` vanishes identically, so does the separant. -/
theorem chartA_zero_one_eq_zero (R : MvPolynomial (Fin 3) L) (h : chartA R 0 0 = 0) :
    chartA R 0 1 = 0 := by
  set c : Fin 3 → ChartRing L :=
    ![MvPolynomial.C RatFunc.X, MvPolynomial.X 0, MvPolynomial.X 2]
  -- `R(T₀, Y, Z + U)`, the chart at `W = 0`.
  have hW : (chartRs R).map (evalRingHom 0) = MvPolynomial.aeval ![C (c 0), C (c 1), C (c 2) + X] R := by
    rw [chartRs, ← coe_mapRingHom]
    refine map_aeval_eq (S := (ChartRing L)[X][X]) (S' := (ChartRing L)[X])
      (mapRingHom (evalRingHom (0 : ChartRing L))) (fun a ↦ ?_) _ _ (fun i ↦ ?_) R
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i <;> simp [chartSubst, c]
  have hcoeff (b : ℕ) : ((chartRs R).map (evalRingHom 0)).coeff b = chartA R 0 b := by
    simp [chartA, coeff_map, ← coeff_zero_eq_eval_zero]
  have hc := coeff_aeval_add_X R c
  rw [← hW, hcoeff, hcoeff] at hc
  -- `Z ↦ Z + U` sends `R(T₀, Y, Z)` to `R(T₀, Y, Z + U)`.
  let σU : ChartRing L →+* Polynomial (ChartRing L) := (MvPolynomial.aeval
    ![C (MvPolynomial.X 0), C (MvPolynomial.X 1), C (MvPolynomial.X 2) + X]).toRingHom
  have hσ : σU (MvPolynomial.aeval c R) = MvPolynomial.aeval ![C (c 0), C (c 1), C (c 2) + X] R := by
    refine map_aeval_eq (S := ChartRing L) (S' := (ChartRing L)[X]) σU (fun a ↦ ?_) _ _
      (fun i ↦ ?_) R
    · simp [σU, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_apply]
    · fin_cases i <;> simp [σU, c]
  rw [← hW, ← hc.1, h, map_zero] at hσ
  rw [← hcoeff, ← hσ, coeff_zero]

end Specialization

end

end

end LeanVM.Protocol.Whir.AffineCombiner

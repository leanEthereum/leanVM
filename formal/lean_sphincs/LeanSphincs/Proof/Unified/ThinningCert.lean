module

public import LeanSphincs.Proof.Unified.CellThinning
public import LeanSphincs.Proof.Checkers.Unified
public import LeanSphincs.Proof.Base.SplitCert
public import LeanSphincs.Proof.CoverBound.MomentTable
public import LeanSphincs.Proof.Own.ClosingLarge

@[expose] public section

/-! Soundness of the unified Monotone-Poissonization + Cell-Thinning + Bellman certificate checker
(`Proof/Checkers/Unified.lean`), producing `det_small_caseUnified` for all `x ∈ [1, cert.qCut]`. -/

open OracleComp OracleSpec ENNReal NNReal

namespace leanSphincs.Security.Unified

open Concrete ForsPrice ForsPotential PotentialA EncodingCode HiddenDebt SeedModel Reduce
  leanSphincs.Base.Domination leanSphincs.Base.H0
  leanSphincs.Security.H0Avg leanSphincs.Security.H0

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option exponentiation.threshold 512
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

/-! ### Definitions used throughout

 They come first: a `def` or `structure` waits for the proofs above it, so placing them before every
 theorem lets the proofs of the file elaborate in parallel. -/

/-- Scaled per-index mark functional: `2^(D - H) * (yM | yN | yZ)`. -/
noncomputable def varMark [Params] (var : ℕ) (Xs : Multiset (FTree → FLeaf)) : ℝ≥0∞ :=
  ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) *
    (if var = 0 then yM Xs else if var = 1 then yNU Xs else yZ Xs)

noncomputable def envMu (env : PoisEnvCert) : ℝ≥0 := ⟨max 0 (env.mu : ℝ), le_max_left _ _⟩

structure PoisEnvProps [Params] (env : PoisEnvCert) : Prop where
  hμ_pos : (0 : ℚ) < env.mu
  hμ_eq : (envMu env : ℝ) = (env.mu : ℝ)
  htail_pos : (0 : ℚ) < env.tail
  htail_lt1 : env.tail < 1
  hpois_tail : ∑ s ∈ Finset.range (signatureLimit + env.kMax),
      poisW ((Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0) * envMu env) s ≤ ENNReal.ofReal (env.tail : ℝ)
  hpW_len : env.pW.length = 45
  hpW_nn : ∀ n < 45, (0 : ℚ) ≤ env.pW.getD n 0
  hpW_ge : ∀ n < 45, poisW (envMu env) n ≤ ENNReal.ofReal (env.pW.getD n 0 : ℝ)
  hpWLo_len : env.pWLo.length = 10
  hpWLo_nn : ∀ n < 10, (0 : ℚ) ≤ env.pWLo.getD n 0
  hpWLo_le : ∀ n < 10, ENNReal.ofReal (env.pWLo.getD n 0 : ℝ) ≤ poisW (envMu env) n
  hpSmLo_pos : (0 : ℚ) < env.pSmLo
  hpSmHi_le1 : env.pSmHi ≤ 1
  hpSmHi_pos : (0 : ℝ) < env.pSmHi
  hpSmHi : pSm (envMu env) ≤ ENNReal.ofReal (env.pSmHi : ℝ)
  hpSmLo : ENNReal.ofReal (env.pSmLo : ℝ) ≤ pSm (envMu env)
  hcells_nodup : env.cells.Nodup
  hcells_sum : ∀ c ∈ env.cells, cellSum c ≤ 2 ^ subtreeHeight
  hcellP_len : env.cellP.length = env.cells.length
  hcellPLo_len : env.cellPLo.length = env.cells.length
  hcellP_ge : ∀ i < env.cells.length,
    cellProb (envMu env) (env.cells.getD i (0, 0, 0, 0)) ≤ ENNReal.ofReal (env.cellP.getD i 0 : ℝ)
  hcellPLo_nn : ∀ i < env.cells.length, (0 : ℚ) ≤ env.cellPLo.getD i 0
  hcellPLo_le : ∀ i < env.cells.length,
    ENNReal.ofReal (env.cellPLo.getD i 0 : ℝ) ≤ cellProb (envMu env) (env.cells.getD i (0, 0, 0, 0))
  hrestProb_nn : (0 : ℚ) ≤ env.restProb
  hrestProb : 1 - ∑ c ∈ env.cells.toFinset, cellProb (envMu env) c ≤ ENNReal.ofReal (env.restProb : ℝ)
  hmeanPTot : poisIID (envMu env) (avgK fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d) 0 ≤
    ENNReal.ofReal (env.meanPTot : ℝ)
  hmeanCTot : poisIID (envMu env) (avgK fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * priceNear d) 0 ≤
    ENNReal.ofReal (env.meanCTot : ℝ)
  hrestP_nn : (0 : ℚ) ≤ env.restP
  hrestP : poisIID (envMu env) (avgK fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d) 0 -
      ∑ c ∈ env.cells.toFinset,
        cellProb (envMu env) c * cellExpect (envMu env) c (fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d) ≤
    ENNReal.ofReal (env.restP : ℝ)
  hrestC_nn : (0 : ℚ) ≤ env.restC
  hrestC : poisIID (envMu env) (avgK fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * priceNear d) 0 -
      ∑ c ∈ env.cells.toFinset,
        cellProb (envMu env) c * cellExpect (envMu env) c (fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * priceNear d) ≤
    ENNReal.ofReal (env.restC : ℝ)

/-! ### Section 1: Elementary Real & Rational Soundness Helpers -/

section Helpers

theorem powUpGo_ge (P : ℕ) : ∀ (bits : ℕ) (x : ℚ) (y : ℝ) (e : ℕ),
    0 ≤ y → y ≤ x → e < 2 ^ bits → y ^ e ≤ (powUpGo P bits x e : ℝ)
  | 0, _, _, e, _, _, he => by
      have : e = 0 := by simp at he; omega
      subst this; simp [powUpGo]
  | bits + 1, x, y, 0, _, _, _ => by simp [powUpGo]
  | bits + 1, x, y, e + 1, hy0, hyx, he => by
      have hx0 : (0 : ℝ) ≤ x := hy0.trans hyx
      have he2 : (e + 1) / 2 < 2 ^ bits := by
        have : 2 ^ (bits + 1) = 2 * 2 ^ bits := by ring
        omega
      have hsq : y * y ≤ (rup (x * x) P : ℝ) :=
        (mul_le_mul hyx hyx hy0 hx0).trans (by exact_mod_cast le_rup (x * x) P)
      have hih := powUpGo_ge P bits (rup (x * x) P) (y * y) ((e + 1) / 2) (mul_nonneg hy0 hy0) hsq he2
      have hpow_eq : (y * y) ^ ((e + 1) / 2) = y ^ (2 * ((e + 1) / 2)) := by
        rw [← sq, ← pow_mul]
      rw [hpow_eq] at hih
      simp only [powUpGo]
      split_ifs with hmod
      · have heq : 2 * ((e + 1) / 2) = e + 1 := by omega
        rwa [heq] at hih
      · have heq : e + 1 = 2 * ((e + 1) / 2) + 1 := by omega
        have hr : (y ^ (e + 1) : ℝ) = y * y ^ (2 * ((e + 1) / 2)) := by
          conv_lhs => rw [heq, pow_succ']
        rw [hr]
        calc y * y ^ (2 * ((e + 1) / 2))
            ≤ (x : ℝ) * (powUpGo P bits (rup (x * x) P) ((e + 1) / 2) : ℝ) :=
              mul_le_mul hyx hih (pow_nonneg hy0 _) hx0
          _ = ((x * powUpGo P bits (rup (x * x) P) ((e + 1) / 2) : ℚ) : ℝ) := by push_cast; rfl
          _ ≤ (rup (x * powUpGo P bits (rup (x * x) P) ((e + 1) / 2)) P : ℝ) := by
              exact_mod_cast le_rup _ P

theorem powUpQ_ge (P : ℕ) {x : ℚ} {y : ℝ} {e : ℕ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (he : e < 2 ^ 32) :
    y ^ e ≤ (powUpQ P x e : ℝ) :=
  powUpGo_ge P 32 x y e hy0 hyx he

theorem powLoGo_nonneg (P : ℕ) : ∀ (bits : ℕ) (x : ℚ) (e : ℕ), 0 ≤ x → 0 ≤ powLoGo P bits x e
  | 0, _, _, _ => le_rfl
  | _ + 1, _, 0, _ => zero_le_one
  | bits + 1, x, e + 1, hx => by
      simp only [powLoGo]
      have hih := powLoGo_nonneg P bits (rdown (x * x) P) ((e + 1) / 2) (rdown_nonneg (mul_nonneg hx hx) P)
      split_ifs
      · exact hih
      · exact rdown_nonneg (mul_nonneg hx hih) P

theorem powLoGo_le (P : ℕ) : ∀ (bits : ℕ) (x : ℚ) (y : ℝ) (e : ℕ),
    0 ≤ x → (x : ℝ) ≤ y → e < 2 ^ bits → (powLoGo P bits x e : ℝ) ≤ y ^ e
  | 0, _, _, e, _, _, he => by
      have : e = 0 := by simp at he; omega
      subst this; simp [powLoGo]
  | bits + 1, x, y, 0, _, _, _ => by simp [powLoGo]
  | bits + 1, x, y, e + 1, hx0, hxy, he => by
      have hx0R : (0 : ℝ) ≤ x := by exact_mod_cast hx0
      have hy0 : 0 ≤ y := hx0R.trans hxy
      have he2 : (e + 1) / 2 < 2 ^ bits := by
        have : 2 ^ (bits + 1) = 2 * 2 ^ bits := by ring
        omega
      have hsq : (rdown (x * x) P : ℝ) ≤ y * y :=
        (by exact_mod_cast rdown_le (x * x) P : (rdown (x * x) P : ℝ) ≤ (x * x : ℚ)).trans (by
          push_cast; exact mul_le_mul hxy hxy hx0R hy0)
      have hih := powLoGo_le P bits (rdown (x * x) P) (y * y) ((e + 1) / 2)
        (rdown_nonneg (mul_nonneg hx0 hx0) P) hsq he2
      have hpow_eq : (y * y) ^ ((e + 1) / 2) = y ^ (2 * ((e + 1) / 2)) := by
        rw [← sq, ← pow_mul]
      rw [hpow_eq] at hih
      simp only [powLoGo]
      split_ifs with hmod
      · have heq : 2 * ((e + 1) / 2) = e + 1 := by omega
        rwa [heq] at hih
      · have heq : e + 1 = 2 * ((e + 1) / 2) + 1 := by omega
        have hr : (y ^ (e + 1) : ℝ) = y * y ^ (2 * ((e + 1) / 2)) := by
          conv_lhs => rw [heq, pow_succ']
        have hnn : (0 : ℝ) ≤ (powLoGo P bits (rdown (x * x) P) ((e + 1) / 2) : ℝ) := by
          exact_mod_cast powLoGo_nonneg P bits (rdown (x * x) P) ((e + 1) / 2)
            (rdown_nonneg (mul_nonneg hx0 hx0) P)
        rw [hr]
        calc (rdown (x * powLoGo P bits (rdown (x * x) P) ((e + 1) / 2)) P : ℝ)
            ≤ ((x * powLoGo P bits (rdown (x * x) P) ((e + 1) / 2) : ℚ) : ℝ) := by
              exact_mod_cast rdown_le _ P
          _ = (x : ℝ) * (powLoGo P bits (rdown (x * x) P) ((e + 1) / 2) : ℝ) := by push_cast; rfl
          _ ≤ y * y ^ (2 * ((e + 1) / 2)) := mul_le_mul hxy hih hnn hy0

theorem powLoQ_le (P : ℕ) {x : ℚ} {y : ℝ} {e : ℕ} (hx0 : 0 ≤ x) (hxy : (x : ℝ) ≤ y) (he : e < 2 ^ 32) :
    (powLoQ P x e : ℝ) ≤ y ^ e :=
  powLoGo_le P 32 x y e hx0 hxy he

/-- `log(1 + u) ≤ u - u^2 / 2 + u^3 / 3` for all `u ≥ 0`. -/
theorem log_one_add_le_cubic {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  have hd : ∀ y ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun z => z - z ^ 2 / 2 + z ^ 3 / 3 - Real.log (1 + z))
        (y ^ 3 / (1 + y)) y := fun y hy => by
    have hy1 : (1 + y : ℝ) ≠ 0 := by linarith [Set.mem_Ici.1 hy]
    have h1 : HasDerivAt (fun z : ℝ => z - z ^ 2 / 2) (1 - y) y := by
      have hsq : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y := by
        convert (hasDerivAt_pow 2 y).div_const 2 using 1; ring
      exact (hasDerivAt_id' y).sub hsq
    have h2 : HasDerivAt (fun z : ℝ => z ^ 3 / 3) (y ^ 2) y := by
      convert (hasDerivAt_pow 3 y).div_const 3 using 1; ring
    have h3 : HasDerivAt (fun z : ℝ => Real.log (1 + z)) (1 / (1 + y)) y := by
      have hlin : HasDerivAt (fun z : ℝ => 1 + z) 1 y := (hasDerivAt_id' y).const_add 1
      simpa [one_div] using hlin.log hy1
    convert (h1.add h2).sub h3 using 1
    field_simp [hy1]; ring
  have hmon : MonotoneOn (fun z => z - z ^ 2 / 2 + z ^ 3 / 3 - Real.log (1 + z)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (Set.mem_Ici.2 (le_of_lt (by rwa [interior_Ici] at hy)))).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        have hy' : 0 < y := by rwa [interior_Ici] at hy
        rw [(hd y (Set.mem_Ici.2 hy'.le)).deriv]
        positivity)
  have h0 := hmon (Set.mem_Ici.2 le_rfl) hu hu
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero, add_zero,
    Real.log_one] at h0
  linarith

/-- Elementary inequality `exp(-a / (1 - a)) ≤ 1 - a` for `0 ≤ a < 1`. -/
theorem exp_neg_div_le_one_sub {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a < 1) :
    Real.exp (-a / (1 - a)) ≤ 1 - a := by
  have h1a : 0 < 1 - a := sub_pos.2 ha1
  have h1 := Real.add_one_le_exp (a / (1 - a))
  have h2 : 1 / (1 - a) ≤ Real.exp (a / (1 - a)) := by
    have heq : a / (1 - a) + 1 = 1 / (1 - a) := by field_simp [h1a.ne']; ring
    linarith
  rw [neg_div, Real.exp_neg]
  calc (Real.exp (a / (1 - a)))⁻¹ ≤ (1 / (1 - a))⁻¹ :=
        inv_anti₀ (div_pos one_pos h1a) h2
    _ = 1 - a := by simp

/-- If `0 ≤ c`, `0 < uLo ≤ u`, and `(1 - uLo) * exp(uLo * c) ≤ 1`, then `1 - u ≤ exp(-u * c)`. -/
theorem one_sub_le_exp_of_le {c uLo u : ℝ} (_hc : 0 ≤ c) (huLo : 0 < uLo) (hle : uLo ≤ u)
    (hcheck : (1 - uLo) * Real.exp (uLo * c) ≤ 1) :
    1 - u ≤ Real.exp (-u * c) := by
  have hu : 0 < u := lt_of_lt_of_le huLo hle
  have hbase : 1 - uLo ≤ Real.exp (-uLo * c) := by
    rw [neg_mul, Real.exp_neg, ← one_div]
    exact (le_div_iff₀ (Real.exp_pos _)).2 hcheck
  set lam : ℝ := uLo / u with hlam
  have hlam_pos : 0 < lam := div_pos huLo hu
  have hlam_le1 : lam ≤ 1 := (div_le_one hu).2 hle
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-u * c))
    (sub_nonneg.2 hlam_le1) hlam_pos.le (sub_add_cancel 1 lam)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hlu : lam * (-u * c) = -uLo * c := by rw [hlam]; field_simp [hu.ne']
  rw [hlu] at hconv
  have hlin : 1 - uLo = (1 - lam) + lam * (1 - u) := by
    rw [hlam]; field_simp [hu.ne']; ring
  have h1 : lam * (1 - u) ≤ lam * Real.exp (-u * c) := by linarith
  exact le_of_mul_le_mul_left h1 hlam_pos

/-- Average of an antitone sequence is antitone: `1 ≤ n₁ ≤ n₂ → (∑_{i < n₂} f i) / n₂ ≤ (∑_{i < n₁} f i) / n₁`. -/
theorem antitone_avg_le {f : ℕ → ℝ} {n₁ n₂ : ℕ} (hn1 : 1 ≤ n₁) (hle : n₁ ≤ n₂)
    (hf : ∀ i j, i ≤ j → j < n₂ → f j ≤ f i) :
    (∑ i ∈ Finset.range n₂, f i) / (n₂ : ℝ) ≤ (∑ i ∈ Finset.range n₁, f i) / (n₁ : ℝ) := by
  have h1pos : (0 : ℝ) < n₁ := by exact_mod_cast (by omega : 0 < n₁)
  have h2pos : (0 : ℝ) < n₂ := by exact_mod_cast (by omega : 0 < n₂)
  rw [div_le_div_iff₀ h2pos h1pos]
  rw [← Finset.sum_range_add_sum_Ico f hle, add_mul]
  have hA : (∑ i ∈ Finset.Ico n₁ n₂, f i) * (n₁ : ℝ) ≤
      ((n₂ - n₁ : ℕ) : ℝ) * (∑ i ∈ Finset.range n₁, f i) := by
    by_cases heq : n₁ = n₂
    · subst heq; simp
    · have hlt : n₁ < n₂ := lt_of_le_of_ne hle heq
      have h1 : ∑ i ∈ Finset.Ico n₁ n₂, f i ≤ ((n₂ - n₁ : ℕ) : ℝ) * f n₁ := by
        calc ∑ i ∈ Finset.Ico n₁ n₂, f i
            ≤ ∑ _i ∈ Finset.Ico n₁ n₂, f n₁ :=
              Finset.sum_le_sum fun i hi => hf n₁ i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2
          _ = ((n₂ - n₁ : ℕ) : ℝ) * f n₁ := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      have h2 : (n₁ : ℝ) * f n₁ ≤ ∑ i ∈ Finset.range n₁, f i := by
        calc (n₁ : ℝ) * f n₁
            = ∑ _i ∈ Finset.range n₁, f n₁ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ ∑ i ∈ Finset.range n₁, f i :=
              Finset.sum_le_sum fun i hi => hf i n₁ (Nat.le_of_lt (Finset.mem_range.1 hi)) hlt
      calc (∑ i ∈ Finset.Ico n₁ n₂, f i) * (n₁ : ℝ)
          ≤ (((n₂ - n₁ : ℕ) : ℝ) * f n₁) * (n₁ : ℝ) := mul_le_mul_of_nonneg_right h1 h1pos.le
        _ = ((n₂ - n₁ : ℕ) : ℝ) * ((n₁ : ℝ) * f n₁) := by ring
        _ ≤ ((n₂ - n₁ : ℕ) : ℝ) * (∑ i ∈ Finset.range n₁, f i) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hcast : ((n₂ - n₁ : ℕ) : ℝ) + (n₁ : ℝ) = (n₂ : ℝ) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hle]
  calc (∑ i ∈ Finset.range n₁, f i) * (n₁ : ℝ) + (∑ i ∈ Finset.Ico n₁ n₂, f i) * (n₁ : ℝ)
      ≤ (∑ i ∈ Finset.range n₁, f i) * (n₁ : ℝ) + ((n₂ - n₁ : ℕ) : ℝ) * (∑ i ∈ Finset.range n₁, f i) :=
        add_le_add le_rfl hA
    _ = (∑ i ∈ Finset.range n₁, f i) * (((n₂ - n₁ : ℕ) : ℝ) + (n₁ : ℝ)) := by ring
    _ = (∑ i ∈ Finset.range n₁, f i) * (n₂ : ℝ) := by rw [hcast]

/-- `(1 - (1 - a)^n) / n` is antitone in `n ≥ 1` for `0 ≤ a ≤ 1`. -/
theorem one_sub_pow_div_anti {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {n₁ n₂ : ℕ}
    (hn1 : 1 ≤ n₁) (hle : n₁ ≤ n₂) :
    (1 - (1 - a) ^ n₂) / (n₂ : ℝ) ≤ (1 - (1 - a) ^ n₁) / (n₁ : ℝ) := by
  have htel : ∀ n : ℕ, 1 - (1 - a) ^ n = ∑ i ∈ Finset.range n, a * (1 - a) ^ i := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, ← ih, pow_succ]; ring
  rw [htel n₁, htel n₂]
  refine antitone_avg_le hn1 hle fun i j hij _ => ?_
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sub_nonneg.2 ha1) (by linarith) hij) ha0

/-- `(1 - budget 0 x) / x` is antitone in `x ≥ 1` for `x < spaceReal`. -/
theorem one_sub_budget_div_anti [Params] {x₁ x₂ : ℕ} (hx1 : 1 ≤ x₁) (hle : x₁ ≤ x₂)
    (hx2 : (x₂ : ℝ) < spaceReal) :
    (1 - (budget 0 x₂).toReal) / (x₂ : ℝ) ≤ (1 - (budget 0 x₁).toReal) / (x₁ : ℝ) := by
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hsp1 : (1 : ℝ) < spaceReal := by
    have : (1 : ℝ) ≤ x₂ := by exact_mod_cast (hx1.trans hle)
    linarith
  have h1s : (0 : ℝ) ≤ 1 - 1 / spaceReal := by rw [sub_nonneg, div_le_one hsp]; exact hsp1.le
  let g : ℕ → ℝ := fun r => (spaceReal - (r : ℝ)) / spaceReal * (1 - 1 / spaceReal) ^ r
  have hg_eq : ∀ x : ℕ, (x : ℝ) < spaceReal → (budget 0 x).toReal = g x := fun x hx => by
    unfold budget
    rw [ENNReal.toReal_ofReal (by
      rw [Nat.cast_zero, sub_zero]
      exact mul_nonneg (div_nonneg (by linarith) hsp.le) (pow_nonneg h1s x))]
    simp [g]
  have htel : ∀ n : ℕ, 1 - g n = ∑ r ∈ Finset.range n, (g r - g (r + 1)) := fun n => by
    have h := Finset.sum_range_sub' g n
    have hg0 : g 0 = 1 := by simp [g, hsp.ne']
    rw [hg0] at h; exact h.symm
  have hdiff : ∀ r : ℕ, g r - g (r + 1) = (1 - 1 / spaceReal) ^ r * (2 / spaceReal - ((r : ℝ) + 1) / spaceReal ^ 2) := fun r => by
    simp only [g, pow_succ, Nat.cast_add, Nat.cast_one]
    field_simp [hsp.ne']; ring
  rw [hg_eq x₁ (lt_of_le_of_lt (by exact_mod_cast hle) hx2), hg_eq x₂ hx2, htel x₁, htel x₂]
  refine antitone_avg_le hx1 hle fun i j hij hj => ?_
  rw [hdiff i, hdiff j]
  have hjR : ((j : ℝ) + 1) ≤ spaceReal := by
    have h1 : ((j + 1 : ℕ) : ℝ) ≤ (x₂ : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ x₂)
    push_cast at h1; linarith
  have hfac2_nn : 0 ≤ 2 / spaceReal - ((j : ℝ) + 1) / spaceReal ^ 2 := by
    have hle1 : ((j : ℝ) + 1) / spaceReal ^ 2 ≤ 1 / spaceReal := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hsp) hsp]
      have : ((j : ℝ) + 1) * spaceReal ≤ spaceReal * spaceReal := mul_le_mul_of_nonneg_right hjR hsp.le
      nlinarith
    have h2 : 2 / spaceReal = 1 / spaceReal + 1 / spaceReal := by ring
    have hpos1 : 0 ≤ 1 / spaceReal := by positivity
    linarith
  have hfac2_le : 2 / spaceReal - ((j : ℝ) + 1) / spaceReal ^ 2 ≤ 2 / spaceReal - ((i : ℝ) + 1) / spaceReal ^ 2 := by
    have hijR : (i : ℝ) ≤ j := by exact_mod_cast hij
    have : ((i : ℝ) + 1) / spaceReal ^ 2 ≤ ((j : ℝ) + 1) / spaceReal ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  exact mul_le_mul (pow_le_pow_of_le_one h1s (by linarith [div_pos one_pos hsp]) hij) hfac2_le hfac2_nn (pow_nonneg h1s i)

/-- Exact floor lower bound `p1LoQ forsHeight n ≤ Ψ1R n`. -/
theorem p1LoQ_le [Params] (n : ℕ) : (p1LoQ forsHeight n : ℝ) ≤ Ψ1R n := by
  rw [Ψ1R_frac, p1LoQ]
  push_cast
  have hden : (0 : ℝ) < ((2 : ℝ) ^ forsHeight) ^ n := by positivity
  rw [div_le_div_iff₀ (by positivity) hden]
  have hdiv : (2 ^ 64 * ((2 ^ forsHeight) ^ n - (2 ^ forsHeight - 1) ^ n) / (2 ^ forsHeight) ^ n) *
      (2 ^ forsHeight) ^ n ≤ 2 ^ 64 * ((2 ^ forsHeight) ^ n - (2 ^ forsHeight - 1) ^ n) :=
    Nat.div_mul_le_self _ _
  have hdivR : (((2 ^ 64 * ((2 ^ forsHeight) ^ n - (2 ^ forsHeight - 1) ^ n) / (2 ^ forsHeight) ^ n : ℕ) : ℝ)) *
      (((2 ^ forsHeight) ^ n : ℕ) : ℝ) ≤
      (2 : ℝ) ^ 64 * ((((2 ^ forsHeight) ^ n - (2 ^ forsHeight - 1) ^ n : ℕ) : ℝ)) := by
    exact_mod_cast hdiv
  push_cast at hdivR
  linarith

theorem p1LoQ_nonneg (a n : ℕ) : 0 ≤ p1LoQ a n := by unfold p1LoQ; positivity

theorem chooseFast_eq_choose (n k : ℕ) : chooseFast n k = n.choose k := by
  rw [chooseFast, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]

theorem p1HiQ_nonneg (a n : ℕ) : 0 ≤ p1HiQ a n := by unfold p1HiQ; positivity

theorem p2HiQ_nonneg (a n : ℕ) : 0 ≤ p2HiQ a n := by unfold p2HiQ; positivity

theorem p1HiQ_eq (a n : ℕ) (hn : n ≤ 255) : p1HiQ a n = (P1tab a).getD n 0 := by
  unfold p1HiQ P1tab P1L
  simp [List.getD_eq_getElem?_getD, show n < 256 by omega]

theorem p2HiQ_eq (a n : ℕ) (hn : n ≤ 255) : p2HiQ a n = (P2tab a).getD n 0 := by
  unfold p2HiQ P2tab P2L
  simp [List.getD_eq_getElem?_getD, show n < 256 by omega]

theorem P1tab_nonneg (a n : ℕ) : 0 ≤ (P1tab a).getD n 0 := by
  unfold P1tab P1L
  by_cases h : n < 256
  · simp [List.getD_eq_getElem?_getD, h]; positivity
  · simp [List.getD_eq_getElem?_getD, Nat.not_lt.1 h]

theorem P2tab_nonneg (a n : ℕ) : 0 ≤ (P2tab a).getD n 0 := by
  unfold P2tab P2L
  by_cases h : n < 256
  · simp [List.getD_eq_getElem?_getD, h]; positivity
  · simp [List.getD_eq_getElem?_getD, Nat.not_lt.1 h]

theorem varMark_ne_top [Params] (var : ℕ) (Xs : Multiset (FTree → FLeaf)) : varMark var Xs ≠ ⊤ := by
  unfold varMark
  refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_
  split_ifs
  · exact ne_top_of_le_ne_top ENNReal.one_ne_top (yM_le_one Xs)
  · exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (yNU_le Xs)
  · unfold yZ
    exact ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.one_ne_top (yM_le_one Xs),
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (yNU_le Xs)⟩

theorem sum_varMark_eq [Params] (hHD : totalHeight ≤ digestBits) (var : ℕ) (d : Multiset View) :
    ∑ l : Idx, varMark var (marksAt l d) =
      ((2 ^ digestBits : ℕ) : ℝ≥0∞) *
        (if var = 0 then price d else if var = 1 then priceNear d else price d + priceNear d) := by
  have hκ_eq : κE = ((2 ^ totalHeight : ℕ) : ℝ≥0∞)⁻¹ := by
    unfold κE landing
    rw [Fintype.card_fin, ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    congr 1; norm_cast; rw [← pow_add, Nat.sub_add_cancel Params.subtreeHeight_le]
  have hsc : ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) = ((2 ^ digestBits : ℕ) : ℝ≥0∞) * κE := by
    rw [hκ_eq]
    have h0 : ((2 ^ totalHeight : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
    have hnt : ((2 ^ totalHeight : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [← ENNReal.mul_left_inj h0 hnt, mul_assoc, ENNReal.inv_mul_cancel h0 hnt, mul_one]
    norm_cast; rw [← pow_add, Nat.sub_add_cancel hHD]
  have hκ : landing * ((Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞))⁻¹ = κE := rfl
  unfold varMark; simp_rw [hsc]
  split_ifs with h0 h1
  · rw [price_decomp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hκ]; ring
  · unfold priceNear; rw [priceNearU_decomp, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  · unfold priceNear yZ
    rw [price_decomp, priceNearU_decomp, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hκ]; ring

theorem avgN_varMark_le [Params] (var n : ℕ) (hn : n ≤ 255) :
    avgN (varMark var) n 0 ≤ ENNReal.ofReal (varM1Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) := by
  unfold varMark varM1Hi
  rw [avgN_const_mul]
  have h1 : Ψ1R n ≤ (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) := Ψ1R_le_tab n hn
  have h1nn : 0 ≤ Ψ1R n := (by exact_mod_cast p1LoQ_nonneg forsHeight n : (0 : ℝ) ≤ p1LoQ forsHeight n).trans (p1LoQ_le n)
  split_ifs with h0 h1'
  · rw [avgN_yM, ← ENNReal.ofReal_pow h1nn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * Ψ1R n ^ forsTrees
        ≤ (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) ^ forsTrees * (2 : ℝ) ^ (digestBits - totalHeight) := by
          rw [mul_comm]; push_cast
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1nn h1 _) (by positivity)
      _ = ((((P1tab forsHeight).getD n 0) ^ forsTrees * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by push_cast; rfl
      _ ≤ (yM1Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by unfold yM1Hi; rw [p1HiQ_eq _ _ hn]; exact_mod_cast le_rup _ 64
  · rw [avgN_yNU, Finset.sum_const, Finset.card_univ, card_ftree, nsmul_eq_mul,
      ← ENNReal.ofReal_pow h1nn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * ((forsTrees : ℝ) * Ψ1R n ^ (forsTrees - 1))
        ≤ (forsTrees : ℝ) * (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) ^ (forsTrees - 1) * (2 : ℝ) ^ (digestBits - totalHeight) := by
          push_cast
          have := pow_le_pow_left₀ h1nn h1 (forsTrees - 1)
          nlinarith [show (0 : ℝ) ≤ (forsTrees : ℝ) * (2 : ℝ) ^ (digestBits - totalHeight) by positivity]
      _ = (((forsTrees : ℚ) * ((P1tab forsHeight).getD n 0) ^ (forsTrees - 1) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by push_cast; rfl
      _ ≤ (yN1Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by unfold yN1Hi; rw [p1HiQ_eq _ _ hn]; exact_mod_cast le_rup _ 64
  · rw [avgN_yZ, mul_add, ← ENNReal.ofReal_pow h1nn, ← ENNReal.ofReal_pow h1nn,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold yZ1Hi; push_cast
    have hM : ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * Ψ1R n ^ forsTrees ≤
        (yM1Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by
      calc ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * Ψ1R n ^ forsTrees
          ≤ (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) ^ forsTrees * (2 : ℝ) ^ (digestBits - totalHeight) := by
            rw [mul_comm]; push_cast
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h1nn h1 _) (by positivity)
        _ = ((((P1tab forsHeight).getD n 0) ^ forsTrees * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by push_cast; rfl
        _ ≤ _ := by unfold yM1Hi; rw [p1HiQ_eq _ _ hn]; exact_mod_cast le_rup _ 64
    have hN : ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * ((forsTrees : ℝ) * Ψ1R n ^ (forsTrees - 1)) ≤
        (yN1Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by
      calc ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * ((forsTrees : ℝ) * Ψ1R n ^ (forsTrees - 1))
          ≤ (forsTrees : ℝ) * (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) ^ (forsTrees - 1) * (2 : ℝ) ^ (digestBits - totalHeight) := by
            push_cast
            have := pow_le_pow_left₀ h1nn h1 (forsTrees - 1)
            nlinarith [show (0 : ℝ) ≤ (forsTrees : ℝ) * (2 : ℝ) ^ (digestBits - totalHeight) by positivity]
        _ = (((forsTrees : ℚ) * ((P1tab forsHeight).getD n 0) ^ (forsTrees - 1) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by push_cast; rfl
        _ ≤ _ := by unfold yN1Hi; rw [p1HiQ_eq _ _ hn]; exact_mod_cast le_rup _ 64
    push_cast at hM hN ⊢; linarith

theorem varM1Lo_le_avgN [Params] (var n : ℕ) :
    ENNReal.ofReal (varM1Lo digestBits totalHeight forsTrees forsHeight var n : ℝ) ≤ avgN (varMark var) n 0 := by
  unfold varMark varM1Lo
  rw [avgN_const_mul]
  have h1 : (p1LoQ forsHeight n : ℝ) ≤ Ψ1R n := p1LoQ_le n
  have h0nn : (0 : ℝ) ≤ p1LoQ forsHeight n := by exact_mod_cast p1LoQ_nonneg forsHeight n
  have h1nn : 0 ≤ Ψ1R n := h0nn.trans h1
  split_ifs with h0 h1'
  · rw [avgN_yM, ← ENNReal.ofReal_pow h1nn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (yM1Lo digestBits totalHeight forsTrees forsHeight n : ℝ)
        ≤ (((p1LoQ forsHeight n) ^ forsTrees * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by
          unfold yM1Lo; exact_mod_cast rdown_le _ 64
      _ = (p1LoQ forsHeight n : ℝ) ^ forsTrees * ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * Ψ1R n ^ forsTrees := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0nn h1 _) (Nat.cast_nonneg _)
  · rw [avgN_yNU, Finset.sum_const, Finset.card_univ, card_ftree, nsmul_eq_mul,
      ← ENNReal.ofReal_pow h1nn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (yN1Lo digestBits totalHeight forsTrees forsHeight n : ℝ)
        ≤ (((forsTrees : ℚ) * (p1LoQ forsHeight n) ^ (forsTrees - 1) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by
          unfold yN1Lo; exact_mod_cast rdown_le _ 64
      _ = ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * ((forsTrees : ℝ) * (p1LoQ forsHeight n : ℝ) ^ (forsTrees - 1)) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0nn h1 _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · rw [avgN_yZ, mul_add, ← ENNReal.ofReal_pow h1nn, ← ENNReal.ofReal_pow h1nn,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold yZ1Lo; push_cast
    have hM : (yM1Lo digestBits totalHeight forsTrees forsHeight n : ℝ) ≤
        ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * Ψ1R n ^ forsTrees := by
      calc (yM1Lo digestBits totalHeight forsTrees forsHeight n : ℝ)
          ≤ (((p1LoQ forsHeight n) ^ forsTrees * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by
            unfold yM1Lo; exact_mod_cast rdown_le _ 64
        _ = (p1LoQ forsHeight n : ℝ) ^ forsTrees * ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0nn h1 _) (Nat.cast_nonneg _)
    have hN : (yN1Lo digestBits totalHeight forsTrees forsHeight n : ℝ) ≤
        ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * ((forsTrees : ℝ) * Ψ1R n ^ (forsTrees - 1)) := by
      calc (yN1Lo digestBits totalHeight forsTrees forsHeight n : ℝ)
          ≤ (((forsTrees : ℚ) * (p1LoQ forsHeight n) ^ (forsTrees - 1) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by
            unfold yN1Lo; exact_mod_cast rdown_le _ 64
        _ = ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * ((forsTrees : ℝ) * (p1LoQ forsHeight n : ℝ) ^ (forsTrees - 1)) := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0nn h1 _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    push_cast at hM hN ⊢; linarith

theorem avgN_varMark_sq_le [Params] (hk2 : 2 ≤ forsTrees) (var n : ℕ) (hn : n ≤ 255) :
    avgN (fun Ms => varMark var Ms ^ 2) n 0 ≤
      ENNReal.ofReal (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) := by
  have h1 : Ψ1R n ≤ (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) := Ψ1R_le_tab n hn
  have h2 : Ψ2R n ≤ (((P2tab forsHeight).getD n 0 : ℚ) : ℝ) := Ψ2R_le_tab n hn
  have h1nn : 0 ≤ Ψ1R n := (by exact_mod_cast p1LoQ_nonneg forsHeight n : (0 : ℝ) ≤ p1LoQ forsHeight n).trans (p1LoQ_le n)
  have h2nn : 0 ≤ Ψ2R n := by
    have hpos : (0 : ℝ) < leavesR := leavesR_pos
    rw [Ψ2R_eq]
    by_cases ha : forsHeight = 0
    · have hL1 : leavesR = 1 := by unfold leavesR; simp [ha]
      rw [hL1]; simp only [div_one, sub_self, mul_zero, add_zero]
      cases n with
      | zero => simp; norm_num
      | succ n => simp [zero_pow (Nat.succ_ne_zero n)]
    · have h2L : (2 : ℝ) ≤ leavesR := by
        unfold leavesR
        have : 2 ≤ 2 ^ forsHeight := Nat.le_self_pow ha 2
        exact_mod_cast this
      have h02 : 0 ≤ 1 - 2 / leavesR := by rw [sub_nonneg, div_le_one hpos]; exact h2L
      have hconv := (convexOn_pow n).2 (Set.mem_Ici.2 (by linarith : (0 : ℝ) ≤ 1))
        (Set.mem_Ici.2 h02) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul, one_pow] at hconv
      have hmid : 1 / 2 * 1 + 1 / 2 * (1 - 2 / leavesR) = 1 - 1 / leavesR := by ring
      rw [hmid] at hconv
      have hsub : 0 ≤ 1 - 2 * (1 - 1 / leavesR) ^ n + (1 - 2 / leavesR) ^ n := by linarith
      have hsub2 : 0 ≤ ((1 - 1 / leavesR) ^ n - (1 - 2 / leavesR) ^ n) / leavesR :=
        div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ h02 (by linarith [div_pos one_pos hpos]) n)) hpos.le
      have hrew : ((1 - 1 / leavesR) ^ n + (leavesR - 1) * (1 - 2 / leavesR) ^ n) / leavesR =
          (1 - 2 / leavesR) ^ n + ((1 - 1 / leavesR) ^ n - (1 - 2 / leavesR) ^ n) / leavesR := by
        field_simp [hpos.ne']; ring
      rw [hrew]; linarith
  have hsc2 : (((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) ^ 2) =
      ENNReal.ofReal ((2 : ℝ) ^ (2 * (digestBits - totalHeight))) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _)]
    congr 1; push_cast; rw [← pow_mul, mul_comm]
  have hmul_sq : (fun Ms => varMark var Ms ^ 2) =
      fun Ms => ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) ^ 2 *
        (if var = 0 then yM Ms ^ 2 else if var = 1 then yNU Ms ^ 2 else yZ Ms ^ 2) := by
    funext Ms; unfold varMark; split_ifs <;> ring
  rw [hmul_sq, avgN_const_mul, hsc2]
  unfold varM2Hi
  split_ifs with h0 h1'
  · rw [avgN_yM_sq, ← ENNReal.ofReal_pow h2nn, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (2 : ℝ) ^ (2 * (digestBits - totalHeight)) * Ψ2R n ^ forsTrees
        ≤ (((P2tab forsHeight).getD n 0 : ℚ) : ℝ) ^ forsTrees * (2 : ℝ) ^ (2 * (digestBits - totalHeight)) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h2nn h2 _) (by positivity)
      _ = ((((P2tab forsHeight).getD n 0) ^ forsTrees * (2 : ℚ) ^ (2 * (digestBits - totalHeight)) : ℚ) : ℝ) := by push_cast; rfl
      _ ≤ (yM2Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by unfold yM2Hi; rw [p2HiQ_eq _ _ hn]; exact_mod_cast le_rup _ 64
  · rw [avgN_yN_sq n hk2, ← ENNReal.ofReal_pow h2nn, ← ENNReal.ofReal_pow h1nn, ← ENNReal.ofReal_pow h2nn,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (2 : ℝ) ^ (2 * (digestBits - totalHeight)) *
            ((forsTrees : ℝ) * Ψ2R n ^ (forsTrees - 1) +
              ((forsTrees * (forsTrees - 1) : ℕ) : ℝ) * Ψ1R n ^ 2 * Ψ2R n ^ (forsTrees - 2))
        ≤ (((forsTrees : ℚ) * ((P2tab forsHeight).getD n 0) ^ (forsTrees - 1) +
            ((forsTrees * (forsTrees - 1) : ℕ) : ℚ) * ((P1tab forsHeight).getD n 0) ^ 2 *
              ((P2tab forsHeight).getD n 0) ^ (forsTrees - 2)) *
            (2 : ℚ) ^ (2 * (digestBits - totalHeight)) : ℚ) := by
          push_cast; rw [mul_comm]
          refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by positivity)
          · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2nn h2 _) (Nat.cast_nonneg _)
          · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1nn h1 2) (by positivity))
              (pow_le_pow_left₀ h2nn h2 _) (pow_nonneg h2nn _) (by positivity)
      _ ≤ (yN2Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by unfold yN2Hi; rw [p1HiQ_eq _ _ hn, p2HiQ_eq _ _ hn]; exact_mod_cast le_rup _ 64
  · rw [avgN_yZ_sq n hk2]
    have hM2 : ENNReal.ofReal ((2 : ℝ) ^ (2 * (digestBits - totalHeight))) * ENNReal.ofReal (Ψ2R n) ^ forsTrees ≤
        ENNReal.ofReal (yM2Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by
      rw [← ENNReal.ofReal_pow h2nn, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (2 : ℝ) ^ (2 * (digestBits - totalHeight)) * Ψ2R n ^ forsTrees
          ≤ (((P2tab forsHeight).getD n 0) ^ forsTrees * (2 : ℚ) ^ (2 * (digestBits - totalHeight)) : ℚ) := by
            push_cast; rw [mul_comm]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h2nn h2 _) (by positivity)
        _ ≤ _ := by unfold yM2Hi; rw [p2HiQ_eq _ _ hn]; exact_mod_cast le_rup _ 64
    have hN2 : ENNReal.ofReal ((2 : ℝ) ^ (2 * (digestBits - totalHeight))) *
          ((forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1) +
            ((forsTrees * (forsTrees - 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) ^ 2 *
              ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 2)) ≤
        ENNReal.ofReal (yN2Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by
      rw [← ENNReal.ofReal_pow h2nn, ← ENNReal.ofReal_pow h1nn, ← ENNReal.ofReal_pow h2nn,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc (2 : ℝ) ^ (2 * (digestBits - totalHeight)) *
              ((forsTrees : ℝ) * Ψ2R n ^ (forsTrees - 1) +
                ((forsTrees * (forsTrees - 1) : ℕ) : ℝ) * Ψ1R n ^ 2 * Ψ2R n ^ (forsTrees - 2))
          ≤ (((forsTrees : ℚ) * ((P2tab forsHeight).getD n 0) ^ (forsTrees - 1) +
              ((forsTrees * (forsTrees - 1) : ℕ) : ℚ) * ((P1tab forsHeight).getD n 0) ^ 2 *
                ((P2tab forsHeight).getD n 0) ^ (forsTrees - 2)) *
              (2 : ℚ) ^ (2 * (digestBits - totalHeight)) : ℚ) := by
            push_cast; rw [mul_comm]
            refine mul_le_mul_of_nonneg_right (add_le_add ?_ ?_) (by positivity)
            · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2nn h2 _) (Nat.cast_nonneg _)
            · exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1nn h1 2) (by positivity))
                (pow_le_pow_left₀ h2nn h2 _) (pow_nonneg h2nn _) (by positivity)
        _ ≤ _ := by unfold yN2Hi; rw [p1HiQ_eq _ _ hn, p2HiQ_eq _ _ hn]; exact_mod_cast le_rup _ 64
    have hMN : ENNReal.ofReal ((2 : ℝ) ^ (2 * (digestBits - totalHeight))) *
          (2 * (forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1)) ≤
        ENNReal.ofReal (2 * (forsTrees : ℝ) * (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) *
          (((P2tab forsHeight).getD n 0 : ℚ) : ℝ) ^ (forsTrees - 1) * (2 : ℝ) ^ (2 * (digestBits - totalHeight))) := by
      rw [← ENNReal.ofReal_pow h2nn, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h12 : Ψ1R n * Ψ2R n ^ (forsTrees - 1) ≤
          (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) * (((P2tab forsHeight).getD n 0 : ℚ) : ℝ) ^ (forsTrees - 1) :=
        mul_le_mul h1 (pow_le_pow_left₀ h2nn h2 _) (pow_nonneg h2nn _) (by exact_mod_cast P1tab_nonneg forsHeight n)
      have hfac : 0 ≤ 2 * (forsTrees : ℝ) * (2 : ℝ) ^ (2 * (digestBits - totalHeight)) := by positivity
      nlinarith
    have hsplit : ENNReal.ofReal ((2 : ℝ) ^ (2 * (digestBits - totalHeight))) *
          (ENNReal.ofReal (Ψ2R n) ^ forsTrees +
            2 * (forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1) +
            (forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1) +
            ((forsTrees * (forsTrees - 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) ^ 2 *
              ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 2)) =
        ENNReal.ofReal ((2 : ℝ) ^ (2 * (digestBits - totalHeight))) * ENNReal.ofReal (Ψ2R n) ^ forsTrees +
          ENNReal.ofReal ((2 : ℝ) ^ (2 * (digestBits - totalHeight))) *
            (2 * (forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1)) +
          ENNReal.ofReal ((2 : ℝ) ^ (2 * (digestBits - totalHeight))) *
            ((forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 1) +
              ((forsTrees * (forsTrees - 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) ^ 2 *
                ENNReal.ofReal (Ψ2R n) ^ (forsTrees - 2)) := by ring
    rw [hsplit]
    calc _ ≤ ENNReal.ofReal (yM2Hi digestBits totalHeight forsTrees forsHeight n : ℝ) +
          ENNReal.ofReal (2 * (forsTrees : ℝ) * (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) *
            (((P2tab forsHeight).getD n 0 : ℚ) : ℝ) ^ (forsTrees - 1) * (2 : ℝ) ^ (2 * (digestBits - totalHeight))) +
          ENNReal.ofReal (yN2Hi digestBits totalHeight forsTrees forsHeight n : ℝ) :=
        add_le_add (add_le_add hM2 hMN) hN2
      _ ≤ ENNReal.ofReal (yZ2Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by
        have hM2_nn : (0 : ℝ) ≤ (yM2Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by
          unfold yM2Hi; rw [p2HiQ_eq _ _ hn]
          have h00 : (0 : ℚ) ≤ ((P2tab forsHeight).getD n 0) ^ forsTrees * (2 : ℚ) ^ (2 * (digestBits - totalHeight)) :=
            mul_nonneg (pow_nonneg (P2tab_nonneg forsHeight n) _) (by positivity)
          exact_mod_cast h00.trans (le_rup _ 64)
        have hN2_nn : (0 : ℝ) ≤ (yN2Hi digestBits totalHeight forsTrees forsHeight n : ℝ) := by
          unfold yN2Hi; rw [p1HiQ_eq _ _ hn, p2HiQ_eq _ _ hn]
          have h00 : (0 : ℚ) ≤ ((forsTrees : ℚ) * ((P2tab forsHeight).getD n 0) ^ (forsTrees - 1) +
              ((forsTrees * (forsTrees - 1) : ℕ) : ℚ) * ((P1tab forsHeight).getD n 0) ^ 2 *
                ((P2tab forsHeight).getD n 0) ^ (forsTrees - 2)) * (2 : ℚ) ^ (2 * (digestBits - totalHeight)) :=
            mul_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (P2tab_nonneg forsHeight n) _))
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (pow_nonneg (P2tab_nonneg forsHeight n) _)))
              (by positivity)
          exact_mod_cast h00.trans (le_rup _ 64)
        have hMN_nn : 0 ≤ 2 * (forsTrees : ℝ) * (((P1tab forsHeight).getD n 0 : ℚ) : ℝ) *
            (((P2tab forsHeight).getD n 0 : ℚ) : ℝ) ^ (forsTrees - 1) * (2 : ℝ) ^ (2 * (digestBits - totalHeight)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
            (by exact_mod_cast P1tab_nonneg forsHeight n))
            (pow_nonneg (by exact_mod_cast P2tab_nonneg forsHeight n) _)) (by positivity)
        rw [← ENNReal.ofReal_add hM2_nn hMN_nn, ← ENNReal.ofReal_add (add_nonneg hM2_nn hMN_nn) hN2_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        unfold yZ2Hi; rw [p1HiQ_eq _ _ hn, p2HiQ_eq _ _ hn]
        have hq := le_rup (yM2Hi digestBits totalHeight forsTrees forsHeight n +
          2 * (forsTrees : ℚ) * ((P1tab forsHeight).getD n 0) * ((P2tab forsHeight).getD n 0) ^ (forsTrees - 1) *
            (2 : ℚ) ^ (2 * (digestBits - totalHeight)) +
          yN2Hi digestBits totalHeight forsTrees forsHeight n) 64
        have hR : ((yM2Hi digestBits totalHeight forsTrees forsHeight n +
          2 * (forsTrees : ℚ) * ((P1tab forsHeight).getD n 0) * ((P2tab forsHeight).getD n 0) ^ (forsTrees - 1) *
            (2 : ℚ) ^ (2 * (digestBits - totalHeight)) +
          yN2Hi digestBits totalHeight forsTrees forsHeight n : ℚ) : ℝ) ≤
          (rup (yM2Hi digestBits totalHeight forsTrees forsHeight n +
            2 * (forsTrees : ℚ) * ((P1tab forsHeight).getD n 0) * ((P2tab forsHeight).getD n 0) ^ (forsTrees - 1) *
              (2 : ℚ) ^ (2 * (digestBits - totalHeight)) +
            yN2Hi digestBits totalHeight forsTrees forsHeight n) 64 : ℝ) := by exact_mod_cast hq
        push_cast at hR; exact hR

theorem varMark_toReal_le_varMax [Params] (var : ℕ) (Ms : Multiset (FTree → FLeaf)) :
    (varMark var Ms).toReal ≤ (varMax digestBits totalHeight forsTrees forsHeight var Ms.card : ℝ) := by
  unfold varMark varMax
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast]
  have hL : leavesR = (2 : ℝ) ^ forsHeight := rfl
  split_ifs with h0 h1
  · calc ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * (yM Ms).toReal
        ≤ (((Ms.card : ℚ) / 2 ^ forsHeight) ^ forsTrees * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) := by
          push_cast; rw [mul_comm, ← hL]
          exact mul_le_mul_of_nonneg_right (yM_toReal_le_card Ms) (by positivity)
      _ ≤ (yMMax digestBits totalHeight forsTrees forsHeight Ms.card : ℝ) := by unfold yMMax; exact_mod_cast le_rup _ 64
  · calc ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * (yNU Ms).toReal
        ≤ ((forsTrees : ℚ) * ((Ms.card : ℚ) / 2 ^ forsHeight) ^ (forsTrees - 1) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) := by
          push_cast; rw [mul_comm, ← hL]
          exact mul_le_mul_of_nonneg_right (yN_toReal_le_card Ms) (by positivity)
      _ ≤ (yNMax digestBits totalHeight forsTrees forsHeight Ms.card : ℝ) := by unfold yNMax; exact_mod_cast le_rup _ 64
  · unfold yZMax; push_cast
    have hM : ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * (yM Ms).toReal ≤
        (yMMax digestBits totalHeight forsTrees forsHeight Ms.card : ℝ) := by
      calc ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * (yM Ms).toReal
          ≤ (((Ms.card : ℚ) / 2 ^ forsHeight) ^ forsTrees * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) := by
            push_cast; rw [mul_comm, ← hL]
            exact mul_le_mul_of_nonneg_right (yM_toReal_le_card Ms) (by positivity)
        _ ≤ _ := by unfold yMMax; exact_mod_cast le_rup _ 64
    have hN : ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * (yNU Ms).toReal ≤
        (yNMax digestBits totalHeight forsTrees forsHeight Ms.card : ℝ) := by
      calc ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ) * (yNU Ms).toReal
          ≤ ((forsTrees : ℚ) * ((Ms.card : ℚ) / 2 ^ forsHeight) ^ (forsTrees - 1) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) := by
            push_cast; rw [mul_comm, ← hL]
            exact mul_le_mul_of_nonneg_right (yN_toReal_le_card Ms) (by positivity)
        _ ≤ _ := by unfold yNMax; exact_mod_cast le_rup _ 64
    have hZ := yZ_toReal_le_card Ms
    unfold yZ at hZ ⊢
    rw [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (yM_le_one Ms))
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (yNU_le Ms)), mul_add]
    push_cast at hM hN ⊢; linarith

theorem varMark_zero_eq [Params] (hk2 : 2 ≤ forsTrees) (var : ℕ) :
    varMark var (0 : Multiset (FTree → FLeaf)) = 0 := by
  unfold varMark
  have hM0 : yM (0 : Multiset (FTree → FLeaf)) = 0 := by
    have h := yM_toReal_le_card (0 : Multiset (FTree → FLeaf))
    simp only [Multiset.card_zero, Nat.cast_zero, zero_div, zero_pow Params.forsTrees_pos.ne'] at h
    have hnt : yM (0 : Multiset (FTree → FLeaf)) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (yM_le_one _)
    rw [← ENNReal.ofReal_toReal hnt, ENNReal.ofReal_eq_zero]; exact h
  have hN0 : yNU (0 : Multiset (FTree → FLeaf)) = 0 := by
    have hk1 : forsTrees - 1 ≠ 0 := by omega
    have h := yN_toReal_le_card (0 : Multiset (FTree → FLeaf))
    simp only [Multiset.card_zero, Nat.cast_zero, zero_div, zero_pow hk1, mul_zero] at h
    have hnt : yNU (0 : Multiset (FTree → FLeaf)) ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (yNU_le _)
    rw [← ENNReal.ofReal_toReal hnt, ENNReal.ofReal_eq_zero]; exact h
  split_ifs
  · rw [hM0, mul_zero]
  · rw [hN0, mul_zero]
  · unfold yZ; rw [hM0, hN0, add_zero, mul_zero]

theorem varMax_pos [Params] (var n : ℕ) (hn : 1 ≤ n) :
    0 < (varMax digestBits totalHeight forsTrees forsHeight var n : ℝ) := by
  have hM : (0 : ℚ) < yMMax digestBits totalHeight forsTrees forsHeight n := by
    unfold yMMax
    have hpos : (0 : ℚ) < ((n : ℚ) / 2 ^ forsHeight) ^ forsTrees * (2 : ℚ) ^ (digestBits - totalHeight) := by
      have hn' : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
      positivity
    exact hpos.trans_le (le_rup _ 64)
  have hN : (0 : ℚ) < yNMax digestBits totalHeight forsTrees forsHeight n := by
    unfold yNMax
    have hpos : (0 : ℚ) < (forsTrees : ℚ) * ((n : ℚ) / 2 ^ forsHeight) ^ (forsTrees - 1) *
        (2 : ℚ) ^ (digestBits - totalHeight) := by
      have hn' : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
      have hk' : (0 : ℚ) < forsTrees := by exact_mod_cast Params.forsTrees_pos
      positivity
    exact hpos.trans_le (le_rup _ 64)
  unfold varMax
  split_ifs
  · exact_mod_cast hM
  · exact_mod_cast hN
  · unfold yZMax; push_cast; linarith [show (0 : ℝ) < yMMax digestBits totalHeight forsTrees forsHeight n by exact_mod_cast hM,
      show (0 : ℝ) < yNMax digestBits totalHeight forsTrees forsHeight n by exact_mod_cast hN]

theorem lawY_le_zero (k n w v : ℕ) (hwk : w ≤ k) (hvw : v ≤ w) :
    lawY k n w v ≤ lawY k n 0 0 := by
  unfold lawY
  simp only [Nat.sub_zero, pow_zero, mul_one]
  calc n ^ (k - w) * (n - 1) ^ (w - v) * (n - 2) ^ v
      ≤ n ^ (k - w) * n ^ (w - v) * n ^ v := by
        gcongr <;> omega
    _ = n ^ (k - w + (w - v) + v) := by rw [← pow_add, ← pow_add]
    _ = n ^ k := by congr 1; omega

theorem list_sum_range_eq_finset {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Finset.sum_range_succ, ih]

theorem list_all_range_iff {p : ℕ → Bool} {n : ℕ} :
    (List.range n).all p = true ↔ ∀ i < n, p i = true := by
  simp [List.all_eq_true, List.mem_range]

theorem list_sum_getD_eq_finset {α : Type*} [AddCommMonoid α] (l : List α) :
    l.sum = ∑ i ∈ Finset.range l.length, l.getD i 0 := by
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', ih]
      simp [add_comm]

theorem list_map_zip_eq_finset {α β M : Type*} [AddCommMonoid M] (l1 : List α) (l2 : List β)
    (hlen : l1.length = l2.length) (a0 : α) (b0 : β) (f : α → β → M) :
    ((l1.zip l2).map fun p => f p.1 p.2).sum =
      ∑ i ∈ Finset.range l1.length, f (l1.getD i a0) (l2.getD i b0) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> simp at hlen ⊢
  | cons a t1 ih =>
      cases l2 with
      | nil => simp at hlen
      | cons b t2 =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          rw [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ',
            ih t2 hlen]
          simp [add_comm]

theorem sum_toFinset_of_nodup {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (l : List α) (hnd : l.Nodup) (a0 : α) (f : α → M) :
    ∑ x ∈ l.toFinset, f x = ∑ i ∈ Finset.range l.length, f (l.getD i a0) := by
  rw [List.sum_toFinset _ hnd]
  induction l with
  | nil => simp
  | cons a t ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Finset.sum_range_succ', ih (List.nodup_cons.1 hnd).2]
      simp [add_comm]

theorem pR_tail_le (μ : ℝ≥0) (hμ45 : (μ : ℝ) < 45) (w44 : ℝ) (hw44 : pR (μ : ℝ) 44 ≤ w44) :
    ∑' j : ℕ, poisW μ (44 + j) ≤ ENNReal.ofReal (w44 / (1 - (μ : ℝ) / 45)) := by
  have hμ0 : (0 : ℝ) ≤ μ := μ.2
  have h1m : 0 < 1 - (μ : ℝ) / 45 := by linarith
  have hterm : ∀ j : ℕ, poisW μ (44 + j) ≤ ENNReal.ofReal (w44 * ((μ : ℝ) / 45) ^ j) := by
    intro j
    rw [poisW_eq_pR]
    refine ENNReal.ofReal_le_ofReal ?_
    induction j with
    | zero => simpa using hw44
    | succ j ih =>
        rw [show 44 + (j + 1) = (44 + j) + 1 by omega, pR_succ]
        have hden : (45 : ℝ) ≤ ((44 + j : ℕ) : ℝ) + 1 := by push_cast; linarith
        have h1 : pR (μ : ℝ) (44 + j) * (μ : ℝ) / (((44 + j : ℕ) : ℝ) + 1) ≤ pR (μ : ℝ) (44 + j) * ((μ : ℝ) / 45) := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hμ0 (by positivity) hden) (pR_nonneg hμ0 _)
        calc pR (μ : ℝ) (44 + j) * (μ : ℝ) / (((44 + j : ℕ) : ℝ) + 1)
            ≤ pR (μ : ℝ) (44 + j) * ((μ : ℝ) / 45) := h1
          _ ≤ (w44 * ((μ : ℝ) / 45) ^ j) * ((μ : ℝ) / 45) := mul_le_mul_of_nonneg_right ih (by positivity)
          _ = w44 * ((μ : ℝ) / 45) ^ (j + 1) := by rw [pow_succ]; ring
  calc ∑' j : ℕ, poisW μ (44 + j)
      ≤ ∑' j : ℕ, ENNReal.ofReal (w44 * ((μ : ℝ) / 45) ^ j) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' j : ℕ, w44 * ((μ : ℝ) / 45) ^ j) := by
        have hsum : Summable (fun j : ℕ => w44 * ((μ : ℝ) / 45) ^ j) :=
          (summable_geometric_of_lt_one (by positivity) (by linarith)).mul_left w44
        rw [ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg ((pR_nonneg hμ0 44).trans hw44) (by positivity)) hsum]
    _ = ENNReal.ofReal (w44 / (1 - (μ : ℝ) / 45)) := by
        rw [_root_.tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by linarith), ← div_eq_mul_inv]

theorem tsum_nat_split (f : ℕ → ℝ≥0∞) (N : ℕ) :
    ∑' n : ℕ, f n = (∑ n ∈ Finset.range N, f n) + ∑' j : ℕ, f (N + j) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  apply le_antisymm
  · refine iSup_le fun k => le_iSup_of_le k ?_
    rw [← Finset.sum_range_add]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  · refine iSup_le fun k => ?_
    rw [← Finset.sum_range_add]
    exact le_iSup (fun m => ∑ n ∈ Finset.range m, f n) (N + k)

end Helpers

/-! ### Section 2: Soundness of `checkPoisEnv` -/

section PoisEnv

theorem varM1Hi_nonneg (D H k a var n : ℕ) : (0 : ℚ) ≤ varM1Hi D H k a var n := by
  unfold varM1Hi
  split_ifs
  · unfold yM1Hi; exact (mul_nonneg (pow_nonneg (p1HiQ_nonneg a n) _) (by positivity)).trans (le_rup _ 64)
  · unfold yN1Hi; exact (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (p1HiQ_nonneg a n) _)) (by positivity)).trans (le_rup _ 64)
  · unfold yZ1Hi
    exact add_nonneg
      ((mul_nonneg (pow_nonneg (p1HiQ_nonneg a n) _) (by positivity)).trans (le_rup _ 64))
      ((mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (p1HiQ_nonneg a n) _)) (by positivity)).trans (le_rup _ 64))

theorem varM1Lo_nonneg (D H k a var n : ℕ) : (0 : ℚ) ≤ varM1Lo D H k a var n := by
  unfold varM1Lo
  split_ifs
  · unfold yM1Lo; exact rdown_nonneg (mul_nonneg (pow_nonneg (p1LoQ_nonneg a n) _) (by positivity)) 64
  · unfold yN1Lo; exact rdown_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (p1LoQ_nonneg a n) _)) (by positivity)) 64
  · unfold yZ1Lo
    exact add_nonneg
      (rdown_nonneg (mul_nonneg (pow_nonneg (p1LoQ_nonneg a n) _) (by positivity)) 64)
      (rdown_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (p1LoQ_nonneg a n) _)) (by positivity)) 64)

theorem varM2Hi_nonneg (D H k a var n : ℕ) : (0 : ℚ) ≤ varM2Hi D H k a var n := by
  unfold varM2Hi
  have hM : (0 : ℚ) ≤ yM2Hi D H k a n := by
    unfold yM2Hi; exact (mul_nonneg (pow_nonneg (p2HiQ_nonneg a n) _) (by positivity)).trans (le_rup _ 64)
  have hN : (0 : ℚ) ≤ yN2Hi D H k a n := by
    unfold yN2Hi
    exact (mul_nonneg (add_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (p2HiQ_nonneg a n) _))
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (pow_nonneg (p2HiQ_nonneg a n) _)))
      (by positivity)).trans (le_rup _ 64)
  split_ifs
  · exact hM
  · exact hN
  · unfold yZ2Hi
    have hMN : (0 : ℚ) ≤ 2 * (k : ℚ) * (p1HiQ a n) * (p2HiQ a n) ^ (k - 1) * (2 : ℚ) ^ (2 * (D - H)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (p1HiQ_nonneg a n))
        (pow_nonneg (p2HiQ_nonneg a n) _)) (by positivity)
    exact (add_nonneg (add_nonneg hM hMN) hN).trans (le_rup _ 64)

theorem cellMeanHi_sound_raw [Params] (env : PoisEnvCert) (μ : ℝ≥0)
    (hpW_nn : ∀ n < 6, (0 : ℚ) ≤ env.pW.getD n 0)
    (hpW_ge : ∀ n < 6, poisW μ n ≤ ENNReal.ofReal (env.pW.getD n 0 : ℝ))
    (hpSmLo_pos : (0 : ℚ) < env.pSmLo)
    (hpSmLo : ENNReal.ofReal (env.pSmLo : ℝ) ≤ pSm μ)
    (var : ℕ) {c : UCell} (hc : cellSum c ≤ 2 ^ subtreeHeight) :
    cellExpect μ c (fun d => ∑ l : Idx, varMark var (marksAt l d)) ≤
      ENNReal.ofReal (cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c : ℝ) := by
  rw [cellExpect_sum_marks μ c hc (varMark var)]
  unfold cellMeanHi cellSumQ
  have hm_nn : ∀ n, (0 : ℝ) ≤ varM1Hi digestBits totalHeight forsTrees forsHeight var n :=
    fun n => by exact_mod_cast varM1Hi_nonneg digestBits totalHeight forsTrees forsHeight var n
  have hsm_le : smAvg μ (varMark var) ≤
      ENNReal.ofReal (((List.range 6).map fun n =>
        (env.pW.getD n 0 / env.pSmLo) * varM1Hi digestBits totalHeight forsTrees forsHeight var n).sum : ℝ) := by
    unfold smAvg
    rw [list_sum_range_eq_finset, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_le_sum fun n hn => ?_
      have hn6 : n < 6 := Finset.mem_range.1 hn
      have hpos : (0 : ℝ) < env.pSmLo := by exact_mod_cast hpSmLo_pos
      have hpC : pCond μ n ≤ ENNReal.ofReal ((env.pW.getD n 0 / env.pSmLo : ℚ) : ℝ) := by
        unfold pCond; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos hpos]
        exact ENNReal.div_le_div (hpW_ge n hn6) hpSmLo
      calc pCond μ n * avgN (varMark var) n 0
          ≤ ENNReal.ofReal ((env.pW.getD n 0 / env.pSmLo : ℚ) : ℝ) *
              ENNReal.ofReal (varM1Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) :=
            mul_le_mul' hpC (avgN_varMark_le var n (by omega))
        _ = ENNReal.ofReal (((env.pW.getD n 0 / env.pSmLo) *
              varM1Hi digestBits totalHeight forsTrees forsHeight var n : ℚ) : ℝ) := by
            rw [← ENNReal.ofReal_mul (by rw [Rat.cast_div]; exact div_nonneg (by exact_mod_cast hpW_nn n hn6) hpos.le),
              Rat.cast_mul]
    · intro n hn
      have hn6 : n < 6 := Finset.mem_range.1 hn
      push_cast; exact mul_nonneg (div_nonneg (by exact_mod_cast hpW_nn n hn6) (by exact_mod_cast hpSmLo_pos.le)) (hm_nn n)
  have hsm_nn : (0 : ℝ) ≤ (((List.range 6).map fun n =>
      (env.pW.getD n 0 / env.pSmLo) * varM1Hi digestBits totalHeight forsTrees forsHeight var n).sum : ℚ) := by
    rw [list_sum_range_eq_finset, Rat.cast_sum]
    refine Finset.sum_nonneg fun n hn => ?_
    have hn6 : n < 6 := Finset.mem_range.1 hn
    push_cast; exact mul_nonneg (div_nonneg (by exact_mod_cast hpW_nn n hn6) (by exact_mod_cast hpSmLo_pos.le)) (hm_nn n)
  have h6 : (0 : ℝ) ≤ (c.1 : ℝ) * varM1Hi digestBits totalHeight forsTrees forsHeight var 6 := mul_nonneg (Nat.cast_nonneg _) (hm_nn 6)
  have h7 : (0 : ℝ) ≤ (c.2.1 : ℝ) * varM1Hi digestBits totalHeight forsTrees forsHeight var 7 := mul_nonneg (Nat.cast_nonneg _) (hm_nn 7)
  have h8 : (0 : ℝ) ≤ (c.2.2.1 : ℝ) * varM1Hi digestBits totalHeight forsTrees forsHeight var 8 := mul_nonneg (Nat.cast_nonneg _) (hm_nn 8)
  have h9 : (0 : ℝ) ≤ (c.2.2.2 : ℝ) * varM1Hi digestBits totalHeight forsTrees forsHeight var 9 := mul_nonneg (Nat.cast_nonneg _) (hm_nn 9)
  have hrem : (0 : ℝ) ≤ ((2 ^ subtreeHeight - cellSum c : ℕ) : ℝ) *
      (((List.range 6).map fun n => (env.pW.getD n 0 / env.pSmLo) * varM1Hi digestBits totalHeight forsTrees forsHeight var n).sum : ℚ) :=
    mul_nonneg (Nat.cast_nonneg _) hsm_nn
  calc _ ≤ (c.1 : ℝ≥0∞) * ENNReal.ofReal (varM1Hi digestBits totalHeight forsTrees forsHeight var 6 : ℝ) +
        (c.2.1 : ℝ≥0∞) * ENNReal.ofReal (varM1Hi digestBits totalHeight forsTrees forsHeight var 7 : ℝ) +
        (c.2.2.1 : ℝ≥0∞) * ENNReal.ofReal (varM1Hi digestBits totalHeight forsTrees forsHeight var 8 : ℝ) +
        (c.2.2.2 : ℝ≥0∞) * ENNReal.ofReal (varM1Hi digestBits totalHeight forsTrees forsHeight var 9 : ℝ) +
        ((2 ^ subtreeHeight - cellSum c : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (((List.range 6).map fun n =>
            (env.pW.getD n 0 / env.pSmLo) * varM1Hi digestBits totalHeight forsTrees forsHeight var n).sum : ℚ) := by
        gcongr
        · exact avgN_varMark_le var 6 (by norm_num)
        · exact avgN_varMark_le var 7 (by norm_num)
        · exact avgN_varMark_le var 8 (by norm_num)
        · exact avgN_varMark_le var 9 (by norm_num)
    _ = ENNReal.ofReal _ := by
        rw [cellSum] at hrem
        simp only [← ENNReal.ofReal_natCast, cellSum]
        rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add h6 h7, ← ENNReal.ofReal_add (add_nonneg h6 h7) h8,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg h6 h7) h8) h9,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg h6 h7) h8) h9) hrem]
        congr 1; push_cast; rfl

theorem cellMeanLo_sound_raw [Params] (env : PoisEnvCert) (μ : ℝ≥0)
    (hpWLo_nn : ∀ n < 6, (0 : ℚ) ≤ env.pWLo.getD n 0)
    (hpWLo_le : ∀ n < 6, ENNReal.ofReal (env.pWLo.getD n 0 : ℝ) ≤ poisW μ n)
    (hpSmHi_pos : (0 : ℝ) < env.pSmHi)
    (hpSmHi : pSm μ ≤ ENNReal.ofReal (env.pSmHi : ℝ))
    (var : ℕ) {c : UCell} (hc : cellSum c ≤ 2 ^ subtreeHeight) :
    ENNReal.ofReal (cellMeanLo digestBits totalHeight subtreeHeight forsTrees forsHeight var env c : ℝ) ≤
      cellExpect μ c (fun d => ∑ l : Idx, varMark var (marksAt l d)) := by
  rw [cellExpect_sum_marks μ c hc (varMark var)]
  unfold cellMeanLo cellSumQ
  have hm_nn : ∀ n, (0 : ℝ) ≤ varM1Lo digestBits totalHeight forsTrees forsHeight var n :=
    fun n => by exact_mod_cast varM1Lo_nonneg digestBits totalHeight forsTrees forsHeight var n
  have hsm_ge : ENNReal.ofReal (((List.range 6).map fun n =>
      (env.pWLo.getD n 0 / env.pSmHi) * varM1Lo digestBits totalHeight forsTrees forsHeight var n).sum : ℚ) ≤
      smAvg μ (varMark var) := by
    unfold smAvg
    rw [list_sum_range_eq_finset, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_le_sum fun n hn => ?_
      have hn6 : n < 6 := Finset.mem_range.1 hn
      have hpC : ENNReal.ofReal ((env.pWLo.getD n 0 / env.pSmHi : ℚ) : ℝ) ≤ pCond μ n := by
        unfold pCond; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos hpSmHi_pos]
        exact ENNReal.div_le_div (hpWLo_le n hn6) hpSmHi
      rw [Rat.cast_mul, ENNReal.ofReal_mul (by rw [Rat.cast_div]; exact div_nonneg (by exact_mod_cast hpWLo_nn n hn6) hpSmHi_pos.le)]
      exact mul_le_mul' hpC (varM1Lo_le_avgN var n)
    · intro n hn
      have hn6 : n < 6 := Finset.mem_range.1 hn
      push_cast; exact mul_nonneg (div_nonneg (by exact_mod_cast hpWLo_nn n hn6) hpSmHi_pos.le) (hm_nn n)
  have hsm_nn : (0 : ℝ) ≤ (((List.range 6).map fun n =>
      (env.pWLo.getD n 0 / env.pSmHi) * varM1Lo digestBits totalHeight forsTrees forsHeight var n).sum : ℚ) := by
    rw [list_sum_range_eq_finset, Rat.cast_sum]
    refine Finset.sum_nonneg fun n hn => ?_
    have hn6 : n < 6 := Finset.mem_range.1 hn
    push_cast; exact mul_nonneg (div_nonneg (by exact_mod_cast hpWLo_nn n hn6) hpSmHi_pos.le) (hm_nn n)
  have h6 : (0 : ℝ) ≤ (c.1 : ℝ) * varM1Lo digestBits totalHeight forsTrees forsHeight var 6 := mul_nonneg (Nat.cast_nonneg _) (hm_nn 6)
  have h7 : (0 : ℝ) ≤ (c.2.1 : ℝ) * varM1Lo digestBits totalHeight forsTrees forsHeight var 7 := mul_nonneg (Nat.cast_nonneg _) (hm_nn 7)
  have h8 : (0 : ℝ) ≤ (c.2.2.1 : ℝ) * varM1Lo digestBits totalHeight forsTrees forsHeight var 8 := mul_nonneg (Nat.cast_nonneg _) (hm_nn 8)
  have h9 : (0 : ℝ) ≤ (c.2.2.2 : ℝ) * varM1Lo digestBits totalHeight forsTrees forsHeight var 9 := mul_nonneg (Nat.cast_nonneg _) (hm_nn 9)
  have hrem : (0 : ℝ) ≤ ((2 ^ subtreeHeight - cellSum c : ℕ) : ℝ) *
      (((List.range 6).map fun n => (env.pWLo.getD n 0 / env.pSmHi) * varM1Lo digestBits totalHeight forsTrees forsHeight var n).sum : ℚ) :=
    mul_nonneg (Nat.cast_nonneg _) hsm_nn
  calc ENNReal.ofReal _
      = (c.1 : ℝ≥0∞) * ENNReal.ofReal (varM1Lo digestBits totalHeight forsTrees forsHeight var 6 : ℝ) +
        (c.2.1 : ℝ≥0∞) * ENNReal.ofReal (varM1Lo digestBits totalHeight forsTrees forsHeight var 7 : ℝ) +
        (c.2.2.1 : ℝ≥0∞) * ENNReal.ofReal (varM1Lo digestBits totalHeight forsTrees forsHeight var 8 : ℝ) +
        (c.2.2.2 : ℝ≥0∞) * ENNReal.ofReal (varM1Lo digestBits totalHeight forsTrees forsHeight var 9 : ℝ) +
        ((2 ^ subtreeHeight - cellSum c : ℕ) : ℝ≥0∞) *
          ENNReal.ofReal (((List.range 6).map fun n =>
            (env.pWLo.getD n 0 / env.pSmHi) * varM1Lo digestBits totalHeight forsTrees forsHeight var n).sum : ℚ) := by
        rw [cellSum] at hrem
        simp only [← ENNReal.ofReal_natCast, cellSum]
        rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_add h6 h7, ← ENNReal.ofReal_add (add_nonneg h6 h7) h8,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg h6 h7) h8) h9,
          ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg h6 h7) h8) h9) hrem]
        congr 1; push_cast; rfl
    _ ≤ _ := by
        gcongr
        · exact varM1Lo_le_avgN var 6
        · exact varM1Lo_le_avgN var 7
        · exact varM1Lo_le_avgN var 8
        · exact varM1Lo_le_avgN var 9

theorem cellMeanLo_nonneg_raw (D H b k a var : ℕ) (env : PoisEnvCert)
    (hpWLo_nn : ∀ n < 6, (0 : ℚ) ≤ env.pWLo.getD n 0)
    (hpSmHi_pos : (0 : ℝ) < env.pSmHi) (c : UCell) :
    (0 : ℝ) ≤ cellMeanLo D H b k a var env c := by
  unfold cellMeanLo
  have hsm : (0 : ℝ) ≤ (((List.range 6).map fun n =>
      (env.pWLo.getD n 0 / env.pSmHi) * varM1Lo D H k a var n).sum : ℚ) := by
    rw [list_sum_range_eq_finset, Rat.cast_sum]
    refine Finset.sum_nonneg fun n hn => ?_
    have hn6 : n < 6 := Finset.mem_range.1 hn
    push_cast
    exact mul_nonneg (div_nonneg (by exact_mod_cast hpWLo_nn n hn6) hpSmHi_pos.le)
      (by exact_mod_cast varM1Lo_nonneg D H k a var n)
  have hm : ∀ n, (0 : ℝ) ≤ varM1Lo D H k a var n := fun n => by exact_mod_cast varM1Lo_nonneg D H k a var n
  simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (hm 6)) (mul_nonneg (Nat.cast_nonneg _) (hm 7)))
    (mul_nonneg (Nat.cast_nonneg _) (hm 8))) (mul_nonneg (Nat.cast_nonneg _) (hm 9)))
    (mul_nonneg (Nat.cast_nonneg _) hsm)

theorem stirling_tail_sound [Params] (kMax jTail : ℕ) (mu tail : ℚ)
    (_hμ0 : 0 < mu) (hS2 : 2 ≤ signatureLimit + kMax)
    (hdel : 0 < (2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ))
    (heLo : 0 ≤ ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) *
        ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) / (2 * ((signatureLimit + kMax - 1 : ℕ) : ℚ)) -
      ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) *
        ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) *
        ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) /
        (3 * ((signatureLimit + kMax - 1 : ℕ) : ℚ) * ((signatureLimit + kMax - 1 : ℕ) : ℚ)))
    (ht0 : 0 < tail)
    (hstirl : ((2 ^ subtreeHeight : ℚ) * mu) * ((2 ^ subtreeHeight : ℚ) * mu) ≤
      tail * tail *
        ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) *
        ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) *
        ((628 / 100 : ℚ) * ((signatureLimit + kMax - 1 : ℕ) : ℚ)) *
        (expLow (((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) *
            ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) / (2 * ((signatureLimit + kMax - 1 : ℕ) : ℚ)) -
          ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) *
            ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) *
            ((2 ^ subtreeHeight : ℚ) * mu - ((signatureLimit + kMax - 1 : ℕ) : ℚ)) /
            (3 * ((signatureLimit + kMax - 1 : ℕ) : ℚ) * ((signatureLimit + kMax - 1 : ℕ) : ℚ))) jTail 64) ^ 2)
    (μ : ℝ≥0) (hμ_eq : (μ : ℝ) = (mu : ℝ)) :
    ∑ s ∈ Finset.range (signatureLimit + kMax),
      poisW ((Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0) * μ) s ≤ ENNReal.ofReal (tail : ℝ) := by
  set S := signatureLimit + kMax
  set m := S - 1
  set lam : ℝ≥0 := (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0) * μ
  have hlamR : (lam : ℝ) = ((2 ^ subtreeHeight : ℚ) * mu : ℚ) := by simp [lam, hμ_eq]
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hdelR : (0 : ℝ) < (lam : ℝ) - (m : ℝ) := by rw [hlamR]; exact_mod_cast hdel
  have hlam_gt : ((S - 1 : ℕ) : ℝ) < lam := by linarith only [hdelR]
  refine (pois_lower_tail_le lam S hS2 hlam_gt).trans (ENNReal.ofReal_le_ofReal ?_)
  set δ : ℝ := (lam : ℝ) - (m : ℝ) with hδ
  have hu0 : 0 ≤ δ / (m : ℝ) := div_nonneg hdelR.le hm_pos.le
  have h1u : (lam : ℝ) / (m : ℝ) = 1 + δ / (m : ℝ) := by rw [hδ]; field_simp [hm_pos.ne']; ring
  have hlog := log_one_add_le_cubic hu0
  have hexp_arg : -(lam : ℝ) + (m : ℝ) + (m : ℝ) * Real.log ((lam : ℝ) / (m : ℝ)) ≤
      -(δ ^ 2 / (2 * (m : ℝ)) - δ ^ 3 / (3 * (m : ℝ) * (m : ℝ))) := by
    rw [h1u]
    have hmul := mul_le_mul_of_nonneg_left hlog hm_pos.le
    have halg : -(lam : ℝ) + (m : ℝ) + (m : ℝ) * (δ / (m : ℝ) - (δ / (m : ℝ)) ^ 2 / 2 + (δ / (m : ℝ)) ^ 3 / 3) =
        -(δ ^ 2 / (2 * (m : ℝ)) - δ ^ 3 / (3 * (m : ℝ) * (m : ℝ))) := by
      rw [hδ]; field_simp [hm_pos.ne']; ring
    linarith only [hmul, halg]
  set eLoQ : ℚ := ((2 ^ subtreeHeight : ℚ) * mu - (m : ℚ)) * ((2 ^ subtreeHeight : ℚ) * mu - (m : ℚ)) / (2 * (m : ℚ)) -
    ((2 ^ subtreeHeight : ℚ) * mu - (m : ℚ)) * ((2 ^ subtreeHeight : ℚ) * mu - (m : ℚ)) *
      ((2 ^ subtreeHeight : ℚ) * mu - (m : ℚ)) / (3 * (m : ℚ) * (m : ℚ))
  have heLoR : (eLoQ : ℝ) = δ ^ 2 / (2 * (m : ℝ)) - δ ^ 3 / (3 * (m : ℝ) * (m : ℝ)) := by
    simp only [eLoQ, hδ, hlamR]; push_cast; ring
  have he1 : (1 : ℝ) ≤ (expLow eLoQ jTail 64 : ℝ) := by exact_mod_cast one_le_expLow eLoQ jTail 64 heLo
  have he2 : (expLow eLoQ jTail 64 : ℝ) ≤ Real.exp (eLoQ : ℝ) := expLow_le eLoQ jTail 64 heLo
  have hexp_le : Real.exp (-(lam : ℝ) + (m : ℝ) + (m : ℝ) * Real.log ((lam : ℝ) / (m : ℝ))) ≤
      1 / (expLow eLoQ jTail 64 : ℝ) := by
    calc Real.exp (-(lam : ℝ) + (m : ℝ) + (m : ℝ) * Real.log ((lam : ℝ) / (m : ℝ)))
        ≤ Real.exp (-(eLoQ : ℝ)) := Real.exp_le_exp.2 (by linarith only [hexp_arg, heLoR])
      _ = 1 / Real.exp (eLoQ : ℝ) := by rw [Real.exp_neg, one_div]
      _ ≤ 1 / (expLow eLoQ jTail 64 : ℝ) := one_div_le_one_div_of_le (by linarith only [he1]) he2
  have hpi : ((628 / 100 : ℚ) : ℝ) * (m : ℝ) ≤ 2 * Real.pi * (m : ℝ) := by
    refine mul_le_mul_of_nonneg_right ?_ hm_pos.le
    have := Real.pi_gt_d2; push_cast; linarith only [this]
  have hsqrt : Real.sqrt (((628 / 100 : ℚ) : ℝ) * (m : ℝ)) ≤ Real.sqrt (2 * Real.pi * (m : ℝ)) :=
    Real.sqrt_le_sqrt hpi
  have hsqrt_pos : 0 < Real.sqrt (((628 / 100 : ℚ) : ℝ) * (m : ℝ)) :=
    Real.sqrt_pos.2 (by push_cast; positivity)
  have hlam_pos : (0 : ℝ) < lam := lt_trans hm_pos hlam_gt
  have ht0R : (0 : ℝ) < tail := by exact_mod_cast ht0
  calc (lam : ℝ) / ((lam : ℝ) - (m : ℝ)) *
          Real.exp (-(lam : ℝ) + (m : ℝ) + (m : ℝ) * Real.log ((lam : ℝ) / (m : ℝ))) /
          Real.sqrt (2 * Real.pi * (m : ℝ))
      ≤ ((lam : ℝ) / δ) * (1 / (expLow eLoQ jTail 64 : ℝ)) /
          Real.sqrt (((628 / 100 : ℚ) : ℝ) * (m : ℝ)) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hsqrt_pos hsqrt
    _ ≤ (tail : ℝ) := by
        rw [div_le_iff₀ hsqrt_pos]
        have hstR : (lam : ℝ) ^ 2 ≤ (tail : ℝ) ^ 2 * δ ^ 2 * (((628 / 100 : ℚ) : ℝ) * (m : ℝ)) *
            (expLow eLoQ jTail 64 : ℝ) ^ 2 := by
          have hq : (((2 ^ subtreeHeight : ℚ) * mu) * ((2 ^ subtreeHeight : ℚ) * mu) : ℝ) ≤
              ((tail * tail * ((2 ^ subtreeHeight : ℚ) * mu - (m : ℚ)) * ((2 ^ subtreeHeight : ℚ) * mu - (m : ℚ)) *
                ((628 / 100 : ℚ) * (m : ℚ)) * (expLow eLoQ jTail 64) ^ 2 : ℚ) : ℝ) := by exact_mod_cast hstirl
          have hlam_eq : (lam : ℝ) = (2 : ℝ) ^ subtreeHeight * (mu : ℝ) := by rw [hlamR]; push_cast; rfl
          have hdel_eq : δ = (2 : ℝ) ^ subtreeHeight * (mu : ℝ) - (m : ℝ) := by rw [hδ, hlam_eq]
          rw [hlam_eq, hdel_eq]; push_cast at hq ⊢; linarith only [hq]
        have hsq : ((lam : ℝ) / δ * (1 / (expLow eLoQ jTail 64 : ℝ))) ^ 2 ≤
            ((tail : ℝ) * Real.sqrt (((628 / 100 : ℚ) : ℝ) * (m : ℝ))) ^ 2 := by
          have hpi0 : 0 ≤ ((628 / 100 : ℚ) : ℝ) * (m : ℝ) := by push_cast; positivity
          rw [mul_pow, mul_pow, Real.sq_sqrt hpi0]
          have hden_pos : 0 < δ ^ 2 * (expLow eLoQ jTail 64 : ℝ) ^ 2 := by positivity
          have h1 : ((lam : ℝ) / δ) ^ 2 * (1 / (expLow eLoQ jTail 64 : ℝ)) ^ 2 =
              (lam : ℝ) ^ 2 / (δ ^ 2 * (expLow eLoQ jTail 64 : ℝ) ^ 2) := by
            rw [div_pow, div_pow, one_pow, div_mul_div_comm, mul_one]
          rw [h1, div_le_iff₀ hden_pos]; linarith only [hstR]
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq

theorem cellExpect_varMark_le [Params] {env : PoisEnvCert} (hp : PoisEnvProps env)
    (var : ℕ) {c : UCell} (hc : cellSum c ≤ 2 ^ subtreeHeight) :
    cellExpect (envMu env) c (fun d => ∑ l : Idx, varMark var (marksAt l d)) ≤
      ENNReal.ofReal (cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c : ℝ) :=
  cellMeanHi_sound_raw env (envMu env) (fun n hn => hp.hpW_nn n (by omega)) (fun n hn => hp.hpW_ge n (by omega))
    hp.hpSmLo_pos hp.hpSmLo var hc

theorem checkPoisEnv_sound [Params] (hHD : totalHeight ≤ digestBits) (env : PoisEnvCert)
    (hok : checkPoisEnv digestBits totalHeight subtreeHeight forsTrees forsHeight signatureLimit env = true) :
    PoisEnvProps env := by
  unfold checkPoisEnv at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hμ0, hμ45⟩, hμs⟩, hb32⟩, hS2⟩, hdel⟩, heLo⟩, ht0⟩, ht1⟩, hstirl⟩,
      hpWlen⟩, hpWnn⟩, hpW0⟩, hpWstep⟩, hpWLolen⟩, hpWLonn⟩, hpWLo0⟩, hpWLostep⟩,
      hpSmHi_c⟩, hpSmLo_c⟩, hpSmLo0⟩, hpSmHi1⟩, hnodup⟩, hlenP⟩, hlenPLo⟩, hcells_c⟩,
      hrestP0⟩, hrestPb⟩, hmeanP_c⟩, hmeanC_c⟩, hrestP_nn⟩, hrestP_c⟩, hrestC_nn⟩, hrestC_c⟩
  have hμ0R : (0 : ℝ) < env.mu := by exact_mod_cast hμ0
  let μ : ℝ≥0 := envMu env
  have hμ_eq : (μ : ℝ) = (env.mu : ℝ) := max_eq_right hμ0R.le
  have hpois_tail := stirling_tail_sound env.kMax env.jTail env.mu env.tail hμ0 hS2 hdel heLo ht0 hstirl μ hμ_eq
  have hpW_nn' : ∀ n < 45, (0 : ℚ) ≤ env.pW.getD n 0 := fun n hn => by
    rw [List.all_eq_true] at hpWnn
    have hn' : n < env.pW.length := by omega
    rw [List.getD_eq_getElem _ _ hn']; exact of_decide_eq_true (hpWnn _ (List.getElem_mem hn'))
  have hpW_step' : ∀ n < 44, env.pW.getD n 0 * env.mu ≤ ((n + 1 : ℕ) : ℚ) * env.pW.getD (n + 1) 0 :=
    fun n hn => of_decide_eq_true (list_all_range_iff.1 hpWstep n hn)
  have hpW_geR : ∀ n < 45, pR (μ : ℝ) n ≤ (env.pW.getD n 0 : ℝ) := by
    rw [hμ_eq]; intro n hn
    induction n with
    | zero =>
        unfold pR; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
        have he1 : (1 : ℝ) ≤ (expLow env.mu env.jExp 64 : ℝ) := by exact_mod_cast one_le_expLow env.mu env.jExp 64 hμ0.le
        have he2 : (expLow env.mu env.jExp 64 : ℝ) ≤ Real.exp (env.mu : ℝ) := expLow_le env.mu env.jExp 64 hμ0.le
        have h1 : (1 : ℝ) ≤ (env.pW.getD 0 0 : ℝ) * (expLow env.mu env.jExp 64 : ℝ) := by exact_mod_cast hpW0
        rw [Real.exp_neg]
        calc (Real.exp (env.mu : ℝ))⁻¹ ≤ (expLow env.mu env.jExp 64 : ℝ)⁻¹ := inv_anti₀ (by linarith) he2
          _ ≤ (env.pW.getD 0 0 : ℝ) := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    | succ n ih =>
        rw [pR_succ]
        have hih := ih (by omega)
        have hst : (env.pW.getD n 0 : ℝ) * (env.mu : ℝ) ≤ (((n + 1 : ℕ) : ℝ)) * (env.pW.getD (n + 1) 0 : ℝ) := by
          exact_mod_cast hpW_step' n (by omega)
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have hst' : (env.pW.getD n 0 : ℝ) * (env.mu : ℝ) ≤ (env.pW.getD (n + 1) 0 : ℝ) * ((n : ℝ) + 1) := by
          push_cast at hst; linarith
        exact (mul_le_mul_of_nonneg_right hih hμ0R.le).trans hst'
  have hpW_ge : ∀ n < 45, poisW μ n ≤ ENNReal.ofReal (env.pW.getD n 0 : ℝ) :=
    fun n hn => by rw [poisW_eq_pR]; exact ENNReal.ofReal_le_ofReal (hpW_geR n hn)
  have hpWLo_nn' : ∀ n < 10, (0 : ℚ) ≤ env.pWLo.getD n 0 := fun n hn => by
    rw [List.all_eq_true] at hpWLonn
    have hn' : n < env.pWLo.length := by omega
    rw [List.getD_eq_getElem _ _ hn']; exact of_decide_eq_true (hpWLonn _ (List.getElem_mem hn'))
  have hpWLo_step' : ∀ n < 9, ((n + 1 : ℕ) : ℚ) * env.pWLo.getD (n + 1) 0 ≤ env.pWLo.getD n 0 * env.mu :=
    fun n hn => of_decide_eq_true (list_all_range_iff.1 hpWLostep n hn)
  have hpWLo_leR : ∀ n < 10, (env.pWLo.getD n 0 : ℝ) ≤ pR (μ : ℝ) n := by
    rw [hμ_eq]; intro n hn
    induction n with
    | zero =>
        unfold pR; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
        have he := exp_le_expUp env.mu env.sExp 128 hμ0.le hμs
        have h1 : (env.pWLo.getD 0 0 : ℝ) * (expUp env.mu env.sExp 128 : ℝ) ≤ 1 := by exact_mod_cast hpWLo0
        rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_left he (by exact_mod_cast hpWLo_nn' 0 (by omega))).trans h1
    | succ n ih =>
        rw [pR_succ]
        have hih := ih (by omega)
        have hst : (((n + 1 : ℕ) : ℝ)) * (env.pWLo.getD (n + 1) 0 : ℝ) ≤ (env.pWLo.getD n 0 : ℝ) * (env.mu : ℝ) := by
          exact_mod_cast hpWLo_step' n (by omega)
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have hst' : (env.pWLo.getD (n + 1) 0 : ℝ) * ((n : ℝ) + 1) ≤ (env.pWLo.getD n 0 : ℝ) * (env.mu : ℝ) := by
          push_cast at hst; linarith
        exact hst'.trans (mul_le_mul_of_nonneg_right hih hμ0R.le)
  have hpWLo_le : ∀ n < 10, ENNReal.ofReal (env.pWLo.getD n 0 : ℝ) ≤ poisW μ n :=
    fun n hn => by rw [poisW_eq_pR]; exact ENNReal.ofReal_le_ofReal (hpWLo_leR n hn)
  have hpSmHi : pSm μ ≤ ENNReal.ofReal (env.pSmHi : ℝ) := by
    unfold pSm
    calc ∑ n ∈ Finset.range 6, poisW μ n
        ≤ ∑ n ∈ Finset.range 6, ENNReal.ofReal (env.pW.getD n 0 : ℝ) :=
          Finset.sum_le_sum fun n hn => hpW_ge n (by have := Finset.mem_range.1 hn; omega)
      _ = ENNReal.ofReal (((List.range 6).map fun n => env.pW.getD n 0).sum : ℚ) := by
          rw [list_sum_range_eq_finset, Rat.cast_sum,
            ENNReal.ofReal_sum_of_nonneg fun n hn => by exact_mod_cast hpW_nn' n (by have := Finset.mem_range.1 hn; omega)]
      _ ≤ ENNReal.ofReal (env.pSmHi : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hpSmHi_c)
  have hpSmLo : ENNReal.ofReal (env.pSmLo : ℝ) ≤ pSm μ := by
    unfold pSm
    calc ENNReal.ofReal (env.pSmLo : ℝ)
        ≤ ENNReal.ofReal (((List.range 6).map fun n => env.pWLo.getD n 0).sum : ℚ) :=
          ENNReal.ofReal_le_ofReal (by exact_mod_cast hpSmLo_c)
      _ = ∑ n ∈ Finset.range 6, ENNReal.ofReal (env.pWLo.getD n 0 : ℝ) := by
          rw [list_sum_range_eq_finset, Rat.cast_sum,
            ENNReal.ofReal_sum_of_nonneg fun n hn => by exact_mod_cast hpWLo_nn' n (by have := Finset.mem_range.1 hn; omega)]
      _ ≤ ∑ n ∈ Finset.range 6, poisW μ n :=
          Finset.sum_le_sum fun n hn => hpWLo_le n (by have := Finset.mem_range.1 hn; omega)
  have hpSmHi_pos : (0 : ℝ) < env.pSmHi := by
    have h1 : (0 : ℝ) < env.pSmLo := by exact_mod_cast hpSmLo0
    have h2 : ENNReal.ofReal (env.pSmLo : ℝ) ≤ ENNReal.ofReal (env.pSmHi : ℝ) := hpSmLo.trans hpSmHi
    by_contra hle; push Not at hle
    rw [ENNReal.ofReal_eq_zero.2 hle] at h2
    exact (ENNReal.ofReal_pos.2 h1).not_ge h2
  have hcells_all : ∀ i < env.cells.length,
      cellSum (env.cells.getD i (0, 0, 0, 0)) ≤ 2 ^ subtreeHeight ∧
      (0 : ℚ) ≤ env.cellPLo.getD i 0 ∧
      ENNReal.ofReal (env.cellPLo.getD i 0 : ℝ) ≤ cellProb μ (env.cells.getD i (0, 0, 0, 0)) ∧
      cellProb μ (env.cells.getD i (0, 0, 0, 0)) ≤ ENNReal.ofReal (env.cellP.getD i 0 : ℝ) := by
    intro i hi
    have hci := list_all_range_iff.1 hcells_c i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hci
    rcases hci with ⟨⟨⟨hcsum, hplo0⟩, hplo_le⟩, hphi_ge⟩
    set c := env.cells.getD i (0, 0, 0, 0)
    have hcsum' : cellSum c ≤ 2 ^ subtreeHeight := hcsum
    have he32 : 2 ^ subtreeHeight - cellSum c < 2 ^ 32 := by omega
    have hpSm_toR : (pSm μ).toReal ≤ (env.pSmHi : ℝ) := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpSmHi
      rwa [ENNReal.toReal_ofReal hpSmHi_pos.le] at h1
    have hpSmLo_toR : (env.pSmLo : ℝ) ≤ (pSm μ).toReal := by
      have h1 := ENNReal.toReal_mono (pSm_ne_top μ) hpSmLo
      rwa [ENNReal.toReal_ofReal (by exact_mod_cast hpSmLo0.le)] at h1
    have hpowUp : pSm μ ^ (2 ^ subtreeHeight - cellSum c) ≤
        ENNReal.ofReal (powUpQ 128 env.pSmHi (2 ^ subtreeHeight - cellSum c) : ℝ) := by
      rw [← ENNReal.ofReal_toReal (pSm_ne_top μ), ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (powUpQ_ge 128 ENNReal.toReal_nonneg hpSm_toR he32)
    have hpowLo : ENNReal.ofReal (powLoQ 128 env.pSmLo (2 ^ subtreeHeight - cellSum c) : ℝ) ≤
        pSm μ ^ (2 ^ subtreeHeight - cellSum c) := by
      rw [← ENNReal.ofReal_toReal (pSm_ne_top μ), ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_le_ofReal (powLoQ_le 128 hpSmLo0.le hpSmLo_toR he32)
    refine ⟨hcsum', hplo0, ?_, ?_⟩
    · refine (ENNReal.ofReal_le_ofReal (Rat.cast_le.2 hplo_le)).trans ?_
      unfold cellProb cellCount cellCountQ cellSumQ cellSum
      simp only [chooseFast_eq_choose]
      have h06 : (0 : ℝ) ≤ env.pWLo.getD 6 0 := by exact_mod_cast hpWLo_nn' 6 (by norm_num)
      have h07 : (0 : ℝ) ≤ env.pWLo.getD 7 0 := by exact_mod_cast hpWLo_nn' 7 (by norm_num)
      have h08 : (0 : ℝ) ≤ env.pWLo.getD 8 0 := by exact_mod_cast hpWLo_nn' 8 (by norm_num)
      have h09 : (0 : ℝ) ≤ env.pWLo.getD 9 0 := by exact_mod_cast hpWLo_nn' 9 (by norm_num)
      simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_pow h06, ENNReal.ofReal_pow h07, ENNReal.ofReal_pow h08, ENNReal.ofReal_pow h09]
      simp only [ENNReal.ofReal_natCast]
      gcongr
      · exact hpWLo_le 6 (by norm_num)
      · exact hpWLo_le 7 (by norm_num)
      · exact hpWLo_le 8 (by norm_num)
      · exact hpWLo_le 9 (by norm_num)
      · exact hpowLo
    · refine le_trans ?_ (ENNReal.ofReal_le_ofReal (Rat.cast_le.2 hphi_ge))
      unfold cellProb cellCount cellCountQ cellSumQ cellSum
      simp only [chooseFast_eq_choose]
      have h06 : (0 : ℝ) ≤ env.pW.getD 6 0 := by exact_mod_cast hpW_nn' 6 (by norm_num)
      have h07 : (0 : ℝ) ≤ env.pW.getD 7 0 := by exact_mod_cast hpW_nn' 7 (by norm_num)
      have h08 : (0 : ℝ) ≤ env.pW.getD 8 0 := by exact_mod_cast hpW_nn' 8 (by norm_num)
      have h09 : (0 : ℝ) ≤ env.pW.getD 9 0 := by exact_mod_cast hpW_nn' 9 (by norm_num)
      simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_pow h06, ENNReal.ofReal_pow h07, ENNReal.ofReal_pow h08, ENNReal.ofReal_pow h09]
      simp only [ENNReal.ofReal_natCast]
      gcongr
      · exact hpW_ge 6 (by norm_num)
      · exact hpW_ge 7 (by norm_num)
      · exact hpW_ge 8 (by norm_num)
      · exact hpW_ge 9 (by norm_num)
      · exact hpowUp
  have hcells_sum : ∀ c ∈ env.cells, cellSum c ≤ 2 ^ subtreeHeight := fun c hc => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    have := (hcells_all i hi).1; rwa [List.getD_eq_getElem _ _ hi] at this
  have hrestProb : 1 - ∑ c ∈ env.cells.toFinset, cellProb μ c ≤ ENNReal.ofReal (env.restProb : ℝ) := by
    have hsum_ge : ENNReal.ofReal (env.cellPLo.sum : ℝ) ≤ ∑ c ∈ env.cells.toFinset, cellProb μ c := by
      rw [sum_toFinset_of_nodup env.cells hnodup (0, 0, 0, 0), list_sum_getD_eq_finset, hlenPLo,
        Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg (fun i hi => by
          exact_mod_cast (hcells_all i (Finset.mem_range.1 hi)).2.1)]
      exact Finset.sum_le_sum fun i hi => (hcells_all i (Finset.mem_range.1 hi)).2.2.1
    have hsum_nn : (0 : ℝ) ≤ env.cellPLo.sum := by
      rw [list_sum_getD_eq_finset, hlenPLo, Rat.cast_sum]
      exact Finset.sum_nonneg fun i hi => by exact_mod_cast (hcells_all i (Finset.mem_range.1 hi)).2.1
    calc 1 - ∑ c ∈ env.cells.toFinset, cellProb μ c
        ≤ 1 - ENNReal.ofReal (env.cellPLo.sum : ℝ) := tsub_le_tsub_left hsum_ge 1
      _ = ENNReal.ofReal (1 - (env.cellPLo.sum : ℝ)) := by rw [ENNReal.ofReal_sub 1 hsum_nn, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (env.restProb : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hrestPb)
  have htail44 : ∑' j : ℕ, poisW μ (44 + j) ≤ ENNReal.ofReal ((env.pW.getD 44 0 : ℝ) / (1 - (env.mu : ℝ) / 45)) := by
    have h1 := pR_tail_le μ (by rw [hμ_eq]; exact_mod_cast hμ45) (env.pW.getD 44 0 : ℝ) (hpW_geR 44 (by norm_num))
    rwa [hμ_eq] at h1
  have h1m45 : (0 : ℝ) < 1 - (env.mu : ℝ) / 45 := by
    have h45 : (env.mu : ℝ) < 45 := by simpa using (Rat.cast_lt (K := ℝ)).2 hμ45
    linarith
  have hmeanPTot : poisIID μ (avgK fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d) 0 ≤
      ENNReal.ofReal (env.meanPTot : ℝ) := by
    have hrew : (fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d) = fun d => ∑ l : Idx, varMark 0 (marksAt l d) := by
      funext d; exact (sum_varMark_eq hHD 0 d).symm
    rw [hrew, poisIID_sum_marks μ (varMark 0), tsum_nat_split _ 44]
    have hhead : ∑ n ∈ Finset.range 44, poisW μ n * avgN (varMark 0) n 0 ≤
        ENNReal.ofReal (((List.range 44).map fun n => env.pW.getD n 0 * yM1Hi digestBits totalHeight forsTrees forsHeight n).sum : ℚ) := by
      rw [list_sum_range_eq_finset, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_le_sum fun n hn => ?_
        have hn44 : n < 44 := Finset.mem_range.1 hn
        calc poisW μ n * avgN (varMark 0) n 0
            ≤ ENNReal.ofReal (env.pW.getD n 0 : ℝ) * ENNReal.ofReal (yM1Hi digestBits totalHeight forsTrees forsHeight n : ℝ) :=
              mul_le_mul' (hpW_ge n (by omega)) (by simpa [varM1Hi] using avgN_varMark_le 0 n (by omega))
          _ = ENNReal.ofReal ((env.pW.getD n 0 * yM1Hi digestBits totalHeight forsTrees forsHeight n : ℚ) : ℝ) := by
              rw [← ENNReal.ofReal_mul (by exact_mod_cast hpW_nn' n (by omega)), Rat.cast_mul]
      · intro n hn
        have hn44 : n < 44 := Finset.mem_range.1 hn
        push_cast; exact mul_nonneg (by exact_mod_cast hpW_nn' n (by omega))
          (by exact_mod_cast varM1Hi_nonneg digestBits totalHeight forsTrees forsHeight 0 n)
    have htail : ∑' j : ℕ, poisW μ (44 + j) * avgN (varMark 0) (44 + j) 0 ≤
        ENNReal.ofReal (((env.pW.getD 44 0 / (1 - env.mu / 45)) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by
      have hbd : ∀ n, avgN (varMark 0) n 0 ≤ ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) := fun n =>
        (avgN_mono (fun Ms => by unfold varMark; simp only [↓reduceIte]; exact mul_le_of_le_one_right' (yM_le_one Ms)) n 0).trans
          (le_of_eq (avgN_const _ n 0))
      calc ∑' j : ℕ, poisW μ (44 + j) * avgN (varMark 0) (44 + j) 0
          ≤ ∑' j : ℕ, poisW μ (44 + j) * ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) :=
            tsum_le_tsum fun j => mul_le_mul_right (hbd _) _
        _ = (∑' j : ℕ, poisW μ (44 + j)) * ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) := ENNReal.tsum_mul_right
        _ ≤ ENNReal.ofReal ((env.pW.getD 44 0 : ℝ) / (1 - (env.mu : ℝ) / 45)) *
              ENNReal.ofReal ((2 : ℝ) ^ (digestBits - totalHeight)) :=
            mul_le_mul' htail44 (le_of_eq (by rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl))
        _ = _ := by
            rw [← ENNReal.ofReal_mul (div_nonneg (by exact_mod_cast hpW_nn' 44 (by norm_num)) h1m45.le)]
            congr 1; push_cast; rfl
    have hhead_nn : (0 : ℝ) ≤ (((List.range 44).map fun n => env.pW.getD n 0 * yM1Hi digestBits totalHeight forsTrees forsHeight n).sum : ℚ) := by
      rw [list_sum_range_eq_finset, Rat.cast_sum]
      exact Finset.sum_nonneg fun n hn => by
        push_cast; exact mul_nonneg (by exact_mod_cast hpW_nn' n (by have := Finset.mem_range.1 hn; omega))
          (by exact_mod_cast varM1Hi_nonneg digestBits totalHeight forsTrees forsHeight 0 n)
    have htail_nn : (0 : ℝ) ≤ (((env.pW.getD 44 0 / (1 - env.mu / 45)) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by
      push_cast; exact mul_nonneg (div_nonneg (by exact_mod_cast hpW_nn' 44 (by norm_num)) h1m45.le) (by positivity)
    calc ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞) * _
        ≤ ENNReal.ofReal ((2 : ℝ) ^ subtreeHeight) *
            (ENNReal.ofReal (((List.range 44).map fun n => env.pW.getD n 0 * yM1Hi digestBits totalHeight forsTrees forsHeight n).sum : ℚ) +
              ENNReal.ofReal (((env.pW.getD 44 0 / (1 - env.mu / 45)) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ)) :=
          mul_le_mul' (le_of_eq (by rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl)) (add_le_add hhead htail)
      _ = ENNReal.ofReal (((2 ^ subtreeHeight : ℚ) *
            (((List.range 44).map fun n => env.pW.getD n 0 * yM1Hi digestBits totalHeight forsTrees forsHeight n).sum +
              (env.pW.getD 44 0 / (1 - env.mu / 45)) * (2 : ℚ) ^ (digestBits - totalHeight)) : ℚ) : ℝ) := by
          rw [← ENNReal.ofReal_add hhead_nn htail_nn, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; rfl
      _ ≤ ENNReal.ofReal (env.meanPTot : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hmeanP_c)
  have hmeanCTot : poisIID μ (avgK fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * priceNear d) 0 ≤
      ENNReal.ofReal (env.meanCTot : ℝ) := by
    have hrew : (fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * priceNear d) = fun d => ∑ l : Idx, varMark 1 (marksAt l d) := by
      funext d; exact (sum_varMark_eq hHD 1 d).symm
    rw [hrew, poisIID_sum_marks μ (varMark 1), tsum_nat_split _ 44]
    have hhead : ∑ n ∈ Finset.range 44, poisW μ n * avgN (varMark 1) n 0 ≤
        ENNReal.ofReal (((List.range 44).map fun n => env.pW.getD n 0 * yN1Hi digestBits totalHeight forsTrees forsHeight n).sum : ℚ) := by
      rw [list_sum_range_eq_finset, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_le_sum fun n hn => ?_
        have hn44 : n < 44 := Finset.mem_range.1 hn
        calc poisW μ n * avgN (varMark 1) n 0
            ≤ ENNReal.ofReal (env.pW.getD n 0 : ℝ) * ENNReal.ofReal (yN1Hi digestBits totalHeight forsTrees forsHeight n : ℝ) :=
              mul_le_mul' (hpW_ge n (by omega)) (by simpa [varM1Hi] using avgN_varMark_le 1 n (by omega))
          _ = ENNReal.ofReal ((env.pW.getD n 0 * yN1Hi digestBits totalHeight forsTrees forsHeight n : ℚ) : ℝ) := by
              rw [← ENNReal.ofReal_mul (by exact_mod_cast hpW_nn' n (by omega)), Rat.cast_mul]
      · intro n hn
        have hn44 : n < 44 := Finset.mem_range.1 hn
        push_cast; exact mul_nonneg (by exact_mod_cast hpW_nn' n (by omega))
          (by exact_mod_cast varM1Hi_nonneg digestBits totalHeight forsTrees forsHeight 1 n)
    have htail : ∑' j : ℕ, poisW μ (44 + j) * avgN (varMark 1) (44 + j) 0 ≤
        ENNReal.ofReal (((env.pW.getD 44 0 / (1 - env.mu / 45)) * (forsTrees : ℚ) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by
      have hbd : ∀ n, avgN (varMark 1) n 0 ≤ ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) * (forsTrees : ℝ≥0∞) := fun n =>
        (avgN_mono (fun Ms => by unfold varMark; simp only [one_ne_zero, ↓reduceIte]; exact mul_le_mul_right (yNU_le Ms) _) n 0).trans
          (le_of_eq (avgN_const _ n 0))
      calc ∑' j : ℕ, poisW μ (44 + j) * avgN (varMark 1) (44 + j) 0
          ≤ ∑' j : ℕ, poisW μ (44 + j) * (((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) * (forsTrees : ℝ≥0∞)) :=
            tsum_le_tsum fun j => mul_le_mul_right (hbd _) _
        _ = (∑' j : ℕ, poisW μ (44 + j)) * (((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) * (forsTrees : ℝ≥0∞)) := ENNReal.tsum_mul_right
        _ ≤ ENNReal.ofReal ((env.pW.getD 44 0 : ℝ) / (1 - (env.mu : ℝ) / 45)) *
              ENNReal.ofReal ((forsTrees : ℝ) * (2 : ℝ) ^ (digestBits - totalHeight)) :=
            mul_le_mul' htail44 (le_of_eq (by
              rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
              congr 1; push_cast; ring))
        _ = _ := by
            rw [← ENNReal.ofReal_mul (div_nonneg (by exact_mod_cast hpW_nn' 44 (by norm_num)) h1m45.le)]
            congr 1; push_cast; ring
    have hhead_nn : (0 : ℝ) ≤ (((List.range 44).map fun n => env.pW.getD n 0 * yN1Hi digestBits totalHeight forsTrees forsHeight n).sum : ℚ) := by
      rw [list_sum_range_eq_finset, Rat.cast_sum]
      exact Finset.sum_nonneg fun n hn => by
        push_cast; exact mul_nonneg (by exact_mod_cast hpW_nn' n (by have := Finset.mem_range.1 hn; omega))
          (by exact_mod_cast varM1Hi_nonneg digestBits totalHeight forsTrees forsHeight 1 n)
    have htail_nn : (0 : ℝ) ≤ (((env.pW.getD 44 0 / (1 - env.mu / 45)) * (forsTrees : ℚ) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ) := by
      push_cast; exact mul_nonneg (mul_nonneg (div_nonneg (by exact_mod_cast hpW_nn' 44 (by norm_num)) h1m45.le) (Nat.cast_nonneg _)) (by positivity)
    calc ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞) * _
        ≤ ENNReal.ofReal ((2 : ℝ) ^ subtreeHeight) *
            (ENNReal.ofReal (((List.range 44).map fun n => env.pW.getD n 0 * yN1Hi digestBits totalHeight forsTrees forsHeight n).sum : ℚ) +
              ENNReal.ofReal (((env.pW.getD 44 0 / (1 - env.mu / 45)) * (forsTrees : ℚ) * (2 : ℚ) ^ (digestBits - totalHeight) : ℚ) : ℝ)) :=
          mul_le_mul' (le_of_eq (by rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl)) (add_le_add hhead htail)
      _ = ENNReal.ofReal (((2 ^ subtreeHeight : ℚ) *
            (((List.range 44).map fun n => env.pW.getD n 0 * yN1Hi digestBits totalHeight forsTrees forsHeight n).sum +
              (env.pW.getD 44 0 / (1 - env.mu / 45)) * (forsTrees : ℚ) * (2 : ℚ) ^ (digestBits - totalHeight)) : ℚ) : ℝ) := by
          rw [← ENNReal.ofReal_add hhead_nn htail_nn, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; ring
      _ ≤ ENNReal.ofReal (env.meanCTot : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hmeanC_c)
  have hrest_helper : ∀ (var : ℕ) (f : Multiset View → ℝ≥0∞) (meanQ restQ : ℚ),
      (∀ d, f d = ∑ l : Idx, varMark var (marksAt l d)) →
      poisIID μ (avgK f) 0 ≤ ENNReal.ofReal (meanQ : ℝ) →
      meanQ - ((env.cells.zip env.cellPLo).map fun p =>
        p.2 * cellMeanLo digestBits totalHeight subtreeHeight forsTrees forsHeight var env p.1).sum ≤ restQ →
      poisIID μ (avgK f) 0 - ∑ c ∈ env.cells.toFinset, cellProb μ c * cellExpect μ c f ≤ ENNReal.ofReal (restQ : ℝ) := by
    intro var f meanQ restQ hf hmean hrc
    have hsum_lo : ENNReal.ofReal (((env.cells.zip env.cellPLo).map fun p =>
        p.2 * cellMeanLo digestBits totalHeight subtreeHeight forsTrees forsHeight var env p.1).sum : ℚ) ≤
        ∑ c ∈ env.cells.toFinset, cellProb μ c * cellExpect μ c f := by
      rw [list_map_zip_eq_finset env.cells env.cellPLo hlenPLo.symm (0, 0, 0, 0) 0
          (fun c q => q * cellMeanLo digestBits totalHeight subtreeHeight forsTrees forsHeight var env c),
        sum_toFinset_of_nodup env.cells hnodup (0, 0, 0, 0), Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg]
      · refine Finset.sum_le_sum fun i hi => ?_
        have hi' := Finset.mem_range.1 hi
        rw [Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast (hcells_all i hi').2.1)]
        refine mul_le_mul' (hcells_all i hi').2.2.1 ?_
        have hfun : f = fun d => ∑ l : Idx, varMark var (marksAt l d) := funext hf
        rw [hfun]
        exact cellMeanLo_sound_raw env μ (fun n hn => hpWLo_nn' n (by omega)) (fun n hn => hpWLo_le n (by omega))
          hpSmHi_pos hpSmHi var (hcells_all i hi').1
      · intro i hi
        rw [Rat.cast_mul]
        exact mul_nonneg (by exact_mod_cast (hcells_all i (Finset.mem_range.1 hi)).2.1)
          (cellMeanLo_nonneg_raw digestBits totalHeight subtreeHeight forsTrees forsHeight var env
            (fun n hn => hpWLo_nn' n (by omega)) hpSmHi_pos _)
    have hsum_nn : (0 : ℝ) ≤ (((env.cells.zip env.cellPLo).map fun p =>
        p.2 * cellMeanLo digestBits totalHeight subtreeHeight forsTrees forsHeight var env p.1).sum : ℚ) := by
      rw [list_map_zip_eq_finset env.cells env.cellPLo hlenPLo.symm (0, 0, 0, 0) 0
          (fun c q => q * cellMeanLo digestBits totalHeight subtreeHeight forsTrees forsHeight var env c),
        Rat.cast_sum]
      exact Finset.sum_nonneg fun i hi => by
        rw [Rat.cast_mul]
        exact mul_nonneg (by exact_mod_cast (hcells_all i (Finset.mem_range.1 hi)).2.1)
          (cellMeanLo_nonneg_raw digestBits totalHeight subtreeHeight forsTrees forsHeight var env
            (fun n hn => hpWLo_nn' n (by omega)) hpSmHi_pos _)
    calc poisIID μ (avgK f) 0 - ∑ c ∈ env.cells.toFinset, cellProb μ c * cellExpect μ c f
        ≤ ENNReal.ofReal (meanQ : ℝ) -
            ENNReal.ofReal (((env.cells.zip env.cellPLo).map fun p =>
              p.2 * cellMeanLo digestBits totalHeight subtreeHeight forsTrees forsHeight var env p.1).sum : ℚ) :=
          tsub_le_tsub hmean hsum_lo
      _ = ENNReal.ofReal ((meanQ : ℝ) -
            (((env.cells.zip env.cellPLo).map fun p =>
              p.2 * cellMeanLo digestBits totalHeight subtreeHeight forsTrees forsHeight var env p.1).sum : ℚ)) :=
          (ENNReal.ofReal_sub _ hsum_nn).symm
      _ ≤ ENNReal.ofReal (restQ : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hrc)
  exact {
    hμ_pos := hμ0, hμ_eq := hμ_eq,
    htail_pos := ht0, htail_lt1 := ht1, hpois_tail := hpois_tail,
    hpW_len := hpWlen, hpW_nn := hpW_nn', hpW_ge := hpW_ge,
    hpWLo_len := hpWLolen, hpWLo_nn := hpWLo_nn', hpWLo_le := hpWLo_le,
    hpSmLo_pos := hpSmLo0, hpSmHi_le1 := hpSmHi1, hpSmHi_pos := hpSmHi_pos,
    hpSmHi := hpSmHi, hpSmLo := hpSmLo,
    hcells_nodup := hnodup, hcells_sum := hcells_sum,
    hcellP_len := hlenP, hcellPLo_len := hlenPLo,
    hcellP_ge := fun i hi => (hcells_all i hi).2.2.2,
    hcellPLo_nn := fun i hi => (hcells_all i hi).2.1,
    hcellPLo_le := fun i hi => (hcells_all i hi).2.2.1,
    hrestProb_nn := hrestP0, hrestProb := hrestProb,
    hmeanPTot := hmeanPTot, hmeanCTot := hmeanCTot,
    hrestP_nn := hrestP_nn,
    hrestP := hrest_helper 0 _ env.meanPTot env.restP (fun d => (sum_varMark_eq hHD 0 d).symm) hmeanPTot hrestP_c,
    hrestC_nn := hrestC_nn,
    hrestC := hrest_helper 1 _ env.meanCTot env.restC (fun d => (sum_varMark_eq hHD 1 d).symm) hmeanCTot hrestC_c
  }

end PoisEnv

/-! ### Section 3: Soundness of `checkChernoff`, `checkDeltaCand`, and `checkHingeTable` -/

section Chernoff

theorem quadPosExcess_nonneg [Params] (var n sM : ℕ) (t : ℚ) (ht : 0 ≤ t)
    (htM : t * varMax digestBits totalHeight forsTrees forsHeight var n < (2 : ℚ) ^ sM) :
    (0 : ℚ) ≤ quadPosExcess digestBits totalHeight forsTrees forsHeight var n sM t := by
  unfold quadPosExcess
  split_ifs with hn0
  · exact le_rfl
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
    have hym_pos : (0 : ℝ) < varMax digestBits totalHeight forsTrees forsHeight var n := varMax_pos var n hn1
    have hym_posQ : (0 : ℚ) < varMax digestBits totalHeight forsTrees forsHeight var n := by exact_mod_cast hym_pos
    have htm_nn : 0 ≤ t * varMax digestBits totalHeight forsTrees forsHeight var n := mul_nonneg ht hym_posQ.le
    have hexp : Real.exp ((t * varMax digestBits totalHeight forsTrees forsHeight var n : ℚ) : ℝ) ≤
        (expUp (t * varMax digestBits totalHeight forsTrees forsHeight var n) sM 64 : ℝ) :=
      exp_le_expUp _ sM 64 htm_nn htM
    have ha2_nnR : (0 : ℝ) ≤ ((expUp (t * varMax digestBits totalHeight forsTrees forsHeight var n) sM 64 - 1 -
        t * varMax digestBits totalHeight forsTrees forsHeight var n : ℚ) : ℝ) := by
      have hlin := Real.add_one_le_exp ((t * varMax digestBits totalHeight forsTrees forsHeight var n : ℚ) : ℝ)
      push_cast at hlin hexp ⊢; linarith
    have ha2_nn : (0 : ℚ) ≤ (expUp (t * varMax digestBits totalHeight forsTrees forsHeight var n) sM 64 - 1 -
        t * varMax digestBits totalHeight forsTrees forsHeight var n) /
        (varMax digestBits totalHeight forsTrees forsHeight var n *
         varMax digestBits totalHeight forsTrees forsHeight var n) := by
      have hnum : (0 : ℚ) ≤ expUp (t * varMax digestBits totalHeight forsTrees forsHeight var n) sM 64 - 1 -
          t * varMax digestBits totalHeight forsTrees forsHeight var n := by exact_mod_cast ha2_nnR
      exact div_nonneg hnum (mul_nonneg hym_posQ.le hym_posQ.le)
    exact (add_nonneg
      (mul_nonneg ht (varM1Hi_nonneg digestBits totalHeight forsTrees forsHeight var n))
      (mul_nonneg ha2_nn (varM2Hi_nonneg digestBits totalHeight forsTrees forsHeight var n))).trans (le_rup _ 64)

theorem quadPosExcess_sound [Params] (hk2 : 2 ≤ forsTrees) (var n sM : ℕ) (hn : n ≤ 255) (t : ℚ)
    (ht : 0 < t)
    (htM : t * varMax digestBits totalHeight forsTrees forsHeight var n < (2 : ℚ) ^ sM) :
    avgN (fun Ms => ENNReal.ofReal (Real.exp ((t : ℝ) * (varMark var Ms).toReal))) n 0 ≤
      1 + ENNReal.ofReal (quadPosExcess digestBits totalHeight forsTrees forsHeight var n sM t : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    unfold quadPosExcess; simp only [↓reduceIte, Rat.cast_zero, ENNReal.ofReal_zero, add_zero]
    change ENNReal.ofReal (Real.exp ((t : ℝ) * (varMark var 0).toReal)) ≤ 1
    rw [varMark_zero_eq hk2 var]; simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
    set ymQ : ℚ := varMax digestBits totalHeight forsTrees forsHeight var n
    have hym_pos : (0 : ℝ) < ymQ := varMax_pos var n hn1
    have hym_posQ : (0 : ℚ) < ymQ := by exact_mod_cast hym_pos
    have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
    have htm_nn : 0 ≤ t * ymQ := mul_nonneg ht.le hym_posQ.le
    have hexp : Real.exp ((t : ℝ) * (ymQ : ℝ)) ≤ (expUp (t * ymQ) sM 64 : ℝ) := by
      simpa [Rat.cast_mul] using exp_le_expUp (t * ymQ) sM 64 htm_nn htM
    set a2Q : ℚ := (expUp (t * ymQ) sM 64 - 1 - t * ymQ) / (ymQ * ymQ)
    have ha2_ge : (Real.exp ((t : ℝ) * (ymQ : ℝ)) - 1 - (t : ℝ) * (ymQ : ℝ)) / (ymQ : ℝ) ^ 2 ≤ (a2Q : ℝ) := by
      simp only [a2Q, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, sq]
      exact div_le_div_of_nonneg_right (by linarith) (mul_nonneg hym_pos.le hym_pos.le)
    have ha2_nn : (0 : ℝ) ≤ a2Q := by
      have hlin := Real.add_one_le_exp ((t : ℝ) * (ymQ : ℝ))
      exact (div_nonneg (by linarith) (sq_nonneg _)).trans ha2_ge
    have hpw : ∀ Ms : Multiset (FTree → FLeaf), Ms.card = n + (0 : Multiset (FTree → FLeaf)).card →
        ENNReal.ofReal (Real.exp ((t : ℝ) * (varMark var Ms).toReal)) ≤
          1 + ENNReal.ofReal (t : ℝ) * varMark var Ms + ENNReal.ofReal (a2Q : ℝ) * varMark var Ms ^ 2 := by
      intro Ms hMs
      simp only [Multiset.card_zero, add_zero] at hMs
      have hleM : (varMark var Ms).toReal ≤ (ymQ : ℝ) := by
        dsimp only [ymQ]; rw [← hMs]; exact varMark_toReal_le_varMax var Ms
      have hq := exp_le_quad_pos ht0.le ENNReal.toReal_nonneg hleM hym_pos
      have hq2 : Real.exp ((t : ℝ) * (varMark var Ms).toReal) ≤
          1 + (t : ℝ) * (varMark var Ms).toReal + (a2Q : ℝ) * (varMark var Ms).toReal ^ 2 :=
        hq.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha2_ge (sq_nonneg _)))
      refine (ENNReal.ofReal_le_ofReal hq2).trans ?_
      have hnt := varMark_ne_top var Ms
      rw [ENNReal.ofReal_add (add_nonneg zero_le_one (mul_nonneg ht0.le ENNReal.toReal_nonneg))
          (mul_nonneg ha2_nn (sq_nonneg _)),
        ENNReal.ofReal_add zero_le_one (mul_nonneg ht0.le ENNReal.toReal_nonneg),
        ENNReal.ofReal_one, ENNReal.ofReal_mul ht0.le, ENNReal.ofReal_mul ha2_nn,
        ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hnt]
    calc avgN (fun Ms => ENNReal.ofReal (Real.exp ((t : ℝ) * (varMark var Ms).toReal))) n 0
        ≤ avgN (fun Ms => 1 + ENNReal.ofReal (t : ℝ) * varMark var Ms +
            ENNReal.ofReal (a2Q : ℝ) * varMark var Ms ^ 2) n 0 := avgN_mono_card n 0 hpw
      _ = 1 + ENNReal.ofReal (t : ℝ) * avgN (varMark var) n 0 +
            ENNReal.ofReal (a2Q : ℝ) * avgN (fun Ms => varMark var Ms ^ 2) n 0 := by
          rw [avgN_add, avgN_add, avgN_const, avgN_const_mul, avgN_const_mul]
      _ ≤ 1 + ENNReal.ofReal (t : ℝ) * ENNReal.ofReal (varM1Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) +
            ENNReal.ofReal (a2Q : ℝ) * ENNReal.ofReal (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) := by
          gcongr
          · exact avgN_varMark_le var n hn
          · exact avgN_varMark_sq_le hk2 var n hn
      _ = 1 + ENNReal.ofReal ((t : ℝ) * (varM1Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) +
            (a2Q : ℝ) * (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ)) := by
          rw [add_assoc, ← ENNReal.ofReal_mul ht0.le, ← ENNReal.ofReal_mul ha2_nn,
            ← ENNReal.ofReal_add (mul_nonneg ht0.le (by exact_mod_cast varM1Hi_nonneg digestBits totalHeight forsTrees forsHeight var n))
              (mul_nonneg ha2_nn (by exact_mod_cast varM2Hi_nonneg digestBits totalHeight forsTrees forsHeight var n))]
      _ ≤ 1 + ENNReal.ofReal (quadPosExcess digestBits totalHeight forsTrees forsHeight var n sM t : ℝ) := by
          refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
          unfold quadPosExcess; rw [ite_eq_right hn0]
          have hq := le_rup (t * varM1Hi digestBits totalHeight forsTrees forsHeight var n +
            a2Q * varM2Hi digestBits totalHeight forsTrees forsHeight var n) 64
          have hR : ((t * varM1Hi digestBits totalHeight forsTrees forsHeight var n +
              a2Q * varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℚ) : ℝ) ≤
              (rup (t * varM1Hi digestBits totalHeight forsTrees forsHeight var n +
                a2Q * varM2Hi digestBits totalHeight forsTrees forsHeight var n) 64 : ℝ) := by exact_mod_cast hq
          simpa [a2Q, ymQ, Rat.cast_add, Rat.cast_mul] using hR

theorem κE_toReal_eq [Params] : κE.toReal = (2 : ℝ)⁻¹ ^ totalHeight := by
  have hκ_eq : κE = ((2 ^ totalHeight : ℕ) : ℝ≥0∞)⁻¹ := by
    unfold κE landing
    rw [Fintype.card_fin, ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    congr 1; norm_cast; rw [← pow_add, Nat.sub_add_cancel Params.subtreeHeight_le]
  rw [hκ_eq, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat, inv_pow]

theorem two_pow_mul_κE_toReal [Params] (hHD : totalHeight ≤ digestBits) :
    (2 : ℝ) ^ digestBits * κE.toReal = (2 : ℝ) ^ (digestBits - totalHeight) := by
  rw [κE_toReal_eq, inv_pow, ← pow_sub₀ (2 : ℝ) (by norm_num) hHD]

theorem classLawPosMGF_sound [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    (n sM : ℕ) (hn2 : 2 ≤ n) (t : ℚ) (ht : 0 < t)
    (htM : t * (lawY forsTrees n 0 0 : ℚ) * ((2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees) < (2 : ℚ) ^ sM) :
    avgN (fun Ms => ENNReal.ofReal (Real.exp ((t : ℝ) * (varMark 0 Ms).toReal))) n 0 ≤
      ENNReal.ofReal (classLawPosMGF digestBits totalHeight forsTrees forsHeight n sM t : ℝ) := by
  set F : ℝ → ℝ := fun u => Real.exp ((t : ℝ) * (2 : ℝ) ^ digestBits * u)
  have hF0 : ∀ u, 0 ≤ F u := fun _ => (Real.exp_pos _).le
  have hFm : Monotone F := fun u₁ u₂ hle =>
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle (mul_nonneg (by exact_mod_cast ht.le) (by positivity)))
  have hfun : (fun Ms => ENNReal.ofReal (Real.exp ((t : ℝ) * (varMark 0 Ms).toReal))) =
      fun Ms => ENNReal.ofReal (F (κE.toReal * (yM Ms).toReal)) := by
    funext Ms; congr 2
    simp only [F, varMark, ↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have h2 := two_pow_mul_κE_toReal hHD
    calc (t : ℝ) * ((2 : ℝ) ^ (digestBits - totalHeight) * (yM Ms).toReal)
        = (t : ℝ) * (((2 : ℝ) ^ digestBits * κE.toReal) * (yM Ms).toReal) := by rw [h2]
      _ = (t : ℝ) * (2 : ℝ) ^ digestBits * (κE.toReal * (yM Ms).toReal) := by ring
  rw [hfun]
  refine (avgN_classLaw forsTrees forsHeight n 4 rfl rfl hn2 hk4 F hF0 hFm).trans (ENNReal.ofReal_le_ofReal ?_)
  set scQ : ℚ := (2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees
  set denQ : ℚ := ((2 ^ forsHeight : ℚ) ^ (n * forsTrees))
  have hscR : ∀ y : ℕ, (t : ℝ) * (2 : ℝ) ^ digestBits * (κE.toReal * (y : ℝ) / ((2 : ℝ) ^ forsHeight) ^ forsTrees) =
      ((t * (y : ℚ) * scQ : ℚ) : ℝ) := fun y => by
    have h2 := two_pow_mul_κE_toReal hHD
    simp only [scQ, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
    have h1 : (t : ℝ) * (2 : ℝ) ^ digestBits * (κE.toReal * (y : ℝ) / ((2 : ℝ) ^ forsHeight) ^ forsTrees) =
        (t : ℝ) * (y : ℝ) * (((2 : ℝ) ^ digestBits * κE.toReal) / ((2 : ℝ) ^ forsHeight) ^ forsTrees) := by ring
    rw [h1, h2]
  have hscQ_nn : (0 : ℚ) ≤ scQ := by unfold scQ; positivity
  have hlaw_mem : ∀ p ∈ lawStates 4, p.1 ≤ forsTrees ∧ p.2 ≤ p.1 := fun p hp => by
    unfold lawStates at hp
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hp
    rcases hp with ⟨w, hw, v, hv, rfl⟩
    omega
  have hs1_le : ((lawStates 4).map fun p =>
      (lawWt forsTrees forsHeight n p.1 p.2 : ℝ) *
        F (κE.toReal * (lawY forsTrees n p.1 p.2 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees)).sum ≤
      (((lawStates 4).map fun p =>
        (lawWt forsTrees forsHeight n p.1 p.2 : ℚ) * expUp (t * (lawY forsTrees n p.1 p.2 : ℚ) * scQ) sM 64).sum : ℚ) := by
    rw [Rat.cast_list_sum, List.map_map]
    refine List.Forall₂.sum_le_sum ?_
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro p hp
    simp only [Function.comp_apply, Rat.cast_mul, Rat.cast_natCast, F, hscR]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have ⟨hwk, hvw⟩ := hlaw_mem p hp
    have hy_le : (lawY forsTrees n p.1 p.2 : ℚ) ≤ (lawY forsTrees n 0 0 : ℚ) := by
      exact_mod_cast lawY_le_zero forsTrees n p.1 p.2 hwk hvw
    have hlt : t * (lawY forsTrees n p.1 p.2 : ℚ) * scQ < (2 : ℚ) ^ sM :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le ht.le) hscQ_nn).trans_lt htM
    simpa [Rat.cast_mul, Rat.cast_natCast] using exp_le_expUp _ sM 64 (by positivity) hlt
  have heT_le : F (κE.toReal * (lawY forsTrees n 4 0 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees) ≤
      (expUp (t * (lawY forsTrees n 4 0 : ℚ) * scQ) sM 64 : ℝ) := by
    simp only [F, hscR]
    have hy_le : (lawY forsTrees n 4 0 : ℚ) ≤ (lawY forsTrees n 0 0 : ℚ) := by
      exact_mod_cast lawY_le_zero forsTrees n 4 0 hk4 (Nat.zero_le 4)
    have hlt : t * (lawY forsTrees n 4 0 : ℚ) * scQ < (2 : ℚ) ^ sM :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy_le ht.le) hscQ_nn).trans_lt htM
    simpa [Rat.cast_mul, Rat.cast_natCast] using exp_le_expUp _ sM 64 (by positivity) hlt
  have hdenR : ((2 ^ forsHeight : ℝ) ^ (n * forsTrees)) = (denQ : ℝ) := by simp [denQ]
  have hden_pos : (0 : ℝ) < denQ := by rw [← hdenR]; positivity
  calc _ ≤ (((((lawStates 4).map fun p =>
          (lawWt forsTrees forsHeight n p.1 p.2 : ℚ) * expUp (t * (lawY forsTrees n p.1 p.2 : ℚ) * scQ) sM 64).sum +
        (((2 ^ forsHeight) ^ (n * forsTrees) - lawMass forsTrees forsHeight n 4 : ℕ) : ℚ) *
          expUp (t * (lawY forsTrees n 4 0 : ℚ) * scQ) sM 64) / denQ : ℚ) : ℝ) := by
        rw [hdenR, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
        exact div_le_div_of_nonneg_right (add_le_add hs1_le (mul_le_mul_of_nonneg_left heT_le (Nat.cast_nonneg _))) hden_pos.le
    _ ≤ (classLawPosMGF digestBits totalHeight forsTrees forsHeight n sM t : ℝ) := by
        unfold classLawPosMGF; dsimp only; exact Rat.cast_le.2 (le_rup _ 64)

theorem quadNegDeficit_nonneg (D H k a var n : ℕ) (t : ℚ) :
    (0 : ℚ) ≤ quadNegDeficit D H k a var n t := by
  unfold quadNegDeficit
  by_cases hn0 : n = 0
  · rw [ite_eq_left hn0]
  · rw [ite_eq_right hn0]
    dsimp only
    split_ifs with hle
    · exact le_rfl
    · exact rdown_nonneg (le_of_not_ge hle) 64

theorem quadNegDeficit_sound [Params] (hk2 : 2 ≤ forsTrees) (var n : ℕ) (hn : n ≤ 255) (t : ℚ) (ht : 0 < t) :
    avgN (fun Ms => ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark var Ms).toReal)))) n 0 +
      ENNReal.ofReal (quadNegDeficit digestBits totalHeight forsTrees forsHeight var n t : ℝ) ≤ 1 := by
  have hle1 : avgN (fun Ms => ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark var Ms).toReal)))) n 0 ≤ 1 := by
    calc avgN (fun Ms => ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark var Ms).toReal)))) n 0
        ≤ avgN (fun _ => (1 : ℝ≥0∞)) n 0 := avgN_mono (fun Ms => by
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 (by
              have : 0 ≤ (t : ℝ) * (varMark var Ms).toReal := mul_nonneg (by exact_mod_cast ht.le) ENNReal.toReal_nonneg
              linarith))) n 0
      _ = 1 := avgN_const 1 n 0
  unfold quadNegDeficit
  by_cases hn0 : n = 0
  · rw [ite_eq_left hn0]; simpa using hle1
  · rw [ite_eq_right hn0]
    dsimp only
    split_ifs with hd
    · simpa using hle1
    · have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
      have hpw : ∀ Ms : Multiset (FTree → FLeaf),
          ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark var Ms).toReal))) + ENNReal.ofReal (t : ℝ) * varMark var Ms ≤
            1 + ENNReal.ofReal ((t : ℝ) ^ 2 / 2) * varMark var Ms ^ 2 := fun Ms => by
        have hz : 0 ≤ (t : ℝ) * (varMark var Ms).toReal := mul_nonneg ht0.le ENNReal.toReal_nonneg
        have hq := exp_neg_le_quad hz
        have hq' : Real.exp (-((t : ℝ) * (varMark var Ms).toReal)) + (t : ℝ) * (varMark var Ms).toReal ≤
            1 + ((t : ℝ) ^ 2 / 2) * (varMark var Ms).toReal ^ 2 := by
          have : ((t : ℝ) * (varMark var Ms).toReal) ^ 2 / 2 = ((t : ℝ) ^ 2 / 2) * (varMark var Ms).toReal ^ 2 := by ring
          linarith
        have hnt := varMark_ne_top var Ms
        calc ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark var Ms).toReal))) + ENNReal.ofReal (t : ℝ) * varMark var Ms
            = ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark var Ms).toReal)) + (t : ℝ) * (varMark var Ms).toReal) := by
              rw [ENNReal.ofReal_add (Real.exp_pos _).le hz, ENNReal.ofReal_mul ht0.le, ENNReal.ofReal_toReal hnt]
          _ ≤ ENNReal.ofReal (1 + ((t : ℝ) ^ 2 / 2) * (varMark var Ms).toReal ^ 2) := ENNReal.ofReal_le_ofReal hq'
          _ = 1 + ENNReal.ofReal ((t : ℝ) ^ 2 / 2) * varMark var Ms ^ 2 := by
              rw [ENNReal.ofReal_add zero_le_one (mul_nonneg (by positivity) (sq_nonneg _)),
                ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hnt]
      have havg : avgN (fun Ms => ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark var Ms).toReal)))) n 0 +
            ENNReal.ofReal (t : ℝ) * avgN (varMark var) n 0 ≤
          1 + ENNReal.ofReal ((t : ℝ) ^ 2 / 2) * avgN (fun Ms => varMark var Ms ^ 2) n 0 := by
        rw [← avgN_const_mul, ← avgN_add, ← avgN_const (U := FTree → FLeaf) 1 n 0, ← avgN_const_mul, ← avgN_add]
        exact avgN_mono hpw n 0
      set dQ : ℚ := t * varM1Lo digestBits totalHeight forsTrees forsHeight var n -
        (t * t / 2) * varM2Hi digestBits totalHeight forsTrees forsHeight var n
      have hd_pos : 0 ≤ dQ := le_of_not_ge hd
      have hrd_le : (rdown dQ 64 : ℝ) ≤ (dQ : ℝ) := by exact_mod_cast rdown_le dQ 64
      have hrd_nn : (0 : ℝ) ≤ rdown dQ 64 := by exact_mod_cast rdown_nonneg hd_pos 64
      have hm2_nn : (0 : ℝ) ≤ ((t : ℝ) ^ 2 / 2) * (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) :=
        mul_nonneg (by positivity) (by exact_mod_cast varM2Hi_nonneg digestBits totalHeight forsTrees forsHeight var n)
      have hsum_le : ENNReal.ofReal (rdown dQ 64 : ℝ) +
            ENNReal.ofReal (((t : ℝ) ^ 2 / 2) * (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ)) ≤
          ENNReal.ofReal (t : ℝ) * avgN (varMark var) n 0 := by
        calc _ = ENNReal.ofReal ((rdown dQ 64 : ℝ) + ((t : ℝ) ^ 2 / 2) * (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ)) :=
              (ENNReal.ofReal_add hrd_nn hm2_nn).symm
          _ ≤ ENNReal.ofReal ((t : ℝ) * (varM1Lo digestBits totalHeight forsTrees forsHeight var n : ℝ)) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hdR : (dQ : ℝ) = (t : ℝ) * (varM1Lo digestBits totalHeight forsTrees forsHeight var n : ℝ) -
                  ((t : ℝ) ^ 2 / 2) * (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) := by
                simp only [dQ, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, sq]
              linarith
          _ = ENNReal.ofReal (t : ℝ) * ENNReal.ofReal (varM1Lo digestBits totalHeight forsTrees forsHeight var n : ℝ) :=
              ENNReal.ofReal_mul ht0.le
          _ ≤ ENNReal.ofReal (t : ℝ) * avgN (varMark var) n 0 := mul_le_mul_right (varM1Lo_le_avgN var n) _
      have htot : (avgN (fun Ms => ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark var Ms).toReal)))) n 0 +
            ENNReal.ofReal (rdown dQ 64 : ℝ)) +
            ENNReal.ofReal (((t : ℝ) ^ 2 / 2) * (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ)) ≤
          1 + ENNReal.ofReal (((t : ℝ) ^ 2 / 2) * (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ)) := by
        calc _ = avgN (fun Ms => ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark var Ms).toReal)))) n 0 +
                (ENNReal.ofReal (rdown dQ 64 : ℝ) +
                  ENNReal.ofReal (((t : ℝ) ^ 2 / 2) * (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ))) := by ring
          _ ≤ avgN (fun Ms => ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark var Ms).toReal)))) n 0 +
                ENNReal.ofReal (t : ℝ) * avgN (varMark var) n 0 := add_le_add le_rfl hsum_le
          _ ≤ 1 + ENNReal.ofReal ((t : ℝ) ^ 2 / 2) * avgN (fun Ms => varMark var Ms ^ 2) n 0 := havg
          _ ≤ 1 + ENNReal.ofReal ((t : ℝ) ^ 2 / 2) *
                ENNReal.ofReal (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ) :=
              add_le_add le_rfl (mul_le_mul_right (avgN_varMark_sq_le hk2 var n hn) _)
          _ = 1 + ENNReal.ofReal (((t : ℝ) ^ 2 / 2) * (varM2Hi digestBits totalHeight forsTrees forsHeight var n : ℝ)) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 htot

theorem classLawNegMGF_sound [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    (n jE : ℕ) (hn2 : 2 ≤ n) (t : ℚ) (ht : 0 < t) :
    avgN (fun Ms => ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark 0 Ms).toReal)))) n 0 ≤
      ENNReal.ofReal (classLawNegMGF digestBits totalHeight forsTrees forsHeight n jE t : ℝ) := by
  set F : ℝ → ℝ := fun u => Real.exp (-((t : ℝ) * (2 : ℝ) ^ digestBits * u))
  have hF0 : ∀ u, 0 ≤ F u := fun _ => (Real.exp_pos _).le
  have hFa : Antitone F := fun u₁ u₂ hle =>
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hle (mul_nonneg (by exact_mod_cast ht.le) (by positivity))))
  have hfun : (fun Ms => ENNReal.ofReal (Real.exp (-((t : ℝ) * (varMark 0 Ms).toReal)))) =
      fun Ms => ENNReal.ofReal (F (κE.toReal * (yM Ms).toReal)) := by
    funext Ms; congr 3
    simp only [varMark, ↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
    have h2 := two_pow_mul_κE_toReal hHD
    calc (t : ℝ) * ((2 : ℝ) ^ (digestBits - totalHeight) * (yM Ms).toReal)
        = (t : ℝ) * (((2 : ℝ) ^ digestBits * κE.toReal) * (yM Ms).toReal) := by rw [h2]
      _ = (t : ℝ) * (2 : ℝ) ^ digestBits * (κE.toReal * (yM Ms).toReal) := by ring
  rw [hfun]
  refine (avgN_classLaw_antitone forsTrees forsHeight n 4 rfl rfl hn2 hk4 F hF0 hFa).trans (ENNReal.ofReal_le_ofReal ?_)
  set scQ : ℚ := (2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees
  set denQ : ℚ := ((2 ^ forsHeight : ℚ) ^ (n * forsTrees))
  have hscR : ∀ y : ℕ, (t : ℝ) * (2 : ℝ) ^ digestBits * (κE.toReal * (y : ℝ) / ((2 : ℝ) ^ forsHeight) ^ forsTrees) =
      ((t * (y : ℚ) * scQ : ℚ) : ℝ) := fun y => by
    have h2 := two_pow_mul_κE_toReal hHD
    simp only [scQ, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]
    have h1 : (t : ℝ) * (2 : ℝ) ^ digestBits * (κE.toReal * (y : ℝ) / ((2 : ℝ) ^ forsHeight) ^ forsTrees) =
        (t : ℝ) * (y : ℝ) * (((2 : ℝ) ^ digestBits * κE.toReal) / ((2 : ℝ) ^ forsHeight) ^ forsTrees) := by ring
    rw [h1, h2]
  have hs1_le : ((List.range 4).map fun w =>
      (lawWt forsTrees forsHeight n w 0 : ℝ) *
        F (κE.toReal * (lawY forsTrees n w 0 : ℝ) / (2 ^ forsHeight : ℝ) ^ forsTrees)).sum ≤
      (((List.range 4).map fun w =>
        (lawWt forsTrees forsHeight n w 0 : ℚ) / expLow (t * (lawY forsTrees n w 0 : ℚ) * scQ) jE 64).sum : ℚ) := by
    rw [Rat.cast_list_sum, List.map_map]
    refine List.Forall₂.sum_le_sum ?_
    rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro w _
    simp only [Function.comp_apply, Rat.cast_div, Rat.cast_natCast, F, hscR]
    have harg_nn : 0 ≤ t * (lawY forsTrees n w 0 : ℚ) * scQ := by unfold scQ; positivity
    have he1 : (1 : ℝ) ≤ (expLow (t * (lawY forsTrees n w 0 : ℚ) * scQ) jE 64 : ℝ) := by
      exact_mod_cast one_le_expLow _ jE 64 harg_nn
    have he2 := expLow_le (t * (lawY forsTrees n w 0 : ℚ) * scQ) jE 64 harg_nn
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) he2
  have hFzero : F 0 = 1 := by simp [F]
  have hdenR : ((2 ^ forsHeight : ℝ) ^ (n * forsTrees)) = (denQ : ℝ) := by simp [denQ]
  have hden_pos : (0 : ℝ) < denQ := by rw [← hdenR]; positivity
  calc _ ≤ (((((List.range 4).map fun w =>
          (lawWt forsTrees forsHeight n w 0 : ℚ) / expLow (t * (lawY forsTrees n w 0 : ℚ) * scQ) jE 64).sum +
        (((2 ^ forsHeight) ^ (n * forsTrees) - ((List.range 4).map fun w => lawWt forsTrees forsHeight n w 0).sum : ℕ) : ℚ)) /
        denQ : ℚ) : ℝ) := by
        rw [hFzero, mul_one, hdenR, Rat.cast_div, Rat.cast_add, Rat.cast_natCast]
        exact div_le_div_of_nonneg_right (add_le_add hs1_le le_rfl) hden_pos.le
    _ ≤ (classLawNegMGF digestBits totalHeight forsTrees forsHeight n jE t : ℝ) := by
        unfold classLawNegMGF; dsimp only; exact Rat.cast_le.2 (le_rup _ 64)

/-- Helper for `decide (k = 0) || (0 ≤ m && b ≤ m)` implying `avg^k ≤ ofReal (if k = 0 then 1 else m ^ k)`. -/
theorem mgf_pow_branch {a : ℝ≥0∞} {b m : ℚ} {k : ℕ}
    (hb : a ≤ ENNReal.ofReal (b : ℝ))
    (hok : (decide (k = 0) || (decide (0 ≤ m) && decide (b ≤ m))) = true) :
    a ^ k ≤ ENNReal.ofReal ((if k = 0 then (1 : ℚ) else m ^ k : ℚ) : ℝ) := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  · rw [ite_eq_right hk0]
    simp only [Bool.or_eq_true, decide_eq_true_eq, hk0, false_or, Bool.and_eq_true] at hok
    have h1 : a ≤ ENNReal.ofReal (m : ℝ) := hb.trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hok.2))
    rw [Rat.cast_pow, ENNReal.ofReal_pow (by exact_mod_cast hok.1)]
    exact pow_le_pow_left' h1 k

set_option maxHeartbeats 600000 in
theorem checkChernoff_sound [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    (hb32 : 2 ^ subtreeHeight < 2 ^ 32)
    (var : ℕ) {env : PoisEnvCert} (hp : PoisEnvProps env)
    {c : UCell} (hc : cellSum c ≤ 2 ^ subtreeHeight) (thr : ℚ) (isHinge : Bool) (ch : ChernoffCert)
    (hok : checkChernoff digestBits totalHeight subtreeHeight forsTrees forsHeight var env c thr isHinge ch = true) :
    (0 : ℚ) ≤ ch.val ∧
    (if isHinge then
      cellExpect (envMu env) c (fun d => (∑ l : Idx, varMark var (marksAt l d)) - ENNReal.ofReal (thr : ℝ)) ≤
        ENNReal.ofReal (ch.val : ℝ)
    else
      cellExpect (envMu env) c (fun d => if ENNReal.ofReal (thr : ℝ) < ∑ l : Idx, varMark var (marksAt l d) then 1 else 0) ≤
        ENNReal.ofReal (ch.val : ℝ)) := by
  have hk2 : 2 ≤ forsTrees := by omega
  unfold checkChernoff at hok
  rw [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨hval0, hbody⟩
  refine ⟨hval0, ?_⟩
  by_cases hm0 : ch.mode = 0
  · rw [ite_eq_left hm0] at hbody
    cases isHinge
    · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbody ⊢
      calc cellExpect (envMu env) c (fun d => if ENNReal.ofReal (thr : ℝ) < ∑ l : Idx, varMark var (marksAt l d) then 1 else 0)
          ≤ cellExpect (envMu env) c (fun _ => 1) := cellExpect_mono _ c fun d => by split_ifs <;> simp
        _ = 1 := cellExpect_const _ c 1
        _ ≤ ENNReal.ofReal (ch.val : ℝ) := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hbody)
    · simp only [↓reduceIte, decide_eq_true_eq] at hbody ⊢
      calc cellExpect (envMu env) c (fun d => (∑ l : Idx, varMark var (marksAt l d)) - ENNReal.ofReal (thr : ℝ))
          ≤ cellExpect (envMu env) c (fun d => ∑ l : Idx, varMark var (marksAt l d)) :=
            cellExpect_mono _ c fun _ => tsub_le_self
        _ ≤ ENNReal.ofReal (cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c : ℝ) :=
            cellExpect_varMark_le hp var hc
        _ ≤ ENNReal.ofReal (ch.val : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hbody)
  · rw [ite_eq_right hm0] at hbody
    by_cases hm1 : ch.mode = 1
    · rw [ite_eq_left hm1] at hbody
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbody
      rcases hbody with ⟨⟨⟨⟨⟨⟨⟨hokArgs, hmSm0⟩, hmSm_le⟩, hm6⟩, hm7⟩, hm8⟩, hm9⟩, hfin⟩
      rcases hokArgs with ⟨⟨⟨ht_pos, hthr_nn⟩, hargSm⟩, hargBig⟩
      have hargSm' : ∀ n < 6, ch.t * varMax digestBits totalHeight forsTrees forsHeight var n < (2 : ℚ) ^ ch.sM :=
        fun n hn => of_decide_eq_true (list_all_range_iff.1 hargSm n hn)
      set ψMGF : Multiset (FTree → FLeaf) → ℝ≥0∞ :=
        fun Ms => ENNReal.ofReal (Real.exp ((ch.t : ℝ) * (varMark var Ms).toReal))
      -- Bound `smAvg (envMu env) ψMGF ≤ ofReal ch.mSm`
      have hsm_le : smAvg (envMu env) ψMGF ≤ ENNReal.ofReal (ch.mSm : ℝ) := by
        unfold smAvg
        have hstep : ∀ n ∈ Finset.range 6, pCond (envMu env) n * avgN ψMGF n 0 ≤
            pCond (envMu env) n + ENNReal.ofReal (((env.pW.getD n 0 / env.pSmLo) *
              quadPosExcess digestBits totalHeight forsTrees forsHeight var n ch.sM ch.t : ℚ) : ℝ) := by
          intro n hn
          have hn6 : n < 6 := Finset.mem_range.1 hn
          have hq := quadPosExcess_sound hk2 var n ch.sM (by omega) ch.t ht_pos (hargSm' n hn6)
          have hpos : (0 : ℝ) < env.pSmLo := by exact_mod_cast hp.hpSmLo_pos
          have hpC : pCond (envMu env) n ≤ ENNReal.ofReal ((env.pW.getD n 0 / env.pSmLo : ℚ) : ℝ) := by
            unfold pCond; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos hpos]
            exact ENNReal.div_le_div (hp.hpW_ge n (by omega)) hp.hpSmLo
          calc pCond (envMu env) n * avgN ψMGF n 0
              ≤ pCond (envMu env) n * (1 + ENNReal.ofReal (quadPosExcess digestBits totalHeight forsTrees forsHeight var n ch.sM ch.t : ℝ)) :=
                mul_le_mul_right hq _
            _ = pCond (envMu env) n + pCond (envMu env) n *
                  ENNReal.ofReal (quadPosExcess digestBits totalHeight forsTrees forsHeight var n ch.sM ch.t : ℝ) := by rw [mul_add, mul_one]
            _ ≤ pCond (envMu env) n + ENNReal.ofReal ((env.pW.getD n 0 / env.pSmLo : ℚ) : ℝ) *
                  ENNReal.ofReal (quadPosExcess digestBits totalHeight forsTrees forsHeight var n ch.sM ch.t : ℝ) :=
                add_le_add le_rfl (mul_le_mul_left hpC _)
            _ = _ := by
                rw [← ENNReal.ofReal_mul (by rw [Rat.cast_div]; exact div_nonneg (by exact_mod_cast hp.hpW_nn n (by omega)) hpos.le),
                  Rat.cast_mul]
        calc ∑ n ∈ Finset.range 6, pCond (envMu env) n * avgN ψMGF n 0
            ≤ ∑ n ∈ Finset.range 6, (pCond (envMu env) n +
                ENNReal.ofReal (((env.pW.getD n 0 / env.pSmLo) *
                  quadPosExcess digestBits totalHeight forsTrees forsHeight var n ch.sM ch.t : ℚ) : ℝ)) :=
              Finset.sum_le_sum hstep
          _ = (∑ n ∈ Finset.range 6, pCond (envMu env) n) +
                ∑ n ∈ Finset.range 6, ENNReal.ofReal (((env.pW.getD n 0 / env.pSmLo) *
                  quadPosExcess digestBits totalHeight forsTrees forsHeight var n ch.sM ch.t : ℚ) : ℝ) :=
              Finset.sum_add_distrib
          _ = 1 + ENNReal.ofReal (((List.range 6).map fun n =>
                (env.pW.getD n 0 / env.pSmLo) * quadPosExcess digestBits totalHeight forsTrees forsHeight var n ch.sM ch.t).sum : ℚ) := by
              rw [sum_pCond, list_sum_range_eq_finset, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg]
              intro n hn
              have hn6 : n < 6 := Finset.mem_range.1 hn
              push_cast
              exact mul_nonneg (div_nonneg (by exact_mod_cast hp.hpW_nn n (by omega)) (by exact_mod_cast hp.hpSmLo_pos.le))
                (by exact_mod_cast quadPosExcess_nonneg var n ch.sM ch.t ht_pos.le (hargSm' n hn6))
          _ = ENNReal.ofReal ((1 + ((List.range 6).map fun n =>
                (env.pW.getD n 0 / env.pSmLo) * quadPosExcess digestBits totalHeight forsTrees forsHeight var n ch.sM ch.t).sum : ℚ) : ℝ) := by
              rw [Rat.cast_add, Rat.cast_one, ENNReal.ofReal_add zero_le_one (by
                rw [list_sum_range_eq_finset, Rat.cast_sum]
                exact Finset.sum_nonneg fun n hn => by
                  have hn6 : n < 6 := Finset.mem_range.1 hn
                  push_cast
                  exact mul_nonneg (div_nonneg (by exact_mod_cast hp.hpW_nn n (by omega)) (by exact_mod_cast hp.hpSmLo_pos.le))
                    (by exact_mod_cast quadPosExcess_nonneg var n ch.sM ch.t ht_pos.le (hargSm' n hn6))),
                ENNReal.ofReal_one]
          _ ≤ ENNReal.ofReal (ch.mSm : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hmSm_le)
      -- Bound `smAvg ^ (2^b - cellSum c) ≤ ofReal (powUpQ 64 ch.mSm (2^b - cellSum c))`
      have hsm_pow : smAvg (envMu env) ψMGF ^ (2 ^ subtreeHeight - cellSum c) ≤
          ENNReal.ofReal (powUpQ 64 ch.mSm (2 ^ subtreeHeight - cellSum c) : ℝ) := by
        have hnt : smAvg (envMu env) ψMGF ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsm_le
        have htoR : (smAvg (envMu env) ψMGF).toReal ≤ (ch.mSm : ℝ) := by
          have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsm_le
          rwa [ENNReal.toReal_ofReal (by exact_mod_cast hmSm0)] at h1
        rw [← ENNReal.ofReal_toReal hnt, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_le_ofReal (powUpQ_ge 64 ENNReal.toReal_nonneg htoR (by omega))
      -- Bound big-count MGFs `n = 6, 7, 8, 9`
      have hbig_bound : ∀ (n k : ℕ) (m : ℚ), 2 ≤ n → n ≤ 255 →
          (decide (k = 0) || decide (if var = 0 then ch.t * (lawY forsTrees n 0 0 : ℚ) *
              ((2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees) < (2 : ℚ) ^ ch.sM
            else ch.t * varMax digestBits totalHeight forsTrees forsHeight var n < (2 : ℚ) ^ ch.sM)) = true →
          (decide (k = 0) || (decide (0 ≤ m) && decide ((if var = 0 then classLawPosMGF digestBits totalHeight forsTrees forsHeight n ch.sM ch.t
            else 1 + quadPosExcess digestBits totalHeight forsTrees forsHeight var n ch.sM ch.t) ≤ m))) = true →
          avgN ψMGF n 0 ^ k ≤ ENNReal.ofReal ((if k = 0 then (1 : ℚ) else m ^ k : ℚ) : ℝ) := by
        intro n k m hn2 hn255 harg hm_ok
        by_cases hk0 : k = 0
        · subst hk0; simp
        · simp only [Bool.or_eq_true, decide_eq_true_eq, hk0, false_or] at harg
          refine mgf_pow_branch ?_ hm_ok
          split_ifs at harg ⊢ with hv0
          · subst hv0; exact classLawPosMGF_sound hHD hk4 n ch.sM hn2 ch.t ht_pos harg
          · refine (quadPosExcess_sound hk2 var n ch.sM hn255 ch.t ht_pos harg).trans (le_of_eq ?_)
            rw [Rat.cast_add, Rat.cast_one, ENNReal.ofReal_add zero_le_one
              (by exact_mod_cast quadPosExcess_nonneg var n ch.sM ch.t ht_pos.le harg), ENNReal.ofReal_one]
      have ⟨harg6, harg7, harg8, harg9⟩ :
          (decide (c.1 = 0) || decide (if var = 0 then ch.t * (lawY forsTrees 6 0 0 : ℚ) *
              ((2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees) < (2 : ℚ) ^ ch.sM
            else ch.t * varMax digestBits totalHeight forsTrees forsHeight var 6 < (2 : ℚ) ^ ch.sM)) = true ∧
          (decide (c.2.1 = 0) || decide (if var = 0 then ch.t * (lawY forsTrees 7 0 0 : ℚ) *
              ((2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees) < (2 : ℚ) ^ ch.sM
            else ch.t * varMax digestBits totalHeight forsTrees forsHeight var 7 < (2 : ℚ) ^ ch.sM)) = true ∧
          (decide (c.2.2.1 = 0) || decide (if var = 0 then ch.t * (lawY forsTrees 8 0 0 : ℚ) *
              ((2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees) < (2 : ℚ) ^ ch.sM
            else ch.t * varMax digestBits totalHeight forsTrees forsHeight var 8 < (2 : ℚ) ^ ch.sM)) = true ∧
          (decide (c.2.2.2 = 0) || decide (if var = 0 then ch.t * (lawY forsTrees 9 0 0 : ℚ) *
              ((2 : ℚ) ^ (digestBits - totalHeight) / (2 ^ forsHeight : ℚ) ^ forsTrees) < (2 : ℚ) ^ ch.sM
            else ch.t * varMax digestBits totalHeight forsTrees forsHeight var 9 < (2 : ℚ) ^ ch.sM)) = true := by
        split_ifs at hargBig with hv0
        · simp only [hv0, ↓reduceIte, Bool.and_eq_true] at hargBig ⊢
          rcases hargBig with ⟨⟨⟨h6, h7⟩, h8⟩, h9⟩; exact ⟨h6, h7, h8, h9⟩
        · simp only [hv0, ↓reduceIte, Bool.and_eq_true] at hargBig ⊢
          rcases hargBig with ⟨⟨⟨h6, h7⟩, h8⟩, h9⟩; exact ⟨h6, h7, h8, h9⟩
      have h6 := hbig_bound 6 c.1 ch.m6 (by norm_num) (by norm_num) harg6 (by simpa using hm6)
      have h7 := hbig_bound 7 c.2.1 ch.m7 (by norm_num) (by norm_num) harg7 (by simpa using hm7)
      have h8 := hbig_bound 8 c.2.2.1 ch.m8 (by norm_num) (by norm_num) harg8 (by simpa using hm8)
      have h9 := hbig_bound 9 c.2.2.2 ch.m9 (by norm_num) (by norm_num) harg9 (by simpa using hm9)
      -- Combine product of MGFs
      set mgfQ : ℚ := (if c.1 = 0 then 1 else ch.m6 ^ c.1) *
        (if c.2.1 = 0 then 1 else ch.m7 ^ c.2.1) *
        (if c.2.2.1 = 0 then 1 else ch.m8 ^ c.2.2.1) *
        (if c.2.2.2 = 0 then 1 else ch.m9 ^ c.2.2.2) *
        powUpQ 64 ch.mSm (2 ^ subtreeHeight - cellSumQ c)
      have hm_nn : ∀ {k : ℕ} {m b : ℚ}, (decide (k = 0) || (decide (0 ≤ m) && decide (b ≤ m))) = true →
          (0 : ℝ) ≤ ((if k = 0 then (1 : ℚ) else m ^ k : ℚ) : ℝ) := by
        intro k m b hok'
        by_cases hk0 : k = 0
        · subst hk0; simp
        · rw [ite_eq_right hk0]; simp only [Bool.or_eq_true, decide_eq_true_eq, hk0, false_or, Bool.and_eq_true] at hok'
          rw [Rat.cast_pow]; exact pow_nonneg (by exact_mod_cast hok'.1) k
      have hmgf_prod : avgN ψMGF 6 0 ^ c.1 * avgN ψMGF 7 0 ^ c.2.1 * avgN ψMGF 8 0 ^ c.2.2.1 *
          avgN ψMGF 9 0 ^ c.2.2.2 * smAvg (envMu env) ψMGF ^ (2 ^ subtreeHeight - cellSum c) ≤
          ENNReal.ofReal (mgfQ : ℝ) := by
        have h1 := mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' h6 h7) h8) h9) hsm_pow
        refine h1.trans (le_of_eq ?_)
        have h6n := hm_nn hm6; have h7n := hm_nn hm7; have h8n := hm_nn hm8; have h9n := hm_nn hm9
        simp only [mgfQ, cellSumQ, cellSum]
        rw [← ENNReal.ofReal_mul h6n, ← ENNReal.ofReal_mul (mul_nonneg h6n h7n),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg h6n h7n) h8n),
          ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg h6n h7n) h8n) h9n)]
        congr 1; simp only [Rat.cast_mul]
      have ht0R : (0 : ℝ) < ch.t := by exact_mod_cast ht_pos
      have hthrR : (0 : ℝ) ≤ thr := by exact_mod_cast hthr_nn
      cases isHinge
      · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hfin ⊢
        refine (cellExpect_prob_pos (envMu env) c hc (varMark var) (varMark_ne_top var) ht0R hthrR).trans ?_
        refine (mul_le_mul_right hmgf_prod _).trans ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have he1 : (1 : ℝ) ≤ (expLow (ch.t * thr) ch.jE 64 : ℝ) := by
          exact_mod_cast one_le_expLow (ch.t * thr) ch.jE 64 (mul_nonneg ht_pos.le hthr_nn)
        have he2 : (expLow (ch.t * thr) ch.jE 64 : ℝ) ≤ Real.exp ((ch.t : ℝ) * (thr : ℝ)) := by
          simpa [Rat.cast_mul] using expLow_le (ch.t * thr) ch.jE 64 (mul_nonneg ht_pos.le hthr_nn)
        have hmgf_nn : (0 : ℝ) ≤ mgfQ := by
          have := (ENNReal.ofReal_pos.2 (by positivity : (0 : ℝ) < 1))
          have h0 : (0 : ℝ) ≤ (powUpQ 64 ch.mSm (2 ^ subtreeHeight - cellSumQ c) : ℝ) :=
            (pow_nonneg ENNReal.toReal_nonneg _).trans (powUpQ_ge 64 ENNReal.toReal_nonneg
              (by have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsm_le; rwa [ENNReal.toReal_ofReal (by exact_mod_cast hmSm0)] at h1)
              (by unfold cellSumQ; omega))
          simp only [mgfQ, Rat.cast_mul]
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hm_nn hm6) (hm_nn hm7)) (hm_nn hm8)) (hm_nn hm9)) h0
        have hfinR : (mgfQ : ℝ) ≤ (ch.val : ℝ) * (expLow (ch.t * thr) ch.jE 64 : ℝ) := by exact_mod_cast hfin
        rw [neg_mul, Real.exp_neg, ← div_eq_inv_mul]
        calc (mgfQ : ℝ) / Real.exp ((ch.t : ℝ) * (thr : ℝ))
            ≤ (mgfQ : ℝ) / (expLow (ch.t * thr) ch.jE 64 : ℝ) := div_le_div_of_nonneg_left hmgf_nn (by linarith) he2
          _ ≤ (ch.val : ℝ) := (div_le_iff₀ (by linarith)).2 hfinR
      · simp only [↓reduceIte, decide_eq_true_eq] at hfin ⊢
        refine (cellExpect_hinge_pos (envMu env) c hc (varMark var) (varMark_ne_top var) ht0R hthrR).trans ?_
        refine (mul_le_mul_right hmgf_prod _).trans ?_
        rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le ht0R.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        have harg_nn : 0 ≤ ch.t * thr + 1 := by nlinarith [mul_nonneg ht_pos.le hthr_nn]
        have he1 : (1 : ℝ) ≤ (expLow (ch.t * thr + 1) ch.jE 64 : ℝ) := by exact_mod_cast one_le_expLow _ ch.jE 64 harg_nn
        have he2 : (expLow (ch.t * thr + 1) ch.jE 64 : ℝ) ≤ Real.exp ((ch.t : ℝ) * (thr : ℝ) + 1) := by
          simpa [Rat.cast_add, Rat.cast_mul, Rat.cast_one] using expLow_le (ch.t * thr + 1) ch.jE 64 harg_nn
        have hmgf_nn : (0 : ℝ) ≤ mgfQ := by
          have h0 : (0 : ℝ) ≤ (powUpQ 64 ch.mSm (2 ^ subtreeHeight - cellSumQ c) : ℝ) :=
            (pow_nonneg ENNReal.toReal_nonneg _).trans (powUpQ_ge 64 ENNReal.toReal_nonneg
              (by have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsm_le; rwa [ENNReal.toReal_ofReal (by exact_mod_cast hmSm0)] at h1)
              (by unfold cellSumQ; omega))
          simp only [mgfQ, Rat.cast_mul]
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hm_nn hm6) (hm_nn hm7)) (hm_nn hm8)) (hm_nn hm9)) h0
        have hfinR : (mgfQ : ℝ) ≤ (ch.val : ℝ) * (ch.t : ℝ) * (expLow (ch.t * thr + 1) ch.jE 64 : ℝ) := by exact_mod_cast hfin
        have hexp_eq : Real.exp (-(ch.t : ℝ) * (thr : ℝ) - 1) / (ch.t : ℝ) * (mgfQ : ℝ) =
            (mgfQ : ℝ) / ((ch.t : ℝ) * Real.exp ((ch.t : ℝ) * (thr : ℝ) + 1)) := by
          rw [show -(ch.t : ℝ) * (thr : ℝ) - 1 = -((ch.t : ℝ) * (thr : ℝ) + 1) by ring, Real.exp_neg]
          field_simp [ht0R.ne', (Real.exp_pos _).ne']
        rw [hexp_eq]
        calc (mgfQ : ℝ) / ((ch.t : ℝ) * Real.exp ((ch.t : ℝ) * (thr : ℝ) + 1))
            ≤ (mgfQ : ℝ) / ((ch.t : ℝ) * (expLow (ch.t * thr + 1) ch.jE 64 : ℝ)) :=
              div_le_div_of_nonneg_left hmgf_nn (by positivity) (mul_le_mul_of_nonneg_left he2 ht0R.le)
          _ ≤ (ch.val : ℝ) := by rw [div_le_iff₀ (by positivity)]; linarith
    · rw [ite_eq_right hm1] at hbody
      by_cases hm2 : (decide (ch.mode = 2) && isHinge) = true
      · rw [ite_eq_left hm2] at hbody
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hm2
        rcases hm2 with ⟨_, rfl⟩
        simp only [↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hbody ⊢
        rcases hbody with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht_pos, hthr_nn⟩, hmSm0⟩, hmSm_le⟩, hm6⟩, hm7⟩, hm8⟩, hm9⟩, hneg0⟩, htt_lt⟩, hneg_le⟩, htot_le⟩
        set ψMGF : Multiset (FTree → FLeaf) → ℝ≥0∞ :=
          fun Ms => ENNReal.ofReal (Real.exp (-((ch.t : ℝ) * (varMark var Ms).toReal)))
        -- Bound `smAvg (envMu env) ψMGF ≤ ofReal ch.mSm`
        have hsm_le : smAvg (envMu env) ψMGF ≤ ENNReal.ofReal (ch.mSm : ℝ) := by
          unfold smAvg
          have hstep : ∀ n ∈ Finset.range 6, pCond (envMu env) n * avgN ψMGF n 0 +
              ENNReal.ofReal (((env.pWLo.getD n 0 / env.pSmHi) *
                quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t : ℚ) : ℝ) ≤
              pCond (envMu env) n := by
            intro n hn
            have hn6 : n < 6 := Finset.mem_range.1 hn
            have hq := quadNegDeficit_sound hk2 var n (by omega) ch.t ht_pos
            have hpC : ENNReal.ofReal ((env.pWLo.getD n 0 / env.pSmHi : ℚ) : ℝ) ≤ pCond (envMu env) n := by
              unfold pCond; rw [Rat.cast_div, ENNReal.ofReal_div_of_pos hp.hpSmHi_pos]
              exact ENNReal.div_le_div (hp.hpWLo_le n (by omega)) hp.hpSmHi
            calc pCond (envMu env) n * avgN ψMGF n 0 +
                  ENNReal.ofReal (((env.pWLo.getD n 0 / env.pSmHi) *
                    quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t : ℚ) : ℝ)
                = pCond (envMu env) n * avgN ψMGF n 0 +
                    ENNReal.ofReal ((env.pWLo.getD n 0 / env.pSmHi : ℚ) : ℝ) *
                    ENNReal.ofReal (quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t : ℝ) := by
                  rw [Rat.cast_mul, ENNReal.ofReal_mul (by
                    rw [Rat.cast_div]; exact div_nonneg (by exact_mod_cast hp.hpWLo_nn n (by omega)) hp.hpSmHi_pos.le)]
              _ ≤ pCond (envMu env) n * avgN ψMGF n 0 + pCond (envMu env) n *
                    ENNReal.ofReal (quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t : ℝ) :=
                  add_le_add le_rfl (mul_le_mul_left hpC _)
              _ = pCond (envMu env) n * (avgN ψMGF n 0 +
                    ENNReal.ofReal (quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t : ℝ)) := by rw [mul_add]
              _ ≤ pCond (envMu env) n * 1 := mul_le_mul_right hq _
              _ = pCond (envMu env) n := mul_one _
          have hsum_add : (∑ n ∈ Finset.range 6, pCond (envMu env) n * avgN ψMGF n 0) +
                ENNReal.ofReal (((List.range 6).map fun n =>
                  (env.pWLo.getD n 0 / env.pSmHi) * quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t).sum : ℚ) ≤ 1 := by
            rw [list_sum_range_eq_finset, Rat.cast_sum, ENNReal.ofReal_sum_of_nonneg, ← Finset.sum_add_distrib]
            · exact (Finset.sum_le_sum hstep).trans (le_of_eq (sum_pCond (envMu env)))
            · intro n hn
              have hn6 : n < 6 := Finset.mem_range.1 hn
              push_cast
              exact mul_nonneg (div_nonneg (by exact_mod_cast hp.hpWLo_nn n (by omega)) hp.hpSmHi_pos.le)
                (by exact_mod_cast quadNegDeficit_nonneg digestBits totalHeight forsTrees forsHeight var n ch.t)
          have hdef_nn : (0 : ℝ) ≤ (((List.range 6).map fun n =>
              (env.pWLo.getD n 0 / env.pSmHi) * quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t).sum : ℚ) := by
            rw [list_sum_range_eq_finset, Rat.cast_sum]
            exact Finset.sum_nonneg fun n hn => by
              have hn6 : n < 6 := Finset.mem_range.1 hn
              push_cast
              exact mul_nonneg (div_nonneg (by exact_mod_cast hp.hpWLo_nn n (by omega)) hp.hpSmHi_pos.le)
                (by exact_mod_cast quadNegDeficit_nonneg digestBits totalHeight forsTrees forsHeight var n ch.t)
          calc ∑ n ∈ Finset.range 6, pCond (envMu env) n * avgN ψMGF n 0
              ≤ 1 - ENNReal.ofReal (((List.range 6).map fun n =>
                  (env.pWLo.getD n 0 / env.pSmHi) * quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t).sum : ℚ) :=
                ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hsum_add
            _ = ENNReal.ofReal (1 - (((List.range 6).map fun n =>
                  (env.pWLo.getD n 0 / env.pSmHi) * quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t).sum : ℚ)) := by
                rw [ENNReal.ofReal_sub 1 hdef_nn, ENNReal.ofReal_one]
            _ ≤ ENNReal.ofReal (ch.mSm : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hmSm_le)
        have hsm_pow : smAvg (envMu env) ψMGF ^ (2 ^ subtreeHeight - cellSum c) ≤
            ENNReal.ofReal (powUpQ 64 ch.mSm (2 ^ subtreeHeight - cellSum c) : ℝ) := by
          have hnt : smAvg (envMu env) ψMGF ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsm_le
          have htoR : (smAvg (envMu env) ψMGF).toReal ≤ (ch.mSm : ℝ) := by
            have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsm_le
            rwa [ENNReal.toReal_ofReal (by exact_mod_cast hmSm0)] at h1
          rw [← ENNReal.ofReal_toReal hnt, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
          exact ENNReal.ofReal_le_ofReal (powUpQ_ge 64 ENNReal.toReal_nonneg htoR (by omega))
        have hbig_bound : ∀ (n k : ℕ) (m : ℚ), 2 ≤ n → n ≤ 255 →
            (decide (k = 0) || (decide (0 ≤ m) && decide ((if var = 0 then classLawNegMGF digestBits totalHeight forsTrees forsHeight n ch.jE ch.t
              else 1 - quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t) ≤ m))) = true →
            avgN ψMGF n 0 ^ k ≤ ENNReal.ofReal ((if k = 0 then (1 : ℚ) else m ^ k : ℚ) : ℝ) := by
          intro n k m hn2 hn255 hm_ok
          refine mgf_pow_branch ?_ hm_ok
          split_ifs with hv0
          · subst hv0; exact classLawNegMGF_sound hHD hk4 n ch.jE hn2 ch.t ht_pos
          · have hq := quadNegDeficit_sound hk2 var n hn255 ch.t ht_pos
            have hnn : (0 : ℝ) ≤ quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t := by
              exact_mod_cast quadNegDeficit_nonneg digestBits totalHeight forsTrees forsHeight var n ch.t
            calc avgN ψMGF n 0
                ≤ 1 - ENNReal.ofReal (quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t : ℝ) :=
                  ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hq
              _ = ENNReal.ofReal ((1 - quadNegDeficit digestBits totalHeight forsTrees forsHeight var n ch.t : ℚ) : ℝ) := by
                  rw [Rat.cast_sub, Rat.cast_one, ENNReal.ofReal_sub 1 hnn, ENNReal.ofReal_one]
        have h6 := hbig_bound 6 c.1 ch.m6 (by norm_num) (by norm_num) (by simpa using hm6)
        have h7 := hbig_bound 7 c.2.1 ch.m7 (by norm_num) (by norm_num) (by simpa using hm7)
        have h8 := hbig_bound 8 c.2.2.1 ch.m8 (by norm_num) (by norm_num) (by simpa using hm8)
        have h9 := hbig_bound 9 c.2.2.2 ch.m9 (by norm_num) (by norm_num) (by simpa using hm9)
        set mgfQ : ℚ := (if c.1 = 0 then 1 else ch.m6 ^ c.1) *
          (if c.2.1 = 0 then 1 else ch.m7 ^ c.2.1) *
          (if c.2.2.1 = 0 then 1 else ch.m8 ^ c.2.2.1) *
          (if c.2.2.2 = 0 then 1 else ch.m9 ^ c.2.2.2) *
          powUpQ 64 ch.mSm (2 ^ subtreeHeight - cellSumQ c)
        have hm_nn : ∀ {k : ℕ} {m b : ℚ}, (decide (k = 0) || (decide (0 ≤ m) && decide (b ≤ m))) = true →
            (0 : ℝ) ≤ ((if k = 0 then (1 : ℚ) else m ^ k : ℚ) : ℝ) := by
          intro k m b hok'
          by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [ite_eq_right hk0]; simp only [Bool.or_eq_true, decide_eq_true_eq, hk0, false_or, Bool.and_eq_true] at hok'
            rw [Rat.cast_pow]; exact pow_nonneg (by exact_mod_cast hok'.1) k
        have hmgf_prod : avgN ψMGF 6 0 ^ c.1 * avgN ψMGF 7 0 ^ c.2.1 * avgN ψMGF 8 0 ^ c.2.2.1 *
            avgN ψMGF 9 0 ^ c.2.2.2 * smAvg (envMu env) ψMGF ^ (2 ^ subtreeHeight - cellSum c) ≤
            ENNReal.ofReal (mgfQ : ℝ) := by
          have h1 := mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' h6 h7) h8) h9) hsm_pow
          refine h1.trans (le_of_eq ?_)
          have h6n := hm_nn hm6; have h7n := hm_nn hm7; have h8n := hm_nn hm8; have h9n := hm_nn hm9
          simp only [mgfQ, cellSumQ, cellSum]
          rw [← ENNReal.ofReal_mul h6n, ← ENNReal.ofReal_mul (mul_nonneg h6n h7n),
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg h6n h7n) h8n),
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg h6n h7n) h8n) h9n)]
          congr 1; simp only [Rat.cast_mul]
        have ht0R : (0 : ℝ) < ch.t := by exact_mod_cast ht_pos
        have hthrR : (0 : ℝ) ≤ thr := by exact_mod_cast hthr_nn
        have hmgf_nn : (0 : ℝ) ≤ mgfQ := by
          have h0 : (0 : ℝ) ≤ (powUpQ 64 ch.mSm (2 ^ subtreeHeight - cellSumQ c) : ℝ) :=
            (pow_nonneg ENNReal.toReal_nonneg _).trans (powUpQ_ge 64 ENNReal.toReal_nonneg
              (by have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsm_le; rwa [ENNReal.toReal_ofReal (by exact_mod_cast hmSm0)] at h1)
              (by unfold cellSumQ; omega))
          simp only [mgfQ, Rat.cast_mul]
          exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hm_nn hm6) (hm_nn hm7)) (hm_nn hm8)) (hm_nn hm9)) h0
        have hneg_bd : ENNReal.ofReal (Real.exp ((ch.t : ℝ) * (thr : ℝ) - 1) / (ch.t : ℝ)) * ENNReal.ofReal (mgfQ : ℝ) ≤
            ENNReal.ofReal (ch.negVal : ℝ) := by
          rw [← ENNReal.ofReal_mul (div_nonneg (Real.exp_pos _).le ht0R.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          have heUp : Real.exp ((ch.t : ℝ) * (thr : ℝ)) ≤ (expUp (ch.t * thr) ch.sM 64 : ℝ) := by
            simpa [Rat.cast_mul] using exp_le_expUp (ch.t * thr) ch.sM 64 (mul_nonneg ht_pos.le hthr_nn) htt_lt
          have heLo : (eLowQ : ℝ) ≤ Real.exp 1 := eLowQ_le
          have heLo_pos : (0 : ℝ) < eLowQ := by unfold eLowQ; norm_num
          have hnegR : (expUp (ch.t * thr) ch.sM 64 : ℝ) * (mgfQ : ℝ) ≤ (ch.negVal : ℝ) * (ch.t : ℝ) * (eLowQ : ℝ) := by
            exact_mod_cast hneg_le
          have hexp_eq : Real.exp ((ch.t : ℝ) * (thr : ℝ) - 1) / (ch.t : ℝ) * (mgfQ : ℝ) =
              Real.exp ((ch.t : ℝ) * (thr : ℝ)) * (mgfQ : ℝ) / ((ch.t : ℝ) * Real.exp 1) := by
            rw [Real.exp_sub]; field_simp [ht0R.ne', (Real.exp_pos 1).ne']
          rw [hexp_eq]
          calc Real.exp ((ch.t : ℝ) * (thr : ℝ)) * (mgfQ : ℝ) / ((ch.t : ℝ) * Real.exp 1)
              ≤ (expUp (ch.t * thr) ch.sM 64 : ℝ) * (mgfQ : ℝ) / ((ch.t : ℝ) * (eLowQ : ℝ)) :=
                div_le_div₀ (mul_nonneg ((Real.exp_pos _).le.trans heUp) hmgf_nn)
                  (mul_le_mul_of_nonneg_right heUp hmgf_nn) (by positivity)
                  (mul_le_mul_of_nonneg_left heLo ht0R.le)
            _ ≤ (ch.negVal : ℝ) := by rw [div_le_iff₀ (by positivity)]; linarith
        have hhinge := cellExpect_hinge_neg (envMu env) c hc (varMark var) (varMark_ne_top var) ht0R hthrR
        have hψ_eq : (fun Xs => ENNReal.ofReal (Real.exp (-(ch.t : ℝ) * (varMark var Xs).toReal))) = ψMGF := by
          funext Xs; dsimp only [ψMGF]; congr 2; ring
        rw [hψ_eq] at hhinge
        refine hhinge.trans ?_
        set diffQ : ℚ := if cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c ≤ thr then (0 : ℚ)
            else cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c - thr
        have hmean_sub : cellExpect (envMu env) c (fun d => ∑ l : Idx, varMark var (marksAt l d)) - ENNReal.ofReal (thr : ℝ) ≤
            ENNReal.ofReal (diffQ : ℝ) := by
          refine (tsub_le_tsub_right (cellExpect_varMark_le hp var hc) _).trans ?_
          rw [← ENNReal.ofReal_sub _ hthrR]
          dsimp only [diffQ]
          split_ifs with hle
          · rw [Rat.cast_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
            have : (cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c : ℝ) ≤ thr := by exact_mod_cast hle
            linarith
          · rw [Rat.cast_sub]
        have hdif_nn : (0 : ℝ) ≤ (diffQ : ℝ) := by
          dsimp only [diffQ]
          split_ifs with hle
          · simp
          · have : (thr : ℝ) < cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight var env c := by exact_mod_cast lt_of_not_ge hle
            rw [Rat.cast_sub]; linarith
        refine (add_le_add hmean_sub ((mul_le_mul_right hmgf_prod _).trans hneg_bd)).trans ?_
        rw [← ENNReal.ofReal_add hdif_nn (by exact_mod_cast hneg0), ← Rat.cast_add]
        exact ENNReal.ofReal_le_ofReal (by exact_mod_cast htot_le)
      · rw [ite_eq_right hm2] at hbody; simp at hbody

theorem checkHingeTable_sound [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    (hb32 : 2 ^ subtreeHeight < 2 ^ 32)
    (var : ℕ) {env : PoisEnvCert} (hp : PoisEnvProps env) (tab : HingeTableCert)
    (hok : checkHingeTable digestBits totalHeight subtreeHeight forsTrees forsHeight var env tab = true) :
    (0 : ℚ) ≤ tab.thr ∧ tab.certs.length = env.cells.length ∧
    ∀ i < env.cells.length,
      let ch := tab.certs.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
      (0 : ℚ) ≤ ch.val ∧
      cellExpect (envMu env) (env.cells.getD i (0, 0, 0, 0))
        (fun d => (∑ l : Idx, varMark var (marksAt l d)) - ENNReal.ofReal (tab.thr : ℝ)) ≤
        ENNReal.ofReal (ch.val : ℝ) := by
  unfold checkHingeTable at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hthr0, hlen⟩, hall⟩
  refine ⟨hthr0, hlen, fun i hi => ?_⟩
  have hci := list_all_range_iff.1 hall i hi
  have hc_sum : cellSum (env.cells.getD i (0, 0, 0, 0)) ≤ 2 ^ subtreeHeight := by
    rw [List.getD_eq_getElem _ _ hi]; exact hp.hcells_sum _ (List.getElem_mem hi)
  simpa using checkChernoff_sound hHD hk4 hb32 var hp hc_sum tab.thr true _ hci

theorem checkDeltaCand_sound [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    (hb32 : 2 ^ subtreeHeight < 2 ^ 32) (hnb : neighborBound + 1 = 1261)
    {envD : PoisEnvCert} (hpD : PoisEnvProps envD) (dc : DeltaCandCert)
    (hok : checkDeltaCand digestBits totalHeight subtreeHeight forsTrees forsHeight envD dc = true) :
    dc.cellIdx < envD.cells.length ∧
    (0 : ℚ) < dc.m0 ∧ (1 / (2 : ℚ) ^ 100 ≤ dc.rEff) ∧ dc.rEff ≤ 1 ∧
    dc.rEff / dc.m0 ≤ (2 : ℚ) ^ digestBits ∧ (0 : ℚ) ≤ dc.mNet ∧
    ∀ {x : ℕ} {s_cap B_min expF : ℝ≥0∞},
      1 ≤ x → (x : ℝ) < spaceReal →
      B_min ≤ budget 0 x → B_min ≠ ⊤ →
      ENNReal.ofReal (dc.rEff : ℝ) * B_min ≤ s_cap →
      expF ≤ 1 →
      expF ≤ 1 - (1 - ENNReal.ofReal ((dc.rEff / dc.m0 : ℚ) : ℝ) * ν) ^ (x - 1) →
      B_min * ENNReal.ofReal (dc.mNet : ℝ) * expF ≤
        cellExpect (envMu envD) (envD.cells.getD dc.cellIdx (0, 0, 0, 0))
          (fun d => bellmanDelta s_cap B_min x (price d) (priceNear d)) := by
  unfold checkDeltaCand at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, hpLo0⟩, hwLo0⟩, hz0cap⟩, hz0pos⟩, hrLo⟩, hrHi⟩, hm0pos⟩, hm0eq⟩, hrdiv⟩, hmNet0⟩,
    heP_ok⟩, heZ_ok⟩, hpCut_ok⟩, hmNet_le⟩
  refine ⟨hidx, hm0pos, hrLo, hrHi, hrdiv, hmNet0, ?_⟩
  intro x s_cap B_min expF hx1 hx hB_le hB_nt hr_cap hexp1 hexp
  set c := envD.cells.getD dc.cellIdx (0, 0, 0, 0)
  have hc_sum : cellSum c ≤ 2 ^ subtreeHeight := by
    rw [show c = envD.cells[dc.cellIdx]'hidx from List.getD_eq_getElem _ _ hidx]
    exact hpD.hcells_sum _ (List.getElem_mem hidx)
  have ⟨heP0, heP⟩ := checkChernoff_sound hHD hk4 hb32 0 hpD hc_sum dc.pLo true dc.eP heP_ok
  have ⟨heZ0, heZ⟩ := checkChernoff_sound hHD hk4 hb32 2 hpD hc_sum dc.z0 true dc.eZ heZ_ok
  have ⟨hpCut0, hpCut⟩ := checkChernoff_sound hHD hk4 hb32 0 hpD hc_sum (2 - dc.rEff) false dc.pCut hpCut_ok
  simp only [↓reduceIte, Bool.false_eq_true] at heP heZ hpCut
  set S_e : ℝ≥0∞ := ((2 ^ digestBits : ℕ) : ℝ≥0∞)
  have hS_pos : S_e ≠ 0 := by positivity
  have hS_nt : S_e ≠ ⊤ := ENNReal.natCast_ne_top _
  have hν_eq : ν = S_e⁻¹ := by unfold ν S_e; push_cast; rfl
  have hS_mul_ν : S_e * ν = 1 := by rw [hν_eq, ENNReal.mul_inv_cancel hS_pos hS_nt]
  set P_lo : ℝ≥0∞ := ENNReal.ofReal (dc.pLo : ℝ) * ν
  set w_lo : ℝ≥0∞ := ENNReal.ofReal ((2 - dc.pLo : ℚ) : ℝ) * ν
  set Z0 : ℝ≥0∞ := ENNReal.ofReal (dc.z0 : ℝ) * ν
  set r_eff : ℝ≥0∞ := ENNReal.ofReal (dc.rEff : ℝ)
  have hPw : P_lo + w_lo = 2 * ν := by
    rw [← add_mul, ← ENNReal.ofReal_add (by exact_mod_cast hpLo0) (by exact_mod_cast hwLo0.le)]
    have : (dc.pLo : ℝ) + ((2 - dc.pLo : ℚ) : ℝ) = 2 := by push_cast; ring
    rw [this]; norm_num
  have hw_pos : 0 < w_lo := ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by exact_mod_cast hwLo0)).ne' (by rw [hν_eq]; exact ENNReal.inv_ne_zero.2 hS_nt)
  have hw_nt : w_lo ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by rw [hν_eq]; exact ENNReal.inv_ne_top.2 hS_pos)
  have hZ0_pos : 0 < Z0 := ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by exact_mod_cast hz0pos)).ne' (by rw [hν_eq]; exact ENNReal.inv_ne_zero.2 hS_nt)
  have hZ0_nt : Z0 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by rw [hν_eq]; exact ENNReal.inv_ne_top.2 hS_pos)
  have hZ0_cap : ((neighborBound + 1 : ℕ) : ℝ≥0∞) * w_lo ≤ Z0 := by
    rw [hnb]
    calc ((1261 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ((2 - dc.pLo : ℚ) : ℝ) * ν)
        = (ENNReal.ofReal (1261 : ℝ) * ENNReal.ofReal ((2 - dc.pLo : ℚ) : ℝ)) * ν := by norm_num; ring
      _ = ENNReal.ofReal (1261 * ((2 - dc.pLo : ℚ) : ℝ)) * ν := by rw [← ENNReal.ofReal_mul (by norm_num)]
      _ ≤ ENNReal.ofReal (dc.z0 : ℝ) * ν := mul_le_mul_left (ENNReal.ofReal_le_ofReal (by
            have h1 : ((1261 * (2 - dc.pLo) : ℚ) : ℝ) ≤ (dc.z0 : ℝ) := by exact_mod_cast hz0cap
            push_cast at h1 ⊢; linarith)) ν
  have hr_nn : (0 : ℚ) ≤ dc.rEff := le_trans (by norm_num) hrLo
  have hr1 : r_eff ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hrHi)
  have hr_lt : 2 * ν - r_eff * ν < ENNReal.ofReal ((2 - 1 / spaceReal) / spaceReal) := by
    have hνR : ν = ENNReal.ofReal (1 / spaceReal) := by
      rw [hν_eq, one_div, ENNReal.ofReal_inv_of_pos spaceReal_pos]
      congr 1; unfold spaceReal S_e; rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
    rw [hνR, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by exact_mod_cast hr_nn),
      ← ENNReal.ofReal_sub _ (mul_nonneg (by exact_mod_cast hr_nn) (div_nonneg zero_le_one spaceReal_pos.le))]
    refine (ENNReal.ofReal_lt_ofReal_iff (by
      have hsp1 : (1 : ℝ) < spaceReal := by unfold spaceReal; rw [digestBits_eq]; norm_num
      have h1 : 1 / spaceReal < 1 := (div_lt_one spaceReal_pos).2 hsp1
      exact div_pos (by linarith) spaceReal_pos)).2 ?_
    have h144 : (1 : ℝ) / spaceReal < (dc.rEff : ℝ) := by
      have h1 : ((1 / (2 : ℚ) ^ 100 : ℚ) : ℝ) ≤ (dc.rEff : ℝ) := by exact_mod_cast hrLo
      have h2 : (1 : ℝ) / spaceReal < 1 / (2 : ℝ) ^ 100 := by
        unfold spaceReal; rw [digestBits_eq]; norm_num
      push_cast at h1; linarith
    have hsp := spaceReal_pos
    have : 2 * (1 / spaceReal) - (dc.rEff : ℝ) * (1 / spaceReal) = (2 - (dc.rEff : ℝ)) / spaceReal := by ring
    rw [this]
    exact div_lt_div_of_pos_right (by linarith) hsp
  have hr_le2 : r_eff * ν ≤ 2 * ν := mul_le_mul_left (hr1.trans (by norm_num)) ν
  have hZ0_div_w : w_lo / Z0 = ENNReal.ofReal (dc.m0 : ℝ) := by
    have hwR : (0 : ℝ) < ((2 - dc.pLo : ℚ) : ℝ) := by exact_mod_cast hwLo0
    have hzR : (0 : ℝ) < dc.z0 := by exact_mod_cast hz0pos
    have hν_pos : ν ≠ 0 := by rw [hν_eq]; exact ENNReal.inv_ne_zero.2 hS_nt
    have hν_nt : ν ≠ ⊤ := by rw [hν_eq]; exact ENNReal.inv_ne_top.2 hS_pos
    unfold w_lo Z0
    rw [ENNReal.mul_div_mul_right _ _ hν_pos hν_nt, ← ENNReal.ofReal_div_of_pos hzR, hm0eq, Rat.cast_div]
  have harg_eq : (r_eff * ν * Z0) / w_lo = ENNReal.ofReal ((dc.rEff / dc.m0 : ℚ) : ℝ) * ν := by
    have hm0R : (0 : ℝ) < dc.m0 := by exact_mod_cast hm0pos
    have hm0_pos : ENNReal.ofReal (dc.m0 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.2 hm0R).ne'
    have hm0_nt : ENNReal.ofReal (dc.m0 : ℝ) ≠ ⊤ := ENNReal.ofReal_ne_top
    have h1 : Z0 / w_lo = (ENNReal.ofReal (dc.m0 : ℝ))⁻¹ := by
      rw [← hZ0_div_w, ENNReal.inv_div (Or.inl hZ0_nt) (Or.inl hZ0_pos.ne')]
    calc (r_eff * ν * Z0) / w_lo = r_eff * ν * (Z0 / w_lo) := by rw [mul_div_assoc]
      _ = r_eff * (ENNReal.ofReal (dc.m0 : ℝ))⁻¹ * ν := by rw [h1]; ring
      _ = (r_eff / ENNReal.ofReal (dc.m0 : ℝ)) * ν := by rw [div_eq_mul_inv]
      _ = ENNReal.ofReal ((dc.rEff / dc.m0 : ℚ) : ℝ) * ν := by
          rw [Rat.cast_div, ENNReal.ofReal_div_of_pos hm0R]
  rw [← harg_eq] at hexp
  -- Apply `bellmanDelta_ge_linear` pointwise and take `cellExpect`!
  have hpw : ∀ d : Multiset View,
      B_min * (w_lo / Z0) * expF ≤
        bellmanDelta s_cap B_min x (price d) (priceNear d) +
          B_min * expF * (((price d - P_lo) / Z0) + (w_lo / Z0 ^ 2) * ((price d + priceNear d) - Z0) +
            (w_lo / Z0) * ((if 2 * ν < price d + r_eff * ν then 1 else 0) + (if 1 < price d + priceNear d then 1 else 0))) :=
    fun d => bellmanDelta_ge_linear hx1 hx hB_le hPw hw_pos hw_nt hZ0_cap hZ0_pos hZ0_nt hr_cap hr1 hr_lt hr_le2 hexp1 hexp
  have hexp_all := (cellExpect_const (envMu envD) c (B_min * (w_lo / Z0) * expF)).symm.trans_le
    ((cellExpect_mono (envMu envD) c hpw).trans (le_of_eq (by
      rw [cellExpect_add, cellExpect_const_mul, cellExpect_add, cellExpect_add,
        cellExpect_const_mul, cellExpect_const_mul, cellExpect_add])))
  -- Rewrite scaled terms into `varMark` sums!
  have htermP : cellExpect (envMu envD) c (fun d => (price d - P_lo) / Z0) ≤
      ENNReal.ofReal ((dc.eP.val / dc.z0 : ℚ) : ℝ) := by
    have hfun : (fun d => (price d - P_lo) / Z0) =
        fun d => (ENNReal.ofReal (dc.z0 : ℝ))⁻¹ * ((∑ l : Idx, varMark 0 (marksAt l d)) - ENNReal.ofReal (dc.pLo : ℝ)) := by
      funext d
      rw [sum_varMark_eq hHD 0 d]; simp only [↓reduceIte]
      have hν_pos : ν ≠ 0 := by rw [hν_eq]; exact ENNReal.inv_ne_zero.2 hS_nt
      have hν_nt : ν ≠ ⊤ := by rw [hν_eq]; exact ENNReal.inv_ne_top.2 hS_pos
      calc (price d - ENNReal.ofReal (dc.pLo : ℝ) * ν) / (ENNReal.ofReal (dc.z0 : ℝ) * ν)
          = ((S_e * price d) * ν - ENNReal.ofReal (dc.pLo : ℝ) * ν) / (ENNReal.ofReal (dc.z0 : ℝ) * ν) := by
            rw [mul_comm S_e (price d), mul_assoc, hS_mul_ν, mul_one]
        _ = ((S_e * price d - ENNReal.ofReal (dc.pLo : ℝ)) * ν) / (ENNReal.ofReal (dc.z0 : ℝ) * ν) := by
            rw [ENNReal.sub_mul (fun _ _ => hν_nt)]
        _ = (S_e * price d - ENNReal.ofReal (dc.pLo : ℝ)) / ENNReal.ofReal (dc.z0 : ℝ) :=
            ENNReal.mul_div_mul_right _ _ hν_pos hν_nt
        _ = (ENNReal.ofReal (dc.z0 : ℝ))⁻¹ * (S_e * price d - ENNReal.ofReal (dc.pLo : ℝ)) := by rw [div_eq_mul_inv, mul_comm]
    rw [hfun, cellExpect_const_mul]
    calc _ ≤ (ENNReal.ofReal (dc.z0 : ℝ))⁻¹ * ENNReal.ofReal (dc.eP.val : ℝ) := mul_le_mul_right heP _
      _ = ENNReal.ofReal ((dc.eP.val / dc.z0 : ℚ) : ℝ) := by
          rw [Rat.cast_div, ENNReal.ofReal_div_of_pos (by exact_mod_cast hz0pos), div_eq_mul_inv, mul_comm]
  have htermZ : (w_lo / Z0 ^ 2) * cellExpect (envMu envD) c (fun d => (price d + priceNear d) - Z0) ≤
      ENNReal.ofReal (((2 - dc.pLo) / (dc.z0 * dc.z0) * dc.eZ.val : ℚ) : ℝ) := by
    have hfun : (fun d => (price d + priceNear d) - Z0) =
        fun d => ν * ((∑ l : Idx, varMark 2 (marksAt l d)) - ENNReal.ofReal (dc.z0 : ℝ)) := by
      funext d
      rw [sum_varMark_eq hHD 2 d]; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      have hν_nt : ν ≠ ⊤ := by rw [hν_eq]; exact ENNReal.inv_ne_top.2 hS_pos
      rw [mul_comm ν, ENNReal.sub_mul (fun _ _ => hν_nt), mul_right_comm _ (price d + priceNear d),
        show ((2 ^ digestBits : ℕ) : ℝ≥0∞) * ν = 1 from hS_mul_ν, one_mul]
    have hcoef : (w_lo / Z0 ^ 2) * ν = ENNReal.ofReal (((2 - dc.pLo) / (dc.z0 * dc.z0) : ℚ) : ℝ) := by
      have hν_pos : ν ≠ 0 := by rw [hν_eq]; exact ENNReal.inv_ne_zero.2 hS_nt
      have hν_nt : ν ≠ ⊤ := by rw [hν_eq]; exact ENNReal.inv_ne_top.2 hS_pos
      have hz2_pos : (0 : ℝ) < (dc.z0 : ℝ) * (dc.z0 : ℝ) := by
        have hz0R : (0 : ℝ) < dc.z0 := by exact_mod_cast hz0pos
        positivity
      have hZ2 : Z0 ^ 2 = (ENNReal.ofReal (dc.z0 : ℝ) * ENNReal.ofReal (dc.z0 : ℝ)) * (ν * ν) := by
        dsimp only [Z0]; rw [sq]; ring
      calc (w_lo / Z0 ^ 2) * ν
          = (ENNReal.ofReal ((2 - dc.pLo : ℚ) : ℝ) * (ν * ν)) /
              ((ENNReal.ofReal (dc.z0 : ℝ) * ENNReal.ofReal (dc.z0 : ℝ)) * (ν * ν)) := by
            rw [hZ2]; dsimp only [w_lo]; rw [div_eq_mul_inv, div_eq_mul_inv]; ring
        _ = ENNReal.ofReal ((2 - dc.pLo : ℚ) : ℝ) / (ENNReal.ofReal (dc.z0 : ℝ) * ENNReal.ofReal (dc.z0 : ℝ)) :=
            ENNReal.mul_div_mul_right _ _ (mul_ne_zero hν_pos hν_pos) (ENNReal.mul_ne_top hν_nt hν_nt)
        _ = ENNReal.ofReal (((2 - dc.pLo) / (dc.z0 * dc.z0) : ℚ) : ℝ) := by
            rw [← ENNReal.ofReal_mul (by exact_mod_cast hz0pos.le), ← ENNReal.ofReal_div_of_pos hz2_pos]
            congr 1; simp only [Rat.cast_div, Rat.cast_mul]
    rw [hfun, cellExpect_const_mul, ← mul_assoc, hcoef]
    calc _ ≤ ENNReal.ofReal (((2 - dc.pLo) / (dc.z0 * dc.z0) : ℚ) : ℝ) * ENNReal.ofReal (dc.eZ.val : ℝ) :=
          mul_le_mul_right heZ _
      _ = ENNReal.ofReal (((2 - dc.pLo) / (dc.z0 * dc.z0) * dc.eZ.val : ℚ) : ℝ) := by
          rw [Rat.cast_mul, ENNReal.ofReal_mul (by
            have h1 : (0 : ℝ) < ((2 - dc.pLo : ℚ) : ℝ) := by exact_mod_cast hwLo0
            have h2 : (0 : ℝ) < dc.z0 := by exact_mod_cast hz0pos
            rw [Rat.cast_div, Rat.cast_mul]; positivity)]
  have htermCut : cellExpect (envMu envD) c (fun d => if 2 * ν < price d + r_eff * ν then 1 else 0) ≤
      ENNReal.ofReal (dc.pCut.val : ℝ) := by
    have hfun : (fun d => if 2 * ν < price d + r_eff * ν then (1 : ℝ≥0∞) else 0) =
        fun d => if ENNReal.ofReal ((2 - dc.rEff : ℚ) : ℝ) < ∑ l : Idx, varMark 0 (marksAt l d) then 1 else 0 := by
      funext d
      rw [sum_varMark_eq hHD 0 d]; simp only [↓reduceIte]
      have hiff : 2 * ν < price d + r_eff * ν ↔ ENNReal.ofReal ((2 - dc.rEff : ℚ) : ℝ) < S_e * price d := by
        have h2r_nn : (0 : ℝ) ≤ ((2 - dc.rEff : ℚ) : ℝ) := by
          have : (dc.rEff : ℝ) ≤ 1 := by exact_mod_cast hrHi
          rw [Rat.cast_sub, Rat.cast_ofNat]; linarith
        have h1 : 2 * ν = ENNReal.ofReal ((2 - dc.rEff : ℚ) : ℝ) * ν + r_eff * ν := by
          rw [← add_mul, ← ENNReal.ofReal_add h2r_nn (by exact_mod_cast hr_nn)]
          have : ((2 - dc.rEff : ℚ) : ℝ) + (dc.rEff : ℝ) = 2 := by push_cast; ring
          rw [this]; norm_num
        have hν_nt : ν ≠ ⊤ := by rw [hν_eq]; exact ENNReal.inv_ne_top.2 hS_pos
        have hrν_nt : r_eff * ν ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hν_nt
        rw [h1, ENNReal.add_lt_add_iff_right hrν_nt, ← ENNReal.mul_lt_mul_iff_right hS_pos hS_nt]
        have hL : S_e * (ENNReal.ofReal ((2 - dc.rEff : ℚ) : ℝ) * ν) = ENNReal.ofReal ((2 - dc.rEff : ℚ) : ℝ) := by
          rw [mul_comm S_e, mul_assoc, mul_comm ν, hS_mul_ν, mul_one]
        rw [hL]
      simp only [hiff, S_e]
    rw [hfun]; exact hpCut
  have htermZ1 : cellExpect (envMu envD) c (fun d => if 1 < price d + priceNear d then 1 else 0) ≤
      ENNReal.ofReal ((cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight 2 envD c / (2 : ℚ) ^ digestBits : ℚ) : ℝ) := by
    have hmk : ∀ d, (if 1 < price d + priceNear d then (1 : ℝ≥0∞) else 0) ≤
        ν * ∑ l : Idx, varMark 2 (marksAt l d) := fun d => by
      rw [sum_varMark_eq hHD 2 d]; simp only [OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      rw [← mul_assoc, mul_comm ν, hS_mul_ν, one_mul]
      split_ifs with hlt
      · exact hlt.le
      · exact bot_le
    calc cellExpect (envMu envD) c (fun d => if 1 < price d + priceNear d then 1 else 0)
        ≤ cellExpect (envMu envD) c (fun d => ν * ∑ l : Idx, varMark 2 (marksAt l d)) := cellExpect_mono _ c hmk
      _ = ν * cellExpect (envMu envD) c (fun d => ∑ l : Idx, varMark 2 (marksAt l d)) := cellExpect_const_mul _ c _ _
      _ ≤ ν * ENNReal.ofReal (cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight 2 envD c : ℝ) :=
          mul_le_mul_right (cellExpect_varMark_le hpD 2 hc_sum) _
      _ = ENNReal.ofReal ((cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight 2 envD c / (2 : ℚ) ^ digestBits : ℚ) : ℝ) := by
          have hνR : ν = ENNReal.ofReal (1 / (2 : ℝ) ^ digestBits) := by
            rw [hν_eq, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
            congr 1; unfold S_e; rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
          rw [hνR, ← ENNReal.ofReal_mul (by positivity), Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
          congr 1; ring
  -- Assemble the linear inequality and cancel the finite penalty term!
  set pZ1Q : ℚ := cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight 2 envD c / (2 : ℚ) ^ digestBits
  set penQ : ℚ := dc.eP.val / dc.z0 + ((2 - dc.pLo) / (dc.z0 * dc.z0)) * dc.eZ.val + dc.m0 * (dc.pCut.val + pZ1Q)
  have hpZ1_nn : (0 : ℝ) ≤ pZ1Q := by
    have hcm := cellExpect_varMark_le hpD 2 hc_sum
    have hcm_nn : (0 : ℝ) ≤ cellMeanHi digestBits totalHeight subtreeHeight forsTrees forsHeight 2 envD c := by
      unfold cellMeanHi
      have hsm_nn : (0 : ℝ) ≤ (((List.range 6).map fun n =>
          (envD.pW.getD n 0 / envD.pSmLo) * varM1Hi digestBits totalHeight forsTrees forsHeight 2 n).sum : ℚ) := by
        rw [list_sum_range_eq_finset, Rat.cast_sum]
        exact Finset.sum_nonneg fun n hn => by
          push_cast
          exact mul_nonneg (div_nonneg (by exact_mod_cast hpD.hpW_nn n (by have := Finset.mem_range.1 hn; omega))
            (by exact_mod_cast hpD.hpSmLo_pos.le)) (by exact_mod_cast varM1Hi_nonneg digestBits totalHeight forsTrees forsHeight 2 n)
      have hm : ∀ n, (0 : ℝ) ≤ varM1Hi digestBits totalHeight forsTrees forsHeight 2 n :=
        fun n => by exact_mod_cast varM1Hi_nonneg digestBits totalHeight forsTrees forsHeight 2 n
      simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
      exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (hm 6)) (mul_nonneg (Nat.cast_nonneg _) (hm 7)))
        (mul_nonneg (Nat.cast_nonneg _) (hm 8))) (mul_nonneg (Nat.cast_nonneg _) (hm 9)))
        (mul_nonneg (Nat.cast_nonneg _) hsm_nn)
    simp only [pZ1Q, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_nonneg hcm_nn (by positivity)
  have hpen_nn : (0 : ℝ) ≤ penQ := by
    have h1 : (0 : ℝ) ≤ (dc.eP.val / dc.z0 : ℚ) := by
      rw [Rat.cast_div]; exact div_nonneg (by exact_mod_cast heP0) (by exact_mod_cast hz0pos.le)
    have h2 : (0 : ℝ) ≤ (((2 - dc.pLo) / (dc.z0 * dc.z0)) * dc.eZ.val : ℚ) := by
      have hw : (0 : ℝ) < ((2 - dc.pLo : ℚ) : ℝ) := by exact_mod_cast hwLo0
      have hz : (0 : ℝ) < dc.z0 := by exact_mod_cast hz0pos
      have he : (0 : ℝ) ≤ dc.eZ.val := by exact_mod_cast heZ0
      rw [Rat.cast_mul, Rat.cast_div, Rat.cast_mul]; positivity
    have h3 : (0 : ℝ) ≤ (dc.m0 * (dc.pCut.val + pZ1Q) : ℚ) := by
      rw [Rat.cast_mul, Rat.cast_add]
      exact mul_nonneg (by exact_mod_cast hm0pos.le) (add_nonneg (by exact_mod_cast hpCut0) hpZ1_nn)
    simp only [penQ, Rat.cast_add]; linarith
  have hpen_bd : cellExpect (envMu envD) c (fun d => (price d - P_lo) / Z0) +
      (w_lo / Z0 ^ 2) * cellExpect (envMu envD) c (fun d => (price d + priceNear d) - Z0) +
      (w_lo / Z0) * (cellExpect (envMu envD) c (fun d => if 2 * ν < price d + r_eff * ν then 1 else 0) +
        cellExpect (envMu envD) c (fun d => if 1 < price d + priceNear d then 1 else 0)) ≤
      ENNReal.ofReal (penQ : ℝ) := by
    have h3 : (w_lo / Z0) * (cellExpect (envMu envD) c (fun d => if 2 * ν < price d + r_eff * ν then 1 else 0) +
          cellExpect (envMu envD) c (fun d => if 1 < price d + priceNear d then 1 else 0)) ≤
        ENNReal.ofReal ((dc.m0 * (dc.pCut.val + pZ1Q) : ℚ) : ℝ) := by
      rw [hZ0_div_w]
      calc _ ≤ ENNReal.ofReal (dc.m0 : ℝ) * (ENNReal.ofReal (dc.pCut.val : ℝ) + ENNReal.ofReal (pZ1Q : ℝ)) :=
            mul_le_mul_right (add_le_add htermCut htermZ1) _
        _ = ENNReal.ofReal ((dc.m0 * (dc.pCut.val + pZ1Q) : ℚ) : ℝ) := by
            rw [← ENNReal.ofReal_add (by exact_mod_cast hpCut0) hpZ1_nn,
              ← ENNReal.ofReal_mul (by exact_mod_cast hm0pos.le), Rat.cast_mul, Rat.cast_add]
    calc _ ≤ ENNReal.ofReal ((dc.eP.val / dc.z0 : ℚ) : ℝ) +
          ENNReal.ofReal (((2 - dc.pLo) / (dc.z0 * dc.z0) * dc.eZ.val : ℚ) : ℝ) +
          ENNReal.ofReal ((dc.m0 * (dc.pCut.val + pZ1Q) : ℚ) : ℝ) :=
        add_le_add (add_le_add htermP htermZ) h3
      _ = ENNReal.ofReal (penQ : ℝ) := by
          have h1 : (0 : ℝ) ≤ (dc.eP.val / dc.z0 : ℚ) := by
            rw [Rat.cast_div]; exact div_nonneg (by exact_mod_cast heP0) (by exact_mod_cast hz0pos.le)
          have h2 : (0 : ℝ) ≤ (((2 - dc.pLo) / (dc.z0 * dc.z0)) * dc.eZ.val : ℚ) := by
            have hw : (0 : ℝ) < ((2 - dc.pLo : ℚ) : ℝ) := by exact_mod_cast hwLo0
            have hz : (0 : ℝ) < dc.z0 := by exact_mod_cast hz0pos
            have he : (0 : ℝ) ≤ dc.eZ.val := by exact_mod_cast heZ0
            rw [Rat.cast_mul, Rat.cast_div, Rat.cast_mul]; positivity
          have h3n : (0 : ℝ) ≤ (dc.m0 * (dc.pCut.val + pZ1Q) : ℚ) := by
            rw [Rat.cast_mul, Rat.cast_add]
            exact mul_nonneg (by exact_mod_cast hm0pos.le) (add_nonneg (by exact_mod_cast hpCut0) hpZ1_nn)
          rw [← ENNReal.ofReal_add h1 h2, ← ENNReal.ofReal_add (add_nonneg h1 h2) h3n]
          congr 1; simp only [penQ, Rat.cast_add]
  have hmNet_add : ENNReal.ofReal (dc.mNet : ℝ) + ENNReal.ofReal (penQ : ℝ) ≤ w_lo / Z0 := by
    rw [hZ0_div_w, ← ENNReal.ofReal_add (by exact_mod_cast hmNet0) hpen_nn]
    refine ENNReal.ofReal_le_ofReal ?_
    have hq : (dc.mNet : ℝ) ≤ (((2 - dc.pLo - dc.eP.val) / dc.z0 -
        ((2 - dc.pLo) / (dc.z0 * dc.z0)) * dc.eZ.val - dc.m0 * (dc.pCut.val + pZ1Q) : ℚ) : ℝ) := by
      exact_mod_cast hmNet_le
    have hm0R : (dc.m0 : ℝ) = ((2 - dc.pLo : ℚ) : ℝ) / (dc.z0 : ℝ) := by rw [hm0eq, Rat.cast_div]
    have hzR : (dc.z0 : ℝ) ≠ 0 := (by exact_mod_cast hz0pos : (0 : ℝ) < dc.z0).ne'
    simp only [penQ, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div] at hq ⊢
    rw [hm0R] at hq ⊢; simp only [Rat.cast_sub, Rat.cast_ofNat] at hq ⊢
    have halg : (2 - (dc.pLo : ℝ) - (dc.eP.val : ℝ)) / (dc.z0 : ℝ) + (dc.eP.val : ℝ) / (dc.z0 : ℝ) =
        (2 - (dc.pLo : ℝ)) / (dc.z0 : ℝ) := by field_simp [hzR]; ring
    linarith
  have hfin_pen : B_min * expF * ENNReal.ofReal (penQ : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top hB_nt (ne_top_of_le_ne_top ENNReal.one_ne_top hexp1)) ENNReal.ofReal_ne_top
  have htot : B_min * ENNReal.ofReal (dc.mNet : ℝ) * expF + B_min * expF * ENNReal.ofReal (penQ : ℝ) ≤
      cellExpect (envMu envD) c (fun d => bellmanDelta s_cap B_min x (price d) (priceNear d)) +
        B_min * expF * ENNReal.ofReal (penQ : ℝ) := by
    calc B_min * ENNReal.ofReal (dc.mNet : ℝ) * expF + B_min * expF * ENNReal.ofReal (penQ : ℝ)
        = B_min * (ENNReal.ofReal (dc.mNet : ℝ) + ENNReal.ofReal (penQ : ℝ)) * expF := by ring
      _ ≤ B_min * (w_lo / Z0) * expF := mul_le_mul_left (mul_le_mul_right hmNet_add B_min) expF
      _ ≤ cellExpect (envMu envD) c (fun d => bellmanDelta s_cap B_min x (price d) (priceNear d)) +
            B_min * expF * (cellExpect (envMu envD) c (fun d => (price d - P_lo) / Z0) +
              (w_lo / Z0 ^ 2) * cellExpect (envMu envD) c (fun d => (price d + priceNear d) - Z0) +
              (w_lo / Z0) * (cellExpect (envMu envD) c (fun d => if 2 * ν < price d + r_eff * ν then 1 else 0) +
                cellExpect (envMu envD) c (fun d => if 1 < price d + priceNear d then 1 else 0))) := hexp_all
      _ ≤ cellExpect (envMu envD) c (fun d => bellmanDelta s_cap B_min x (price d) (priceNear d)) +
            B_min * expF * ENNReal.ofReal (penQ : ℝ) :=
          add_le_add le_rfl (mul_le_mul_right hpen_bd _)
  exact (ENNReal.add_le_add_iff_right hfin_pen).1 htot

end Chernoff

/-! ### Section 4: Interval Soundness Helpers & `checkInterval_sound` -/

section Interval

theorem two_pow_eq_ofReal (n : ℕ) : ((2 ^ n : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 : ℝ) ^ n) := by
  rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl

theorem two_pow_ennreal_eq_ofReal (n : ℕ) : (2 : ℝ≥0∞) ^ n = ENNReal.ofReal ((2 : ℝ) ^ n) := by
  rw [ENNReal.ofReal_pow (by norm_num)]; norm_num

theorem avgMs_add [Params] (f g : Multiset View → ℝ≥0∞) (ms : Multiset (Fin (2 ^ subtreeHeight))) :
    avgMs (fun d => f d + g d) ms = avgMs f ms + avgMs g ms :=
  Quot.inductionOn ms fun L => by
    change avgL (fun d => f d + g d) L 0 = avgL f L 0 + avgL g L 0
    have hgen : ∀ (A : List Idx) (d : Multiset View), avgL (fun e => f e + g e) A d = avgL f A d + avgL g A d := by
      intro A; induction A with
      | nil => intro _; rfl
      | cons l A ih => intro d; simp only [avgL, ih]; exact freshAvg_add Finset.univ _ _
    exact hgen L 0

theorem avgMs_const [Params] (c : ℝ≥0∞) (ms : Multiset (Fin (2 ^ subtreeHeight))) :
    avgMs (fun _ => c) ms = c :=
  Quot.inductionOn ms fun L => by
    change avgL (fun _ => c) L 0 = c
    have hgen : ∀ (A : List Idx) (d : Multiset View), avgL (fun _ => c) A d = c := by
      intro A; induction A with
      | nil => intro _; rfl
      | cons _ A ih => intro d; simp only [avgL, ih]; exact freshAvg_const' c
    exact hgen L 0

theorem poisIID_add [Params] (μ : ℝ≥0) (F G : (Idx → ℕ) → ℝ≥0∞) :
    poisIID μ (fun k => F k + G k) 0 = poisIID μ F 0 + poisIID μ G 0 := by
  have h := poisIID_finset_sum μ (Finset.univ : Finset (Fin 2)) (fun i k => if i = 0 then F k else G k)
  simpa [Fin.sum_univ_two] using h

theorem poisIID_const [Params] (μ : ℝ≥0) (c : ℝ≥0∞) :
    poisIID μ (fun (_ : Idx → ℕ) => c) 0 = c := by
  unfold poisIID; exact poisList_const μ c _ 0

theorem startVal_mono [Params] (wbar : ℝ≥0∞) {f g : Multiset View → ℝ≥0∞} (hfg : ∀ d, f d ≤ g d) (x : ℕ) :
    startVal wbar f x ≤ startVal wbar g x :=
  creations_mono (fun I => virtualOnce_mono_base hfg signatureLimit I 0) x []

theorem startVal_add [Params] (wbar : ℝ≥0∞) (f g : Multiset View → ℝ≥0∞) (x : ℕ) :
    startVal wbar (fun d => f d + g d) x = startVal wbar f x + startVal wbar g x := by
  unfold startVal
  have h1 : (fun I => virtualOnce Finset.univ wbar (fun d => f d + g d) signatureLimit I 0) =
      fun I => virtualOnce Finset.univ wbar f signatureLimit I 0 + virtualOnce Finset.univ wbar g signatureLimit I 0 := by
    funext I; exact virtualOnce_add Finset.univ_nonempty f g signatureLimit I 0
  rw [h1, creations_add]

theorem startVal_const_mul [Params] (wbar c : ℝ≥0∞) (f : Multiset View → ℝ≥0∞) (x : ℕ) :
    startVal wbar (fun d => c * f d) x = c * startVal wbar f x := by
  unfold startVal
  have h1 : (fun I => virtualOnce Finset.univ wbar (fun d => c * f d) signatureLimit I 0) =
      fun I => c * virtualOnce Finset.univ wbar f signatureLimit I 0 := by
    funext I; exact virtualOnce_const_mul c f signatureLimit I 0
  rw [h1, creations_const_mul]

theorem startVal_const [Params] (wbar : ℝ≥0∞) (hw : wbar ≤ 1) (c : ℝ≥0∞) (x : ℕ) :
    startVal wbar (fun _ => c) x = c := by
  unfold startVal
  have hland : landing ≤ 1 := by
    rw [H0.landing_eq_M, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_one (by exact_mod_cast H0.scanM_pos)).2 (by exact_mod_cast H0.scanM_pos))
  have h1 : (fun I : List View => virtualOnce (Finset.univ : Finset View) wbar (fun _ => c) signatureLimit I 0) = fun _ => c := by
    funext I; exact virtualOnce_const (U := (Finset.univ : Finset View)) Finset.univ_nonempty hw c signatureLimit I 0
  rw [h1, creations_const (Finset.univ_nonempty (α := View)) hland c x []]

theorem bellmanDelta_le_mul_sCap [Params] (s_cap B_min P C : ℝ≥0∞) (x : ℕ) :
    bellmanDelta s_cap B_min x P C ≤ (x : ℝ≥0∞) * (s_cap * ν) := by
  induction x with
  | zero => exact bot_le
  | succ r ih =>
      refine (bellmanDelta_step_le_cap s_cap B_min r P C).trans ?_
      calc bellmanDelta s_cap B_min r P C + s_cap * ν
          ≤ (r : ℝ≥0∞) * (s_cap * ν) + s_cap * ν := add_le_add ih le_rfl
        _ = ((r + 1 : ℕ) : ℝ≥0∞) * (s_cap * ν) := by push_cast; ring

theorem bellmanUFn_add_cap [Params] {x : ℕ} (hx : (x : ℝ) < spaceReal)
    {s_cap B_min Dcap : ℝ≥0∞}
    (hDcap : ∀ d, bellmanDelta s_cap B_min x (price d) (priceNear d) ≤ Dcap) (d : Multiset View) :
    bellmanUFn s_cap B_min x d + Dcap =
      (1 - budget 0 x) + excFn x d + (Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) := by
  have hsum1 : bellmanA 0 x (1 - price d) + bellmanDelta s_cap B_min x (price d) (priceNear d) ≤ 1 := by
    have h1 := SBellmanU_le_one s_cap B_min 0 x (by simpa using hx) [] d
    simpa [SBellmanU, SOnlyA, SDelta, CoverAny, NearAny] using h1
  have hA_nt : bellmanA 0 x (1 - price d) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans hsum1)
  have hD_nt : bellmanDelta s_cap B_min x (price d) (priceNear d) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans hsum1)
  have hstep : bellmanUFn s_cap B_min x d + bellmanDelta s_cap B_min x (price d) (priceNear d) = onlyAFn x d := by
    unfold bellmanUFn onlyAFn
    refine ENNReal.eq_sub_of_add_eq hA_nt ?_
    calc (1 - (bellmanA 0 x (1 - price d) + bellmanDelta s_cap B_min x (price d) (priceNear d))) +
            bellmanDelta s_cap B_min x (price d) (priceNear d) + bellmanA 0 x (1 - price d)
        = (1 - (bellmanA 0 x (1 - price d) + bellmanDelta s_cap B_min x (price d) (priceNear d))) +
            (bellmanA 0 x (1 - price d) + bellmanDelta s_cap B_min x (price d) (priceNear d)) := by ring
      _ = 1 := tsub_add_cancel_of_le hsum1
  rw [← onlyAFn_eq_add_excFn hx d, ← hstep]
  calc bellmanUFn s_cap B_min x d + Dcap
      = bellmanUFn s_cap B_min x d + (bellmanDelta s_cap B_min x (price d) (priceNear d) +
          (Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d))) := by
        rw [add_tsub_cancel_of_le (hDcap d)]
    _ = _ := by ring

theorem budget_zero_anti [Params] {x₁ x₂ : ℕ} (hle : x₁ ≤ x₂) (hx2 : (x₂ : ℝ) < spaceReal) :
    budget 0 x₂ ≤ budget 0 x₁ := by
  unfold budget
  refine ENNReal.ofReal_le_ofReal ?_
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have h1s0 : 0 ≤ 1 - 1 / spaceReal := by
    rw [sub_nonneg, div_le_one hsp]; unfold spaceReal; exact_mod_cast Nat.one_le_two_pow
  have h1s1 : 1 - 1 / spaceReal ≤ 1 := by linarith [div_pos one_pos hsp]
  simp only [Nat.cast_zero, sub_zero]
  have hx1_le : (x₁ : ℝ) ≤ x₂ := by exact_mod_cast hle
  refine mul_le_mul ?_ (pow_le_pow_of_le_one h1s0 h1s1 hle) (pow_nonneg h1s0 _) (div_nonneg (by linarith) hsp.le)
  exact div_le_div_of_nonneg_right (by linarith) hsp.le

theorem budget_zero_le_exp [Params] (x : ℕ) (hx : (x : ℝ) < spaceReal) :
    budget 0 x ≤ ENNReal.ofReal ((1 - (x : ℝ) / spaceReal) * Real.exp (-((x : ℝ) / spaceReal))) := by
  unfold budget
  refine ENNReal.ofReal_le_ofReal ?_
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have h1s0 : 0 ≤ 1 - 1 / spaceReal := by
    rw [sub_nonneg, div_le_one hsp]; unfold spaceReal; exact_mod_cast Nat.one_le_two_pow
  have hpow : (1 - 1 / spaceReal) ^ x ≤ Real.exp (-((x : ℝ) / spaceReal)) := by
    have h1 : 1 - 1 / spaceReal ≤ Real.exp (-(1 / spaceReal)) := by
      have := Real.add_one_le_exp (-(1 / spaceReal)); linarith
    calc (1 - 1 / spaceReal) ^ x ≤ (Real.exp (-(1 / spaceReal))) ^ x := pow_le_pow_left₀ h1s0 h1 x
      _ = Real.exp ((x : ℝ) * -(1 / spaceReal)) := (Real.exp_nat_mul _ x).symm
      _ = Real.exp (-((x : ℝ) / spaceReal)) := by congr 1; ring
  have hfrac : (spaceReal - 0 - (x : ℝ)) / (spaceReal - 0) = 1 - (x : ℝ) / spaceReal := by
    simp only [sub_zero]; field_simp [hsp.ne']
  rw [Nat.cast_zero, hfrac]
  exact mul_le_mul_of_nonneg_left hpow (by rw [sub_nonneg, div_le_one hsp]; linarith)

theorem budget_zero_ge_expUp [Params] {x : ℕ} (hx : (x : ℝ) < spaceReal) {b : ℚ}
    (_hb0 : 0 ≤ b)
    (harg : (x : ℚ) / ((2 : ℚ) ^ digestBits - 1) < 16)
    (hchk : b * expUp ((x : ℚ) / ((2 : ℚ) ^ digestBits - 1)) 10 64 ≤ 1 - (x : ℚ) / (2 : ℚ) ^ digestBits) :
    ENNReal.ofReal (b : ℝ) ≤ budget 0 x := by
  unfold budget
  refine ENNReal.ofReal_le_ofReal ?_
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hsp_eq : spaceReal = (2 : ℝ) ^ digestBits := rfl
  have hsp1 : (1 : ℝ) < spaceReal := by rw [hsp_eq, digestBits_eq]; norm_num
  have h1S : 0 < (2 : ℝ) ^ digestBits - 1 := by linarith
  have harg_nn : (0 : ℚ) ≤ (x : ℚ) / ((2 : ℚ) ^ digestBits - 1) := by
    refine div_nonneg (Nat.cast_nonneg _) ?_
    have : (1 : ℚ) < (2 : ℚ) ^ digestBits := by rw [digestBits_eq]; norm_num
    linarith
  have hexpUp : Real.exp ((x : ℝ) / (spaceReal - 1)) ≤ (expUp ((x : ℚ) / ((2 : ℚ) ^ digestBits - 1)) 10 64 : ℝ) := by
    have h1 := exp_le_expUp ((x : ℚ) / ((2 : ℚ) ^ digestBits - 1)) 10 64 harg_nn (by norm_num at harg ⊢; linarith)
    simpa [hsp_eq] using h1
  have hbase : Real.exp (-(1 / (spaceReal - 1))) ≤ 1 - 1 / spaceReal := by
    have h1 := exp_neg_div_le_one_sub (by positivity : (0 : ℝ) ≤ 1 / spaceReal) ((div_lt_one hsp).2 hsp1)
    have heq : -(1 / spaceReal) / (1 - 1 / spaceReal) = -(1 / (spaceReal - 1)) := by
      field_simp [hsp.ne', h1S.ne']
    rwa [heq] at h1
  have hpow : 1 / (expUp ((x : ℚ) / ((2 : ℚ) ^ digestBits - 1)) 10 64 : ℝ) ≤ (1 - 1 / spaceReal) ^ x := by
    calc 1 / (expUp ((x : ℚ) / ((2 : ℚ) ^ digestBits - 1)) 10 64 : ℝ)
        ≤ 1 / Real.exp ((x : ℝ) / (spaceReal - 1)) := one_div_le_one_div_of_le (Real.exp_pos _) hexpUp
      _ = Real.exp (-((x : ℝ) / (spaceReal - 1))) := by rw [Real.exp_neg, one_div]
      _ = (Real.exp (-(1 / (spaceReal - 1)))) ^ x := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 - 1 / spaceReal) ^ x := pow_le_pow_left₀ (Real.exp_pos _).le hbase x
  have hfrac : (spaceReal - 0 - (x : ℝ)) / (spaceReal - 0) = 1 - (x : ℝ) / spaceReal := by
    simp only [sub_zero]; field_simp [hsp.ne']
  have hchkR : (b : ℝ) * (expUp ((x : ℚ) / ((2 : ℚ) ^ digestBits - 1)) 10 64 : ℝ) ≤ 1 - (x : ℝ) / spaceReal := by
    have hq : ((b * expUp ((x : ℚ) / ((2 : ℚ) ^ digestBits - 1)) 10 64 : ℚ) : ℝ) ≤
        ((1 - (x : ℚ) / (2 : ℚ) ^ digestBits : ℚ) : ℝ) := by exact_mod_cast hchk
    simpa [hsp_eq] using hq
  have hepos : (0 : ℝ) < (expUp ((x : ℚ) / ((2 : ℚ) ^ digestBits - 1)) 10 64 : ℝ) :=
    lt_of_lt_of_le (Real.exp_pos _) hexpUp
  rw [Nat.cast_zero, hfrac]
  calc (b : ℝ) ≤ (1 - (x : ℝ) / spaceReal) * (1 / (expUp ((x : ℚ) / ((2 : ℚ) ^ digestBits - 1)) 10 64 : ℝ)) := by
        rw [mul_one_div, le_div_iff₀ hepos]; exact hchkR
    _ ≤ (1 - (x : ℝ) / spaceReal) * (1 - 1 / spaceReal) ^ x :=
        mul_le_mul_of_nonneg_left hpow (by rw [sub_nonneg, div_le_one hsp]; linarith)

theorem budget_zero_ge_bernoulli [Params] {x : ℕ} (hx : (x : ℝ) < spaceReal) {b : ℚ}
    (hchk : b ≤ (1 - (x : ℚ) / (2 : ℚ) ^ digestBits) * (1 - (x : ℚ) / (2 : ℚ) ^ digestBits)) :
    ENNReal.ofReal (b : ℝ) ≤ budget 0 x := by
  unfold budget
  refine ENNReal.ofReal_le_ofReal ?_
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hsp_eq : spaceReal = (2 : ℝ) ^ digestBits := rfl
  have hfrac : (spaceReal - 0 - (x : ℝ)) / (spaceReal - 0) = 1 - (x : ℝ) / spaceReal := by
    simp only [sub_zero]; field_simp [hsp.ne']
  have h1x_nn : 0 ≤ 1 - (x : ℝ) / spaceReal := by rw [sub_nonneg, div_le_one hsp]; linarith
  have hber : 1 - (x : ℝ) / spaceReal ≤ (1 - 1 / spaceReal) ^ x := by
    have hge : (-2 : ℝ) ≤ -(1 / spaceReal) := by
      have : 1 / spaceReal ≤ 1 := (div_le_one hsp).2 (by rw [hsp_eq, digestBits_eq]; norm_num)
      linarith
    have h1 := one_add_mul_le_pow hge x
    have heq1 : 1 + -(1 / spaceReal) = 1 - 1 / spaceReal := by ring
    have heq2 : 1 + (x : ℝ) * -(1 / spaceReal) = 1 - (x : ℝ) / spaceReal := by ring
    rwa [heq1, heq2] at h1
  have hchkR : (b : ℝ) ≤ (1 - (x : ℝ) / spaceReal) * (1 - (x : ℝ) / spaceReal) := by
    have hq : (b : ℝ) ≤ (((1 - (x : ℚ) / (2 : ℚ) ^ digestBits) * (1 - (x : ℚ) / (2 : ℚ) ^ digestBits) : ℚ) : ℝ) := by
      exact_mod_cast hchk
    simpa [hsp_eq] using hq
  rw [Nat.cast_zero, hfrac]
  exact hchkR.trans (mul_le_mul_of_nonneg_left hber h1x_nn)

theorem budget_zero_le_pow_bStar [Params] {xLo x : ℕ} (hxLo : 1 ≤ xLo) (hle : xLo ≤ x)
    (hx : (x : ℝ) < spaceReal) {bStar : ℚ}
    (hb0 : 0 ≤ bStar) (hbS : bStar < (2 : ℚ) ^ digestBits)
    (hc0 : 0 ≤ bStar / (1 - bStar / (2 : ℚ) ^ digestBits) - 1)
    (harg : ((xLo : ℚ) / (2 : ℚ) ^ digestBits) * (bStar / (1 - bStar / (2 : ℚ) ^ digestBits) - 1) < 16)
    (hchk : bStar / (1 - bStar / (2 : ℚ) ^ digestBits) - 1 ≤ 1 ∨
      (1 - (xLo : ℚ) / (2 : ℚ) ^ digestBits) *
      expUp (((xLo : ℚ) / (2 : ℚ) ^ digestBits) * (bStar / (1 - bStar / (2 : ℚ) ^ digestBits) - 1)) 4 64 ≤ 1) :
    budget 0 x ≤ (1 - ENNReal.ofReal (bStar : ℝ) * ν) ^ x := by
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hsp_eq : spaceReal = (2 : ℝ) ^ digestBits := rfl
  have hνR : ν = ENNReal.ofReal (1 / spaceReal) := by
    unfold ν spaceReal; rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1; exact two_pow_ennreal_eq_ofReal digestBits
  set a : ℝ := (bStar : ℝ) / spaceReal
  have ha0 : 0 ≤ a := div_nonneg (by exact_mod_cast hb0) hsp.le
  have ha1 : a < 1 := (div_lt_one hsp).2 (by rw [hsp_eq]; exact_mod_cast hbS)
  have h1a_eq : 1 - ENNReal.ofReal (bStar : ℝ) * ν = ENNReal.ofReal (1 - a) := by
    rw [hνR, ← ENNReal.ofReal_mul (by exact_mod_cast hb0), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (by positivity)]
    congr 1; simp only [a]; ring
  rw [h1a_eq, ← ENNReal.ofReal_pow (sub_nonneg.2 ha1.le)]
  refine (budget_zero_le_exp x hx).trans (ENNReal.ofReal_le_ofReal ?_)
  set cQ : ℚ := bStar / (1 - bStar / (2 : ℚ) ^ digestBits) - 1
  set uLoQ : ℚ := (xLo : ℚ) / (2 : ℚ) ^ digestBits
  have huLo_pos : (0 : ℝ) < uLoQ := by
    have : (0 : ℝ) < xLo := by exact_mod_cast (by omega : 0 < xLo)
    simp only [uLoQ, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]; positivity
  have hu_le : (uLoQ : ℝ) ≤ (x : ℝ) / spaceReal := by
    simp only [uLoQ, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, ← hsp_eq]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hsp.le
  have hexpUp : Real.exp ((uLoQ : ℝ) * (cQ : ℝ)) ≤ (expUp (uLoQ * cQ) 4 64 : ℝ) := by
    have h1 := exp_le_expUp (uLoQ * cQ) 4 64 (mul_nonneg (by unfold uLoQ; positivity) hc0)
      (by norm_num at harg ⊢; exact harg)
    simpa [Rat.cast_mul] using h1
  have h1uLo_nn : 0 ≤ 1 - (uLoQ : ℝ) := by
    have hxLoS : (xLo : ℝ) < spaceReal := lt_of_le_of_lt (by exact_mod_cast hle) hx
    simp only [uLoQ, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat, ← hsp_eq]
    rw [sub_nonneg, div_le_one hsp]; linarith
  have hchkR : (1 - (uLoQ : ℝ)) * Real.exp ((uLoQ : ℝ) * (cQ : ℝ)) ≤ 1 := by
    rcases hchk with hc1 | hexp_chk
    · have huc_le : (uLoQ : ℝ) * (cQ : ℝ) ≤ (uLoQ : ℝ) := by
        have : (cQ : ℝ) ≤ 1 := by exact_mod_cast hc1
        nlinarith
      calc (1 - (uLoQ : ℝ)) * Real.exp ((uLoQ : ℝ) * (cQ : ℝ))
          ≤ (1 - (uLoQ : ℝ)) * Real.exp (uLoQ : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 huc_le) h1uLo_nn
        _ ≤ Real.exp (-(uLoQ : ℝ)) * Real.exp (uLoQ : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(uLoQ : ℝ))]) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    · calc (1 - (uLoQ : ℝ)) * Real.exp ((uLoQ : ℝ) * (cQ : ℝ))
          ≤ (1 - (uLoQ : ℝ)) * (expUp (uLoQ * cQ) 4 64 : ℝ) := mul_le_mul_of_nonneg_left hexpUp h1uLo_nn
        _ ≤ 1 := by
            have hq : (((1 - uLoQ) * expUp (uLoQ * cQ) 4 64 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hexp_chk
            simpa using hq
  have h1u := one_sub_le_exp_of_le (by exact_mod_cast hc0) huLo_pos hu_le hchkR
  have hc1_eq : (cQ : ℝ) + 1 = (bStar : ℝ) / (1 - a) := by
    simp only [cQ, a, hsp_eq, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]; ring
  calc (1 - (x : ℝ) / spaceReal) * Real.exp (-((x : ℝ) / spaceReal))
      ≤ Real.exp (-((x : ℝ) / spaceReal) * (cQ : ℝ)) * Real.exp (-((x : ℝ) / spaceReal)) :=
        mul_le_mul_of_nonneg_right h1u (Real.exp_pos _).le
    _ = Real.exp (-((x : ℝ) / spaceReal) * ((cQ : ℝ) + 1)) := by rw [← Real.exp_add]; congr 1; ring
    _ = Real.exp ((x : ℝ) * (-a / (1 - a))) := by
        rw [hc1_eq]; congr 1; simp only [a]; field_simp [hsp.ne', (sub_pos.2 ha1).ne']
    _ = (Real.exp (-a / (1 - a))) ^ x := Real.exp_nat_mul _ x
    _ ≤ (1 - a) ^ x := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_div_le_one_sub ha0 ha1) x

theorem wbarOf_mul_landing_le [Params] {x xHi : ℕ} (hle : x ≤ xHi)
    (hfairHi : xHi + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf xHi + (2 * H0.scanM - 1) ≤ 2 ^ digestBits) :
    H0.LmaxOf x ≤ H0.LmaxOf xHi ∧
    FairS (H0.wbarOf x) (x + digestAttemptLimit) (H0.LmaxOf x) ∧
    landing * H0.wbarOf x ≤ ENNReal.ofReal ((((2 * (H0.scanM : ℚ) - 1) /
      ((H0.scanM : ℚ) * ((2 : ℚ) ^ digestBits - ((xHi + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf xHi : ℕ) : ℚ))) : ℚ) : ℝ)) := by
  have hLm : H0.LmaxOf x ≤ H0.LmaxOf xHi := by
    unfold H0.LmaxOf
    have : (x + 64 * H0.scanM - 1) / (64 * H0.scanM) ≤ (xHi + 64 * H0.scanM - 1) / (64 * H0.scanM) :=
      Nat.div_le_div_right (by omega)
    omega
  have hfair_q : x + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf x + (2 * H0.scanM - 1) ≤ 2 ^ digestBits := by
    have : (H0.scanM - 1) * H0.LmaxOf x ≤ (H0.scanM - 1) * H0.LmaxOf xHi := Nat.mul_le_mul_left _ hLm
    omega
  refine ⟨hLm, by simpa [digestAttemptLimit] using H0.fair_of x hfair_q, ?_⟩
  rw [H0.landing_eq_M]
  unfold H0.wbarOf
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hMpos : (0 : ℝ) < H0.scanM := by exact_mod_cast H0.scanM_pos
  have hdenHi_le : H0.denOf xHi ≤ H0.denOf x := by
    unfold H0.denOf
    have : (H0.scanM - 1) * H0.LmaxOf x ≤ (H0.scanM - 1) * H0.LmaxOf xHi := Nat.mul_le_mul_left _ hLm
    omega
  have hdenHi_pos : (0 : ℝ) < H0.denOf xHi := by
    unfold H0.denOf
    have hM1 : 1 ≤ H0.scanM := H0.scanM_pos
    exact_mod_cast (by omega : 0 < 2 ^ digestBits - (xHi + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf xHi))
  have hdenHi_eq : (H0.denOf xHi : ℝ) = (2 : ℝ) ^ digestBits - ((xHi + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf xHi : ℕ) : ℝ) := by
    unfold H0.denOf
    rw [Nat.cast_sub (by omega)]
    push_cast; rfl
  have hnum_nn : (0 : ℝ) ≤ 2 * (H0.scanM : ℝ) - 1 := by
    have : (1 : ℝ) ≤ H0.scanM := by exact_mod_cast H0.scanM_pos
    linarith
  have h1 : 1 / (H0.scanM : ℝ) * ((2 * (H0.scanM : ℝ) - 1) / (H0.denOf x : ℝ)) ≤
      1 / (H0.scanM : ℝ) * ((2 * (H0.scanM : ℝ) - 1) / (H0.denOf xHi : ℝ)) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hnum_nn hdenHi_pos (by exact_mod_cast hdenHi_le)) (by positivity)
  refine h1.trans (le_of_eq ?_)
  have hdenHi_ne : (2 : ℝ) ^ digestBits - ((xHi : ℝ) + 2 ^ 32 + ((H0.scanM - 1 : ℕ) : ℝ) * (H0.LmaxOf xHi : ℝ)) ≠ 0 := by
    have h0 := hdenHi_pos.ne'
    rw [hdenHi_eq] at h0; push_cast at h0
    have h32 : (4294967296 : ℝ) = (2 : ℝ) ^ 32 := by norm_num
    rwa [h32] at h0
  rw [hdenHi_eq]; push_cast
  field_simp [hMpos.ne', hdenHi_ne]

theorem price_le_one [Params] (d : Multiset View) : price d ≤ 1 := by
  rw [price_decomp]
  have hκ_eq : κE = ((2 ^ totalHeight : ℕ) : ℝ≥0∞)⁻¹ := by
    unfold κE landing
    rw [Fintype.card_fin, ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    congr 1; norm_cast; rw [← pow_add, Nat.sub_add_cancel Params.subtreeHeight_le]
  calc ∑ l : Idx, κE * yM (marksAt l d)
      ≤ ∑ _l : Idx, κE * 1 := Finset.sum_le_sum fun l _ => mul_le_mul_right (yM_le_one _) κE
    _ = ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞) * κE := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    _ ≤ 1 := by
        rw [hκ_eq, ← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)),
          one_mul]
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) Params.subtreeHeight_le

theorem priceNear_le_forsTrees [Params] (d : Multiset View) : priceNear d ≤ (forsTrees : ℝ≥0∞) := by
  unfold priceNear; rw [priceNearU_decomp]
  have hκ_eq : κE = ((2 ^ totalHeight : ℕ) : ℝ≥0∞)⁻¹ := by
    unfold κE landing
    rw [Fintype.card_fin, ← ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
    congr 1; norm_cast; rw [← pow_add, Nat.sub_add_cancel Params.subtreeHeight_le]
  calc ∑ l : Idx, κE * yNU (marksAt l d)
      ≤ ∑ _l : Idx, κE * (forsTrees : ℝ≥0∞) := Finset.sum_le_sum fun l _ => mul_le_mul_right (yNU_le _) κE
    _ = ((2 ^ subtreeHeight : ℕ) : ℝ≥0∞) * κE * (forsTrees : ℝ≥0∞) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 1 * (forsTrees : ℝ≥0∞) := by
        refine mul_le_mul_left ?_ _
        rw [hκ_eq, ← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)),
          one_mul]
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) Params.subtreeHeight_le
    _ = _ := one_mul _

theorem cHit_slack_absorb [Params] {x xHi Q : ℕ} (hx1 : 1 ≤ x) (hxHi : x ≤ xHi) (h2x : 2 * xHi < 2 ^ digestBits)
    (hN38 : signatureLimit < 2 ^ 38) (Pwin : ℝ≥0∞)
    (hmain : cHit * Pwin ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (((1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (xHi : ℚ)) : ℚ) : ℝ) +
      lam (H0.LmaxOf x) 0 x + (x : ℝ≥0∞) * ν * ν +
      ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) * expectedFail) :
    Pwin + 2 * ((Q : ℝ≥0∞) / 2 ^ 256) ≤
      ((x + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (digestBits - 1) : ℕ) : ℝ≥0∞) +
        2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  have hD : digestBits = 144 := digestBits_eq
  set T : ℝ≥0∞ := ((x + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (digestBits - 1) : ℕ) : ℝ≥0∞)
  have hT_eq : T = ENNReal.ofReal (((x : ℝ) + 1) / (2 : ℝ) ^ 143) := by
    unfold T; rw [hD, show 144 - 1 = 143 by norm_num,
      ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 143)]
    congr 1
    · rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
    · exact two_pow_eq_ofReal 143
  have h2xν_eq : 2 * (x : ℝ≥0∞) * ν * ENNReal.ofReal (((1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (xHi : ℚ)) : ℚ) : ℝ) ≤
      ENNReal.ofReal ((1 - 1 / (2 : ℝ) ^ 40) * (((x : ℝ) + 1) / (2 : ℝ) ^ 143)) := by
    have hνR : ν = ENNReal.ofReal (1 / (2 : ℝ) ^ 144) := by
      unfold ν; rw [hD, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      congr 1; exact two_pow_ennreal_eq_ofReal 144
    rw [hνR, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_natCast x,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hxle : (x : ℝ) ≤ xHi := by exact_mod_cast hxHi
    have h1 : (x : ℝ) * (1 + 1 / (xHi : ℝ)) ≤ (x : ℝ) + 1 := by
      rw [mul_add, mul_one, mul_one_div]
      have : (x : ℝ) / (xHi : ℝ) ≤ 1 := (div_le_one (lt_of_lt_of_le hx_pos hxle)).2 hxle
      linarith
    have h2 : 2 * (x : ℝ) * (1 / (2 : ℝ) ^ 144) * ((1 - 1 / (2 : ℝ) ^ 40) * (1 + 1 / (xHi : ℝ))) =
        (1 - 1 / (2 : ℝ) ^ 40) * (((x : ℝ) * (1 + 1 / (xHi : ℝ))) / (2 : ℝ) ^ 143) := by ring
    push_cast; rw [h2]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h1 (by positivity)) (by norm_num)
  have hlam := H0.lam_start_le_pow x 512 le_rfl
  have hfail := expectedFail_le_pow 512 le_rfl
  have hcHit_eq : cHit = ENNReal.ofReal (1 - 1 / (2 : ℝ) ^ 112) := by
    unfold cHit digestAttemptLimit
    rw [GraphView.card_randomness, hD, two_pow_eq_ofReal 32, two_pow_eq_ofReal 144,
      ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (by positivity)]
    congr 1
    have hpow : (2 : ℝ) ^ 144 = (2 : ℝ) ^ 32 * (2 : ℝ) ^ 112 := by rw [← pow_add]
    rw [hpow]; field_simp [(by positivity : (2 : ℝ) ^ 32 ≠ 0), (by positivity : (2 : ℝ) ^ 112 ≠ 0)]
  have hPwin_le : Pwin + 2 * (((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ 256) ≤ T := by
    have hc_pos : cHit ≠ 0 := by rw [hcHit_eq]; exact (ENNReal.ofReal_pos.2 (by norm_num)).ne'
    have hc_nt : cHit ≠ ⊤ := by rw [hcHit_eq]; exact ENNReal.ofReal_ne_top
    rw [← ENNReal.mul_le_mul_iff_right hc_pos hc_nt, mul_add]
    have h4x : (((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞)) ≤ ENNReal.ofReal ((2 : ℝ) ^ 146) := by
      rw [← ENNReal.ofReal_natCast]; refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 4 * (x + signatureLimit) ≤ 2 ^ 146 := by rw [hD] at h2x; omega
      exact_mod_cast h1
    have hpow512 : (2 : ℝ≥0∞)⁻¹ ^ 512 = ENNReal.ofReal (1 / (2 : ℝ) ^ 512) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.inv_pow,
        two_pow_ennreal_eq_ofReal 512]
    have h256 : cHit * (2 * (((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ 256)) ≤
        ENNReal.ofReal ((1 / (2 : ℝ) ^ 112) * (((x : ℝ) + 1) / (2 : ℝ) ^ 143)) := by
      calc cHit * (2 * (((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ 256))
          ≤ 1 * (2 * (((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ 256)) := mul_le_mul_left cHit_le_one _
        _ = ENNReal.ofReal ((1 / (2 : ℝ) ^ 112) * (((x : ℝ) + 1) / (2 : ℝ) ^ 143)) := by
            rw [one_mul, two_pow_ennreal_eq_ofReal 256, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
              show ((x + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((x : ℝ) + 1) by rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl,
              ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
            congr 1
            have hpow : (2 : ℝ) ^ 256 = 2 * (2 : ℝ) ^ 112 * (2 : ℝ) ^ 143 := by ring
            rw [hpow]; field_simp [(by positivity : (2 : ℝ) ^ 112 ≠ 0), (by positivity : (2 : ℝ) ^ 143 ≠ 0)]
    have hpair : (x : ℝ≥0∞) * ν * ν ≤
        ENNReal.ofReal ((1 / (2 : ℝ) ^ 145) * (((x : ℝ) + 1) / (2 : ℝ) ^ 143)) := by
      have hνR : ν = ENNReal.ofReal (1 / (2 : ℝ) ^ 144) := by
        unfold ν; rw [hD, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
        congr 1; exact two_pow_ennreal_eq_ofReal 144
      rw [hνR, ← ENNReal.ofReal_natCast x, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow : (2 : ℝ) ^ 144 * (2 : ℝ) ^ 144 = (2 : ℝ) ^ 145 * (2 : ℝ) ^ 143 := by ring
      have hxle : (x : ℝ) ≤ (x : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
      calc (x : ℝ) * (1 / (2 : ℝ) ^ 144) * (1 / (2 : ℝ) ^ 144)
          = (x : ℝ) / ((2 : ℝ) ^ 144 * (2 : ℝ) ^ 144) := by ring
        _ = (1 / (2 : ℝ) ^ 145) * ((x : ℝ) / (2 : ℝ) ^ 143) := by rw [hpow]; ring
        _ ≤ (1 / (2 : ℝ) ^ 145) * (((x : ℝ) + 1) / (2 : ℝ) ^ 143) := by gcongr
    have hL : cHit * Pwin ≤ ENNReal.ofReal ((1 - 1 / (2 : ℝ) ^ 40) * (((x : ℝ) + 1) / (2 : ℝ) ^ 143) +
        1 / (2 : ℝ) ^ 512 + (1 / (2 : ℝ) ^ 145) * (((x : ℝ) + 1) / (2 : ℝ) ^ 143) +
        (2 : ℝ) ^ 146 * (1 / (2 : ℝ) ^ 512)) := by
      calc cHit * Pwin
          ≤ ENNReal.ofReal ((1 - 1 / (2 : ℝ) ^ 40) * (((x : ℝ) + 1) / (2 : ℝ) ^ 143)) +
            ENNReal.ofReal (1 / (2 : ℝ) ^ 512) +
            ENNReal.ofReal ((1 / (2 : ℝ) ^ 145) * (((x : ℝ) + 1) / (2 : ℝ) ^ 143)) +
            ENNReal.ofReal ((2 : ℝ) ^ 146) * ENNReal.ofReal (1 / (2 : ℝ) ^ 512) := by
              refine hmain.trans (add_le_add (add_le_add (add_le_add h2xν_eq ?_) hpair) ?_)
              · rwa [hpow512] at hlam
              · refine mul_le_mul' h4x ?_; rwa [hpow512] at hfail
        _ = _ := by
              rw [← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
    calc cHit * Pwin + cHit * (2 * (((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ 256))
        ≤ ENNReal.ofReal ((1 - 1 / (2 : ℝ) ^ 40) * (((x : ℝ) + 1) / (2 : ℝ) ^ 143) +
            1 / (2 : ℝ) ^ 512 + (1 / (2 : ℝ) ^ 145) * (((x : ℝ) + 1) / (2 : ℝ) ^ 143) +
            (2 : ℝ) ^ 146 * (1 / (2 : ℝ) ^ 512)) +
          ENNReal.ofReal ((1 / (2 : ℝ) ^ 112) * (((x : ℝ) + 1) / (2 : ℝ) ^ 143)) := add_le_add hL h256
      _ = ENNReal.ofReal (((1 - 1 / (2 : ℝ) ^ 40) * (((x : ℝ) + 1) / (2 : ℝ) ^ 143) +
            1 / (2 : ℝ) ^ 512 + (1 / (2 : ℝ) ^ 145) * (((x : ℝ) + 1) / (2 : ℝ) ^ 143) +
            (2 : ℝ) ^ 146 * (1 / (2 : ℝ) ^ 512)) +
            (1 / (2 : ℝ) ^ 112) * (((x : ℝ) + 1) / (2 : ℝ) ^ 143)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ ENNReal.ofReal ((1 - 1 / (2 : ℝ) ^ 112) * (((x : ℝ) + 1) / (2 : ℝ) ^ 143)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hx1R : (2 : ℝ) ≤ (x : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ x + 1)
          have hTmin : (1 : ℝ) / (2 : ℝ) ^ 142 ≤ ((x : ℝ) + 1) / (2 : ℝ) ^ 143 := by
            have : (2 : ℝ) / (2 : ℝ) ^ 143 = 1 / (2 : ℝ) ^ 142 := by norm_num
            rw [← this]; exact div_le_div_of_nonneg_right hx1R (by positivity)
          have hnum : (1 : ℝ) / (2 : ℝ) ^ 512 + (2 : ℝ) ^ 146 * (1 / (2 : ℝ) ^ 512) ≤
              (1 / (2 : ℝ) ^ 40 - 2 / (2 : ℝ) ^ 112 - 1 / (2 : ℝ) ^ 145) * (1 / (2 : ℝ) ^ 142) := by
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 146 := one_le_pow₀ (by norm_num)
            have h2 : (1 : ℝ) / (2 : ℝ) ^ 512 + (2 : ℝ) ^ 146 * (1 / (2 : ℝ) ^ 512) ≤
                (2 : ℝ) ^ 147 / (2 : ℝ) ^ 512 := by
              have h147 : (2 : ℝ) ^ 147 = (2 : ℝ) ^ 146 + (2 : ℝ) ^ 146 := by ring
              have hpos : (0 : ℝ) < (2 : ℝ) ^ 512 := by positivity
              rw [h147, add_div, mul_one_div]
              exact add_le_add (div_le_div_of_nonneg_right h1 hpos.le) le_rfl
            have h3 : (2 : ℝ) ^ 147 / (2 : ℝ) ^ 512 = 1 / (2 : ℝ) ^ 365 := by
              have : (2 : ℝ) ^ 512 = (2 : ℝ) ^ 147 * (2 : ℝ) ^ 365 := by rw [← pow_add]
              rw [this]; field_simp [(by positivity : (2 : ℝ) ^ 147 ≠ 0), (by positivity : (2 : ℝ) ^ 365 ≠ 0)]
            have h4 : (1 : ℝ) / (2 : ℝ) ^ 365 ≤ 1 / (2 : ℝ) ^ 183 :=
              one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
            have h5 : (1 : ℝ) / (2 : ℝ) ^ 183 = (1 / (2 : ℝ) ^ 41) * (1 / (2 : ℝ) ^ 142) := by
              have : (2 : ℝ) ^ 183 = (2 : ℝ) ^ 41 * (2 : ℝ) ^ 142 := by rw [← pow_add]
              rw [this]; field_simp [(by positivity : (2 : ℝ) ^ 41 ≠ 0), (by positivity : (2 : ℝ) ^ 142 ≠ 0)]
            have h6 : (1 : ℝ) / (2 : ℝ) ^ 41 ≤ 1 / (2 : ℝ) ^ 40 - 2 / (2 : ℝ) ^ 112 - 1 / (2 : ℝ) ^ 145 := by norm_num
            have h7 : (1 / (2 : ℝ) ^ 41) * (1 / (2 : ℝ) ^ 142) ≤
                (1 / (2 : ℝ) ^ 40 - 2 / (2 : ℝ) ^ 112 - 1 / (2 : ℝ) ^ 145) * (1 / (2 : ℝ) ^ 142) :=
              mul_le_mul_of_nonneg_right h6 (by positivity)
            linarith
          nlinarith
      _ = cHit * T := by rw [hcHit_eq, hT_eq, ENNReal.ofReal_mul (by norm_num)]
  calc Pwin + 2 * ((Q : ℝ≥0∞) / 2 ^ 256)
      ≤ Pwin + (2 * (((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ 256) + 2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256)) :=
        add_le_add le_rfl (seedTerm_split Q (x + 1))
    _ = (Pwin + 2 * (((x + 1 : ℕ) : ℝ≥0∞) / 2 ^ 256)) + 2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by ring
    _ ≤ T + 2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) := add_le_add hPwin_le le_rfl

/-- Helper: `cellProb μ c > 0` for `μ > 0` and `cellSum c ≤ 2^b`, hence `0 ≤ env.cellP.getD i 0`. -/
theorem env_cellP_nonneg [Params] {env : PoisEnvCert} (hp : PoisEnvProps env) {i : ℕ} (hi : i < env.cells.length) :
    (0 : ℝ) ≤ env.cellP.getD i 0 := by
  have hc_sum : cellSum (env.cells.getD i (0, 0, 0, 0)) ≤ 2 ^ subtreeHeight := by
    rw [List.getD_eq_getElem _ _ hi]; exact hp.hcells_sum _ (List.getElem_mem hi)
  have hprob_pos : 0 < cellProb (envMu env) (env.cells.getD i (0, 0, 0, 0)) := by
    unfold cellProb
    have hcnt : 0 < cellCount (2 ^ subtreeHeight) (env.cells.getD i (0, 0, 0, 0)) := by
      unfold cellCount; unfold cellSum at hc_sum
      have := Nat.choose_pos (by omega : (env.cells.getD i (0,0,0,0)).1 ≤ 2 ^ subtreeHeight)
      have := Nat.choose_pos (by omega : (env.cells.getD i (0,0,0,0)).2.1 ≤ 2 ^ subtreeHeight - (env.cells.getD i (0,0,0,0)).1)
      have := Nat.choose_pos (by omega : (env.cells.getD i (0,0,0,0)).2.2.1 ≤ 2 ^ subtreeHeight - (env.cells.getD i (0,0,0,0)).1 - (env.cells.getD i (0,0,0,0)).2.1)
      have := Nat.choose_pos (by omega : (env.cells.getD i (0,0,0,0)).2.2.2 ≤ 2 ^ subtreeHeight - (env.cells.getD i (0,0,0,0)).1 - (env.cells.getD i (0,0,0,0)).2.1 - (env.cells.getD i (0,0,0,0)).2.2.1)
      positivity
    have hpw_pos : ∀ n, 0 < poisW (envMu env) n := fun n => by
      rw [poisW_eq_pR, ENNReal.ofReal_pos]; unfold pR
      have hμR : (0 : ℝ) < (envMu env : ℝ) := by rw [hp.hμ_eq]; exact_mod_cast hp.hμ_pos
      positivity
    refine pos_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_) ?_)
    · exact_mod_cast hcnt.ne'
    · exact pow_ne_zero _ (hpw_pos 6).ne'
    · exact pow_ne_zero _ (hpw_pos 7).ne'
    · exact pow_ne_zero _ (hpw_pos 8).ne'
    · exact pow_ne_zero _ (hpw_pos 9).ne'
    · exact pow_ne_zero _ (pSm_pos _).ne'
  by_contra hlt; push Not at hlt
  have hge := hp.hcellP_ge i hi; rw [ENNReal.ofReal_eq_zero.2 hlt.le] at hge
  exact hprob_pos.not_ge hge

theorem excCells_term_nonneg {p a0 : ℚ} (xLo : ℕ) (hp : (0 : ℝ) ≤ p) (ha0 : 0 ≤ a0) (ha1 : a0 < 1) :
    let lin := (xLo : ℚ) * a0
    let expB := if (xLo : ℚ) * a0 / (1 - a0) < 16 then 1 - 1 / expUp ((xLo : ℚ) * a0 / (1 - a0)) 4 64 else 1
    (0 : ℝ) ≤ ((p * (if lin ≤ expB then lin else expB) : ℚ) : ℝ) := by
  intro lin expB
  rw [Rat.cast_mul]; refine mul_nonneg hp ?_
  split_ifs with hle
  · dsimp only [lin]; rw [Rat.cast_mul, Rat.cast_natCast]; exact mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast ha0)
  · dsimp only [expB]
    split_ifs with hlt
    · rw [Rat.cast_sub, Rat.cast_div, Rat.cast_one]
      have harg_nn : (0 : ℚ) ≤ (xLo : ℚ) * a0 / (1 - a0) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) ha0) (by linarith)
      have he1 : (1 : ℝ) ≤ (expUp ((xLo : ℚ) * a0 / (1 - a0)) 4 64 : ℝ) :=
        (Real.one_le_exp (by exact_mod_cast harg_nn)).trans
          (exp_le_expUp _ 4 64 harg_nn (by norm_num at hlt ⊢; exact hlt))
      have : 1 / (expUp ((xLo : ℚ) * a0 / (1 - a0)) 4 64 : ℝ) ≤ 1 := (div_le_one (by linarith)).2 he1
      linarith
    · norm_num

/-- Bound on `startVal wbar (excFn x) x / (2 * x * ν)` from `excTab` and `envE`. -/
theorem excRat_sound [Params] (hHD : totalHeight ≤ digestBits)
    {envE : PoisEnvCert} (hpE : PoisEnvProps envE)
    {excTab : HingeTableCert}
    (_htab_len : excTab.certs.length = envE.cells.length)
    (htab_ok : ∀ i < envE.cells.length,
      let ch := excTab.certs.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
      (0 : ℚ) ≤ ch.val ∧
      cellExpect (envMu envE) (envE.cells.getD i (0, 0, 0, 0))
        (fun d => (∑ l : Idx, varMark 0 (marksAt l d)) - ENNReal.ofReal (excTab.thr : ℝ)) ≤
        ENNReal.ofReal (ch.val : ℝ))
    {xLo xHi x : ℕ} (hxLo : 1 ≤ xLo) (hleLo : xLo ≤ x) (hleHi : x ≤ xHi) (h2x : 2 * xHi < 2 ^ digestBits)
    {wbar : ℝ≥0∞} (hwbar : wbar ≤ 1)
    {xlw : ℚ} (hxlw : (x : ℝ) * (landing * wbar).toReal ≤ (xlw : ℝ)) (hxlw16 : xlw < 16)
    (hb0 : 0 ≤ excTab.thr) (hbS : excTab.thr < (2 : ℚ) ^ digestBits)
    (hc0 : 0 ≤ excTab.thr / (1 - excTab.thr / (2 : ℚ) ^ digestBits) - 1)
    (harg : ((xLo : ℚ) / (2 : ℚ) ^ digestBits) * (excTab.thr / (1 - excTab.thr / (2 : ℚ) ^ digestBits) - 1) < 16)
    (hchk : excTab.thr / (1 - excTab.thr / (2 : ℚ) ^ digestBits) - 1 ≤ 1 ∨
      (1 - (xLo : ℚ) / (2 : ℚ) ^ digestBits) *
      expUp (((xLo : ℚ) / (2 : ℚ) ^ digestBits) * (excTab.thr / (1 - excTab.thr / (2 : ℚ) ^ digestBits) - 1)) 4 64 ≤ 1)
    (ha0lt : ∀ i < envE.cells.length,
      (excTab.certs.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).val < (2 : ℚ) ^ digestBits - excTab.thr) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let uLo : ℚ := (xLo : ℚ) / S
    let bLoUb : ℚ := (1 - uLo) / expLow uLo 16 64
    let binE : ℚ := expUp xlw 4 64 / (2 : ℚ) ^ (envE.kMax + 1)
    let excCells : ℚ := ((List.range envE.cells.length).map fun i =>
      let p := envE.cellP.getD i 0
      let h := (excTab.certs.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).val
      let a0 := h / (S - excTab.thr)
      let lin := (xLo : ℚ) * a0
      let expB := if (xLo : ℚ) * a0 / (1 - a0) < 16 then
          1 - 1 / expUp ((xLo : ℚ) * a0 / (1 - a0)) 4 64 else 1
      p * (if lin ≤ expB then lin else expB)).sum
    let excRest : ℚ := if bLoUb * envE.restProb ≤ uLo * envE.restP then bLoUb * envE.restProb else uLo * envE.restP
    let excRat : ℚ := ((bLoUb * excCells + excRest) / (1 - envE.tail) + binE) / (2 * uLo)
    startVal wbar (excFn x) x ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ) := by
  intro S uLo bLoUb binE excCells excRest excRat
  have hxS : (x : ℝ) < spaceReal := by
    unfold spaceReal; exact_mod_cast (by omega : x < 2 ^ digestBits)
  have hxLoS : (xLo : ℝ) < spaceReal := lt_of_le_of_lt (by exact_mod_cast hleLo) hxS
  have hS_pos : (0 : ℝ) < S := by unfold S; positivity
  have hsp_eq : spaceReal = (S : ℝ) := by unfold spaceReal S; push_cast; rfl
  have hμ_pos : (0 : ℝ≥0) < envMu envE := by
    change (0 : ℝ) < (envMu envE : ℝ); rw [hpE.hμ_eq]; exact_mod_cast hpE.hμ_pos
  have ht1 : ENNReal.ofReal (envE.tail : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by exact_mod_cast hpE.htail_lt1)
  have h1t_pos : (0 : ℝ) < 1 - (envE.tail : ℝ) := by
    have hlt1 : (envE.tail : ℝ) < 1 := by exact_mod_cast hpE.htail_lt1
    linarith
  -- Step 1: Monotone Poissonization for `excFn x`
  have hpois := startVal_le_poisIID_mono_mul wbar hwbar x envE.kMax (envMu envE) hμ_pos
    (excFn_mono x) (excFn_le_one x) hpE.hpois_tail ht1
  -- Step 2: Upper bound on `budget 0 x`
  have hbUb : budget 0 x ≤ ENNReal.ofReal (bLoUb : ℝ) := by
    refine (budget_zero_anti hleLo hxS).trans ((budget_zero_le_exp xLo hxLoS).trans (ENNReal.ofReal_le_ofReal ?_))
    have huLo_nn : (0 : ℚ) ≤ uLo := by unfold uLo S; positivity
    have he1 : (1 : ℝ) ≤ (expLow uLo 16 64 : ℝ) := by exact_mod_cast one_le_expLow uLo 16 64 huLo_nn
    have he2 : (expLow uLo 16 64 : ℝ) ≤ Real.exp (uLo : ℝ) := expLow_le uLo 16 64 huLo_nn
    have huR : (xLo : ℝ) / spaceReal = (uLo : ℝ) := by simp only [uLo, hsp_eq, Rat.cast_div, Rat.cast_natCast]
    have h1u_nn : 0 ≤ 1 - (uLo : ℝ) := by rw [← huR, sub_nonneg, div_le_one spaceReal_pos]; linarith
    rw [huR, Real.exp_neg, ← div_eq_mul_inv]
    simp only [bLoUb, Rat.cast_div, Rat.cast_sub, Rat.cast_one]
    exact div_le_div_of_nonneg_left h1u_nn (by linarith) he2
  have hbUb_nn : (0 : ℝ) ≤ bLoUb := by
    have huLo_nn : (0 : ℚ) ≤ uLo := by unfold uLo S; positivity
    have he1 : (1 : ℝ) ≤ (expLow uLo 16 64 : ℝ) := by exact_mod_cast one_le_expLow uLo 16 64 huLo_nn
    have h1u_nn : (0 : ℝ) ≤ 1 - (uLo : ℝ) := by
      have : (xLo : ℝ) < (S : ℝ) := by rw [← hsp_eq]; exact hxLoS
      simp only [uLo, Rat.cast_div, Rat.cast_natCast]; rw [sub_nonneg, div_le_one hS_pos]; linarith
    simp only [bLoUb, Rat.cast_div, Rat.cast_sub, Rat.cast_one]; exact div_nonneg h1u_nn (by linarith)
  -- Step 3: Cell decomposition of `poisIID (envMu envE) (avgK (excFn x)) 0`
  have hBpow := budget_zero_le_pow_bStar hxLo hleLo hxS hb0 hbS hc0 harg hchk
  have hS_e_pos : ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hS_e_nt : ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hν_eq : ν = ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ := by unfold ν; push_cast; rfl
  have hS_mul_ν : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * ν = 1 := by rw [hν_eq, ENNReal.mul_inv_cancel hS_e_pos hS_e_nt]
  have hbStar_lt1 : ENNReal.ofReal (excTab.thr : ℝ) * ν < 1 := by
    have hνR : ν = ENNReal.ofReal (1 / (S : ℝ)) := by
      rw [hν_eq, one_div, ENNReal.ofReal_inv_of_pos hS_pos]
      congr 1; unfold S; rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
    rw [hνR, ← ENNReal.ofReal_mul (by exact_mod_cast hb0), ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by
      rw [mul_one_div, div_lt_one hS_pos]; unfold S; exact_mod_cast hbS)
  have hcell_bound : ∀ i < envE.cells.length,
      cellProb (envMu envE) (envE.cells.getD i (0, 0, 0, 0)) *
        cellExpect (envMu envE) (envE.cells.getD i (0, 0, 0, 0)) (excFn x) ≤
      ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (bLoUb : ℝ) *
        (let p := envE.cellP.getD i 0
         let h := (excTab.certs.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).val
         let a0 := h / (S - excTab.thr)
         let lin := (xLo : ℚ) * a0
         let expB := if (xLo : ℚ) * a0 / (1 - a0) < 16 then 1 - 1 / expUp ((xLo : ℚ) * a0 / (1 - a0)) 4 64 else 1
         ((p * (if lin ≤ expB then lin else expB) : ℚ) : ℝ))) := by
    intro i hi
    set c := envE.cells.getD i (0, 0, 0, 0)
    have hc_sum : cellSum c ≤ 2 ^ subtreeHeight := by
      rw [show c = envE.cells[i]'hi from List.getD_eq_getElem _ _ hi]
      exact hpE.hcells_sum _ (List.getElem_mem hi)
    have ⟨hh0, hch_le⟩ := htab_ok i hi
    set hQ := (excTab.certs.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).val
    set a0Q : ℚ := hQ / (S - excTab.thr)
    have hSb_pos : (0 : ℝ) < (S : ℝ) - (excTab.thr : ℝ) := by
      have hltS : (excTab.thr : ℝ) < S := by unfold S; exact_mod_cast hbS
      linarith
    have ha0_nnQ : (0 : ℚ) ≤ a0Q := div_nonneg hh0 (sub_nonneg.2 hbS.le)
    have ha0_lt1Q : a0Q < 1 := (div_lt_one (sub_pos.2 hbS)).2 (ha0lt i hi)
    have ha0_nn : (0 : ℝ) ≤ a0Q := by exact_mod_cast ha0_nnQ
    have ha0_lt1 : (a0Q : ℝ) < 1 := by exact_mod_cast ha0_lt1Q
    -- Jensen on `excFn_le_budget_hinge`
    have hratio_le : cellExpect (envMu envE) c (fun d => (price d - ENNReal.ofReal (excTab.thr : ℝ) * ν) /
        (1 - ENNReal.ofReal (excTab.thr : ℝ) * ν)) ≤ ENNReal.ofReal (a0Q : ℝ) := by
      have h1b_eq : 1 - ENNReal.ofReal (excTab.thr : ℝ) * ν = ENNReal.ofReal ((S : ℝ) - (excTab.thr : ℝ)) * ν := by
        have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (S : ℝ) * ν := by
          have : ENNReal.ofReal (S : ℝ) = ((2 ^ digestBits : ℕ) : ℝ≥0∞) := by
            unfold S; rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
          rw [this, hS_mul_ν]
        have hν_nt : ν ≠ ⊤ := by rw [hν_eq]; exact ENNReal.inv_ne_top.2 hS_e_pos
        rw [h1, ← ENNReal.sub_mul (fun _ _ => hν_nt), ← ENNReal.ofReal_sub (S : ℝ) (by exact_mod_cast hb0)]
      have hfun : (fun d => (price d - ENNReal.ofReal (excTab.thr : ℝ) * ν) /
            (1 - ENNReal.ofReal (excTab.thr : ℝ) * ν)) =
          fun d => (ENNReal.ofReal ((S : ℝ) - (excTab.thr : ℝ)))⁻¹ *
            ((∑ l : Idx, varMark 0 (marksAt l d)) - ENNReal.ofReal (excTab.thr : ℝ)) := by
        funext d
        rw [sum_varMark_eq hHD 0 d]; simp only [↓reduceIte]
        have hν_pos : ν ≠ 0 := by rw [hν_eq]; exact ENNReal.inv_ne_zero.2 hS_e_nt
        have hν_nt : ν ≠ ⊤ := by rw [hν_eq]; exact ENNReal.inv_ne_top.2 hS_e_pos
        rw [h1b_eq]
        calc (price d - ENNReal.ofReal (excTab.thr : ℝ) * ν) / (ENNReal.ofReal ((S : ℝ) - (excTab.thr : ℝ)) * ν)
            = (((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d * ν - ENNReal.ofReal (excTab.thr : ℝ) * ν) /
                (ENNReal.ofReal ((S : ℝ) - (excTab.thr : ℝ)) * ν) := by
              rw [mul_comm (((2 ^ digestBits : ℕ) : ℝ≥0∞)) (price d), mul_assoc, hS_mul_ν, mul_one]
          _ = ((((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d - ENNReal.ofReal (excTab.thr : ℝ)) * ν) /
                (ENNReal.ofReal ((S : ℝ) - (excTab.thr : ℝ)) * ν) := by rw [ENNReal.sub_mul (fun _ _ => hν_nt)]
          _ = (((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d - ENNReal.ofReal (excTab.thr : ℝ)) /
                ENNReal.ofReal ((S : ℝ) - (excTab.thr : ℝ)) := ENNReal.mul_div_mul_right _ _ hν_pos hν_nt
          _ = _ := by rw [div_eq_mul_inv, mul_comm]
      rw [hfun, cellExpect_const_mul]
      calc _ ≤ (ENNReal.ofReal ((S : ℝ) - (excTab.thr : ℝ)))⁻¹ * ENNReal.ofReal (hQ : ℝ) := mul_le_mul_right hch_le _
        _ = ENNReal.ofReal (a0Q : ℝ) := by
            rw [mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hSb_pos]; congr 1
            simp only [a0Q, Rat.cast_div, Rat.cast_sub]
    have hjen : cellExpect (envMu envE) c (excFn x) ≤
        budget 0 x * (1 - (1 - ENNReal.ofReal (a0Q : ℝ)) ^ x) := by
      calc cellExpect (envMu envE) c (excFn x)
          ≤ cellExpect (envMu envE) c (fun d => budget 0 x *
              (1 - (1 - (price d - ENNReal.ofReal (excTab.thr : ℝ) * ν) /
                (1 - ENNReal.ofReal (excTab.thr : ℝ) * ν)) ^ x)) :=
            cellExpect_mono _ c fun d => excFn_le_budget_hinge hxS hbStar_lt1 hBpow d
        _ = budget 0 x * cellExpect (envMu envE) c (fun d =>
              1 - (1 - (price d - ENNReal.ofReal (excTab.thr : ℝ) * ν) /
                (1 - ENNReal.ofReal (excTab.thr : ℝ) * ν)) ^ x) := cellExpect_const_mul _ c _ _
        _ ≤ budget 0 x * (1 - (1 - cellExpect (envMu envE) c (fun d =>
              (price d - ENNReal.ofReal (excTab.thr : ℝ) * ν) /
                (1 - ENNReal.ofReal (excTab.thr : ℝ) * ν))) ^ x) := by
            have hle1 : ∀ d, (price d - ENNReal.ofReal (excTab.thr : ℝ) * ν) /
                (1 - ENNReal.ofReal (excTab.thr : ℝ) * ν) ≤ 1 := fun d => by
              have hpos : 1 - ENNReal.ofReal (excTab.thr : ℝ) * ν ≠ 0 := (tsub_pos_of_lt hbStar_lt1).ne'
              have hnt : 1 - ENNReal.ofReal (excTab.thr : ℝ) * ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
              rw [ENNReal.div_le_iff_le_mul (Or.inl hpos) (Or.inl hnt), one_mul]
              exact tsub_le_tsub_right (price_le_one d) _
            exact mul_le_mul_right (cellExpect_jensen_one_sub_pow (envMu envE) c hle1 x) _
        _ ≤ budget 0 x * (1 - (1 - ENNReal.ofReal (a0Q : ℝ)) ^ x) :=
            mul_le_mul_right (tsub_le_tsub_left (pow_le_pow_left' (tsub_le_tsub_left hratio_le 1) x) 1) _
    -- Bound `1 - (1 - a0)^x ≤ (x / xLo) * min(lin, expB)` via `one_sub_pow_div_anti`!
    set linQ : ℚ := (xLo : ℚ) * a0Q
    set expBQ : ℚ := if (xLo : ℚ) * a0Q / (1 - a0Q) < 16 then 1 - 1 / expUp ((xLo : ℚ) * a0Q / (1 - a0Q)) 4 64 else 1
    have hpow_le : 1 - (1 - (a0Q : ℝ)) ^ x ≤ ((x : ℝ) / (xLo : ℝ)) * ((if linQ ≤ expBQ then linQ else expBQ : ℚ) : ℝ) := by
      have hxLo_pos : (0 : ℝ) < xLo := by exact_mod_cast (by omega : 0 < xLo)
      have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
      have hanti := one_sub_pow_div_anti ha0_nn ha0_lt1.le hxLo hleLo
      have h1 : 1 - (1 - (a0Q : ℝ)) ^ x ≤ ((x : ℝ) / (xLo : ℝ)) * (1 - (1 - (a0Q : ℝ)) ^ xLo) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hxLo_pos]
        have := (div_le_div_iff₀ hx_pos hxLo_pos).1 hanti; linarith
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hle_lin : 1 - (1 - (a0Q : ℝ)) ^ xLo ≤ (linQ : ℝ) := by
        have hber := one_sub_pow_le_mul (ENNReal.ofReal (a0Q : ℝ)) xLo
        have hL : 1 - (1 - ENNReal.ofReal (a0Q : ℝ)) ^ xLo = ENNReal.ofReal (1 - (1 - (a0Q : ℝ)) ^ xLo) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ha0_nn, ← ENNReal.ofReal_pow (by linarith),
            ← ENNReal.ofReal_sub 1 (pow_nonneg (by linarith) xLo)]
        have hR : (xLo : ℝ≥0∞) * ENNReal.ofReal (a0Q : ℝ) = ENNReal.ofReal (linQ : ℝ) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; congr 1
          simp only [linQ, Rat.cast_mul, Rat.cast_natCast]
        rw [hL, hR] at hber
        exact (ENNReal.ofReal_le_ofReal_iff (by simp only [linQ, Rat.cast_mul, Rat.cast_natCast]; positivity)).1 hber
      have hle_expB : 1 - (1 - (a0Q : ℝ)) ^ xLo ≤ (expBQ : ℝ) := by
        dsimp only [expBQ]
        split_ifs with hlt16
        · have harg_nn : (0 : ℚ) ≤ (xLo : ℚ) * a0Q / (1 - a0Q) :=
            div_nonneg (mul_nonneg (Nat.cast_nonneg _) ha0_nnQ) (by linarith)
          have heUp : Real.exp (((xLo : ℝ) * (a0Q : ℝ)) / (1 - (a0Q : ℝ))) ≤
              (expUp ((xLo : ℚ) * a0Q / (1 - a0Q)) 4 64 : ℝ) := by
            have h := exp_le_expUp ((xLo : ℚ) * a0Q / (1 - a0Q)) 4 64 harg_nn (by norm_num at hlt16 ⊢; exact hlt16)
            simpa [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast] using h
          have hpow' : 1 / (expUp ((xLo : ℚ) * a0Q / (1 - a0Q)) 4 64 : ℝ) ≤ (1 - (a0Q : ℝ)) ^ xLo := by
            calc 1 / (expUp ((xLo : ℚ) * a0Q / (1 - a0Q)) 4 64 : ℝ)
                ≤ 1 / Real.exp (((xLo : ℝ) * (a0Q : ℝ)) / (1 - (a0Q : ℝ))) := one_div_le_one_div_of_le (Real.exp_pos _) heUp
              _ = Real.exp (-(((xLo : ℝ) * (a0Q : ℝ)) / (1 - (a0Q : ℝ)))) := by rw [Real.exp_neg, one_div]
              _ = (Real.exp (-(a0Q : ℝ) / (1 - (a0Q : ℝ)))) ^ xLo := by rw [← Real.exp_nat_mul]; congr 1; ring
              _ ≤ (1 - (a0Q : ℝ)) ^ xLo := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_div_le_one_sub ha0_nn ha0_lt1) xLo
          simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_one]; linarith
        · simp only [Rat.cast_one]; linarith [pow_nonneg (by linarith : 0 ≤ 1 - (a0Q : ℝ)) xLo]
      split_ifs with hle
      · exact hle_lin
      · exact hle_expB
    have hmin_nn : (0 : ℝ) ≤ ((if linQ ≤ expBQ then linQ else expBQ : ℚ) : ℝ) := by
      have h1 : 0 ≤ 1 - (1 - (a0Q : ℝ)) ^ x := sub_nonneg.2 (pow_le_one₀ (by linarith) (by linarith))
      have hpos : (0 : ℝ) < (x : ℝ) / (xLo : ℝ) := by
        have : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
        have : (0 : ℝ) < xLo := by exact_mod_cast (by omega : 0 < xLo)
        positivity
      exact (mul_nonneg_iff_of_pos_left hpos).1 (h1.trans hpow_le)
    have hp_nn : (0 : ℝ) ≤ envE.cellP.getD i 0 := env_cellP_nonneg hpE hi
    have hjen2 : cellExpect (envMu envE) c (excFn x) ≤
        ENNReal.ofReal (bLoUb : ℝ) * ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * ((if linQ ≤ expBQ then linQ else expBQ : ℚ) : ℝ)) := by
      refine hjen.trans (mul_le_mul' hbUb ?_)
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ha0_nn, ← ENNReal.ofReal_pow (by linarith),
        ← ENNReal.ofReal_sub 1 (pow_nonneg (by linarith) x)]
      exact ENNReal.ofReal_le_ofReal hpow_le
    calc cellProb (envMu envE) c * cellExpect (envMu envE) c (excFn x)
        ≤ ENNReal.ofReal (envE.cellP.getD i 0 : ℝ) *
            (ENNReal.ofReal (bLoUb : ℝ) * ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * ((if linQ ≤ expBQ then linQ else expBQ : ℚ) : ℝ))) :=
          mul_le_mul' (hpE.hcellP_ge i hi) hjen2
      _ = ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (bLoUb : ℝ) *
            ((envE.cellP.getD i 0 * (if linQ ≤ expBQ then linQ else expBQ) : ℚ) : ℝ)) := by
          rw [← ENNReal.ofReal_mul hbUb_nn, ← ENNReal.ofReal_mul hp_nn]
          congr 1; simp only [Rat.cast_mul]; ring
  -- Step 4: Rest bound
  have hrest_le : poisIID (envMu envE) (fun k => if ∀ c ∈ envE.cells.toFinset, ¬isCell c k then avgK (excFn x) k else 0) 0 ≤
      ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (excRest : ℝ)) := by
    have h1 : poisIID (envMu envE) (fun k => if ∀ c ∈ envE.cells.toFinset, ¬isCell c k then avgK (excFn x) k else 0) 0 ≤
        ENNReal.ofReal ((bLoUb * envE.restProb : ℚ) : ℝ) := by
      have hB_le : ∀ d, excFn x d ≤ budget 0 x := fun d => by
        unfold excFn; have hB1 : budget 0 x ≤ 1 := budget_le_one 0 x (by simpa using hxS)
        have hB_nt : budget 0 x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hB1
        calc (1 - (1 - price d) ^ x) - (1 - budget 0 x) ≤ 1 - (1 - budget 0 x) := tsub_le_tsub_right tsub_le_self _
          _ = budget 0 x := ENNReal.sub_sub_cancel ENNReal.one_ne_top hB1
      refine (poisIID_rest_le_const (envMu envE) hB_le envE.cells hpE.hcells_sum).trans ?_
      refine (mul_le_mul' hbUb hpE.hrestProb).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul hbUb_nn, Rat.cast_mul]
    have h2 : poisIID (envMu envE) (fun k => if ∀ c ∈ envE.cells.toFinset, ¬isCell c k then avgK (excFn x) k else 0) 0 ≤
        ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * ((uLo * envE.restP : ℚ) : ℝ)) := by
      have hsum_nt : (∑ c ∈ envE.cells.toFinset, cellProb (envMu envE) c *
          cellExpect (envMu envE) c (fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d)) ≠ ⊤ := by
        have hdecomp := poisIID_cell_decomp (envMu envE)
          (indexSymm_of_price_pair fun P _ => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * P) envE.cells hpE.hcells_sum
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_self_add.trans hdecomp.symm.le).trans hpE.hmeanPTot)
      have hlin : ∀ d, excFn x d ≤ ((x : ℝ≥0∞) * ν) * (((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d) := fun d => by
        calc excFn x d ≤ (x : ℝ≥0∞) * price d := excFn_le_x_mul_price x d
          _ = ((x : ℝ≥0∞) * ν) * (((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d) := by
              rw [mul_assoc, ← mul_assoc ν, mul_comm ν, hS_mul_ν, one_mul]
      refine (poisIID_rest_le_linear (envMu envE)
        (indexSymm_of_price_pair fun P _ => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * P) hlin envE.cells hpE.hcells_sum hsum_nt).trans ?_
      refine (mul_le_mul_right hpE.hrestP _).trans (le_of_eq ?_)
      have hνR : ν = ENNReal.ofReal (1 / (S : ℝ)) := by
        rw [hν_eq, one_div, ENNReal.ofReal_inv_of_pos hS_pos]
        congr 1; unfold S; rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
      rw [hνR, ← ENNReal.ofReal_natCast x, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hxLo_pos : (xLo : ℝ) ≠ 0 := by exact_mod_cast (by omega : xLo ≠ 0)
      simp only [uLo, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
      field_simp [hxLo_pos, hS_pos.ne']
    dsimp only [excRest]
    split_ifs with hle
    · refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have hx1 : (1 : ℝ) ≤ (x : ℝ) / (xLo : ℝ) := (one_le_div (by exact_mod_cast (by omega : 0 < xLo))).2 (by exact_mod_cast hleLo)
      have hnn : (0 : ℝ) ≤ ((bLoUb * envE.restProb : ℚ) : ℝ) := by
        rw [Rat.cast_mul]; exact mul_nonneg hbUb_nn (by exact_mod_cast hpE.hrestProb_nn)
      exact le_mul_of_one_le_left hnn hx1
    · exact h2
  -- Step 5: Combine cells + rest + binTail!
  have hdecomp := poisIID_cell_decomp (envMu envE) (excFn_indexSymm x) envE.cells hpE.hcells_sum
  have hterm_nn : ∀ i < envE.cells.length, (0 : ℝ) ≤ (let p := envE.cellP.getD i 0
      let h := (excTab.certs.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).val
      let a0 := h / (S - excTab.thr)
      let lin := (xLo : ℚ) * a0
      let expB := if (xLo : ℚ) * a0 / (1 - a0) < 16 then 1 - 1 / expUp ((xLo : ℚ) * a0 / (1 - a0)) 4 64 else 1
      ((p * (if lin ≤ expB then lin else expB) : ℚ) : ℝ)) := fun i hi =>
    excCells_term_nonneg xLo (env_cellP_nonneg hpE hi)
      (div_nonneg (htab_ok i hi).1 (sub_nonneg.2 hbS.le)) ((div_lt_one (sub_pos.2 hbS)).2 (ha0lt i hi))
  have hexcCells_nn : (0 : ℝ) ≤ excCells := by
    simp only [excCells, list_sum_range_eq_finset, Rat.cast_sum]
    exact Finset.sum_nonneg fun i hi => hterm_nn i (Finset.mem_range.1 hi)
  have hcells_sum_le : ∑ c ∈ envE.cells.toFinset, cellProb (envMu envE) c * cellExpect (envMu envE) c (excFn x) ≤
      ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (bLoUb : ℝ) * (excCells : ℝ)) := by
    rw [sum_toFinset_of_nodup envE.cells hpE.hcells_nodup (0, 0, 0, 0)]
    calc _ ≤ ∑ i ∈ Finset.range envE.cells.length, ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (bLoUb : ℝ) *
          (let p := envE.cellP.getD i 0
           let h := (excTab.certs.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).val
           let a0 := h / (S - excTab.thr)
           let lin := (xLo : ℚ) * a0
           let expB := if (xLo : ℚ) * a0 / (1 - a0) < 16 then 1 - 1 / expUp ((xLo : ℚ) * a0 / (1 - a0)) 4 64 else 1
           ((p * (if lin ≤ expB then lin else expB) : ℚ) : ℝ))) :=
        Finset.sum_le_sum fun i hi => hcell_bound i (Finset.mem_range.1 hi)
      _ = ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (bLoUb : ℝ) * (excCells : ℝ)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg]
        · congr 1; simp only [excCells, list_sum_range_eq_finset, Rat.cast_sum, Finset.mul_sum]
        · intro i hi; exact mul_nonneg (mul_nonneg (by positivity) hbUb_nn) (hterm_nn i (Finset.mem_range.1 hi))
  have hrest_nn : (0 : ℝ) ≤ excRest := by
    dsimp only [excRest]; split_ifs
    · rw [Rat.cast_mul]; exact mul_nonneg hbUb_nn (by exact_mod_cast hpE.hrestProb_nn)
    · rw [Rat.cast_mul]; exact mul_nonneg (by unfold uLo S; positivity) (by exact_mod_cast hpE.hrestP_nn)
  have hpois_le : poisIID (envMu envE) (avgK (excFn x)) 0 ≤
      ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * ((bLoUb * excCells + excRest : ℚ) : ℝ)) := by
    rw [hdecomp]
    calc _ ≤ ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (bLoUb : ℝ) * (excCells : ℝ)) +
          ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (excRest : ℝ)) := add_le_add hcells_sum_le hrest_le
      _ = _ := by
          rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (by positivity) hbUb_nn) hexcCells_nn) (mul_nonneg (by positivity) hrest_nn)]
          congr 1; simp only [Rat.cast_add, Rat.cast_mul]; ring
  have hbin_le : 1 * ENNReal.ofReal (Real.exp ((x : ℝ) * (landing * wbar).toReal) / 2 ^ (envE.kMax + 1)) ≤
      ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (binE : ℝ)) := by
    rw [one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have hxlw_nn : (0 : ℚ) ≤ xlw := by
      have : (0 : ℝ) ≤ (x : ℝ) * (landing * wbar).toReal := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
      exact Rat.cast_nonneg.1 (this.trans hxlw)
    have hexp := (Real.exp_le_exp.2 hxlw).trans (exp_le_expUp xlw 4 64 hxlw_nn (by norm_num at hxlw16 ⊢; exact hxlw16))
    have hx1 : (1 : ℝ) ≤ (x : ℝ) / (xLo : ℝ) := (one_le_div (by exact_mod_cast (by omega : 0 < xLo))).2 (by exact_mod_cast hleLo)
    have hbin_nn : (0 : ℝ) ≤ binE := by
      simp only [binE, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
      exact div_nonneg ((Real.exp_pos _).le.trans (exp_le_expUp xlw 4 64 hxlw_nn (by norm_num at hxlw16 ⊢; exact hxlw16))) (by positivity)
    have h1 : Real.exp ((x : ℝ) * (landing * wbar).toReal) / (2 : ℝ) ^ (envE.kMax + 1) ≤ (binE : ℝ) := by
      simp only [binE, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
      exact div_le_div_of_nonneg_right hexp (by positivity)
    exact h1.trans (le_mul_of_one_le_left hbin_nn hx1)
  calc startVal wbar (excFn x) x
      ≤ poisIID (envMu envE) (avgK (excFn x)) 0 / (1 - ENNReal.ofReal (envE.tail : ℝ)) +
          1 * ENNReal.ofReal (Real.exp ((x : ℝ) * (landing * wbar).toReal) / 2 ^ (envE.kMax + 1)) := hpois
    _ ≤ ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * ((bLoUb * excCells + excRest : ℚ) : ℝ)) /
          ENNReal.ofReal (1 - (envE.tail : ℝ)) +
        ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (binE : ℝ)) := by
        refine add_le_add (ENNReal.div_le_div_right hpois_le _ |>.trans (le_of_eq ?_)) hbin_le
        rw [ENNReal.ofReal_sub 1 (by exact_mod_cast hpE.htail_pos.le), ENNReal.ofReal_one]
    _ = ENNReal.ofReal (((x : ℝ) / (xLo : ℝ)) * (((bLoUb * excCells + excRest) / (1 - envE.tail) + binE : ℚ) : ℝ)) := by
        rw [← ENNReal.ofReal_div_of_pos h1t_pos, ← ENNReal.ofReal_add]
        · congr 1; simp only [Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one]; ring
        · exact div_nonneg (mul_nonneg (by positivity) (by
            rw [Rat.cast_add, Rat.cast_mul]; exact add_nonneg (mul_nonneg hbUb_nn hexcCells_nn) hrest_nn)) h1t_pos.le
        · refine mul_nonneg (by positivity) ?_
          have hxlw_nn : (0 : ℚ) ≤ xlw := by
            have : (0 : ℝ) ≤ (x : ℝ) * (landing * wbar).toReal := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
            exact Rat.cast_nonneg.1 (this.trans hxlw)
          simp only [binE, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
          exact div_nonneg ((Real.exp_pos _).le.trans (exp_le_expUp xlw 4 64 hxlw_nn (by norm_num at hxlw16 ⊢; exact hxlw16))) (by positivity)
    _ = (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ) := by
        have hνR : ν = ENNReal.ofReal (1 / (S : ℝ)) := by
          rw [hν_eq, one_div, ENNReal.ofReal_inv_of_pos hS_pos]
          congr 1; unfold S; rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
        rw [hνR, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_natCast x,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hxLo_ne : (xLo : ℝ) ≠ 0 := by exact_mod_cast (by omega : xLo ≠ 0)
        simp only [excRat, uLo, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
        field_simp [hxLo_ne, hS_pos.ne']

/-- Bound on `2^D * startVal wbar (price - thr*ν) x` (or `priceNear - thr*ν`) from a `HingeTableCert`. -/
theorem hingeTab_startVal_le [Params] (hHD : totalHeight ≤ digestBits)
    (var : ℕ) (hvar : var = 0 ∨ var = 1)
    {envE : PoisEnvCert} (hpE : PoisEnvProps envE)
    {tab : HingeTableCert}
    (_htab0 : 0 ≤ tab.thr)
    (htab_ok : ∀ i < envE.cells.length,
      let ch := tab.certs.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
      (0 : ℚ) ≤ ch.val ∧
      cellExpect (envMu envE) (envE.cells.getD i (0, 0, 0, 0))
        (fun d => (∑ l : Idx, varMark var (marksAt l d)) - ENNReal.ofReal (tab.thr : ℝ)) ≤
        ENNReal.ofReal (ch.val : ℝ))
    {x : ℕ} {wbar : ℝ≥0∞} (hwbar : wbar ≤ 1)
    {xlw : ℚ} (hxlw : (x : ℝ) * (landing * wbar).toReal ≤ (xlw : ℝ)) (hxlw16 : xlw < 16) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let binE : ℚ := expUp xlw 4 64 / (2 : ℚ) ^ (envE.kMax + 1)
    let cellsSum : ℚ := ((List.range envE.cells.length).map fun i =>
      envE.cellP.getD i 0 * (tab.certs.getD i ⟨0,0,0,0,0,0,0,0,0,0,0⟩).val).sum
    let restQ : ℚ := if var = 0 then envE.restP else envE.restC
    let capQ : ℚ := if var = 0 then S else (forsTrees : ℚ) * S
    ((2 ^ digestBits : ℕ) : ℝ≥0∞) *
      startVal wbar (fun d => (if var = 0 then price d else priceNear d) - ENNReal.ofReal (tab.thr : ℝ) * ν) x ≤
      ENNReal.ofReal (((cellsSum + restQ) / (1 - envE.tail) + capQ * binE : ℚ) : ℝ) := by
  intro S binE cellsSum restQ capQ
  have hS_pos : ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hS_nt : ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hν_eq : ν = ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ := by unfold ν; push_cast; rfl
  have hS_mul_ν : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * ν = 1 := by rw [hν_eq, ENNReal.mul_inv_cancel hS_pos hS_nt]
  set f : Multiset View → ℝ≥0∞ := fun d => (∑ l : Idx, varMark var (marksAt l d)) - ENNReal.ofReal (tab.thr : ℝ)
  have hf_eq : (fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) *
      ((if var = 0 then price d else priceNear d) - ENNReal.ofReal (tab.thr : ℝ) * ν)) = f := by
    funext d
    rw [ENNReal.mul_sub (fun _ _ => hS_nt), ← mul_assoc, mul_comm (((2 ^ digestBits : ℕ) : ℝ≥0∞)) (ENNReal.ofReal (tab.thr : ℝ)),
      mul_assoc, hS_mul_ν, mul_one]
    dsimp only [f]; congr 1
    rw [sum_varMark_eq hHD var d]
    rcases hvar with rfl | rfl <;> simp
  rw [← startVal_const_mul, hf_eq]
  have hf_mono : Monotone' f := by
    intro d₁ d₂ hle; dsimp only [f]
    refine tsub_le_tsub_right ?_ _
    rw [sum_varMark_eq hHD var d₁, sum_varMark_eq hHD var d₂]
    rcases hvar with rfl | rfl
    · simp only [↓reduceIte]; exact mul_le_mul_right (price_mono d₁ d₂ hle) _
    · simp only [one_ne_zero, ↓reduceIte]; exact mul_le_mul_right (priceNear_mono hle) _
  have hf_symm : IndexSymm f := by
    have h1 : f = fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (if var = 0 then price d else priceNear d) - ENNReal.ofReal (tab.thr : ℝ) := by
      funext d; dsimp only [f]; rw [sum_varMark_eq hHD var d]; rcases hvar with rfl | rfl <;> simp
    rw [h1]
    exact indexSymm_of_price_pair fun P C => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (if var = 0 then P else C) - ENNReal.ofReal (tab.thr : ℝ)
  have hf_cap : ∀ d, f d ≤ ENNReal.ofReal (capQ : ℝ) := fun d => by
    dsimp only [f]
    refine tsub_le_self.trans ?_
    rw [sum_varMark_eq hHD var d]
    rcases hvar with rfl | rfl
    · simp only [↓reduceIte, capQ, S]
      calc ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d ≤ ((2 ^ digestBits : ℕ) : ℝ≥0∞) * 1 := mul_le_mul_right (price_le_one d) _
        _ = ENNReal.ofReal (((2 : ℚ) ^ digestBits : ℚ) : ℝ) := by rw [mul_one, ← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
    · simp only [one_ne_zero, ↓reduceIte, capQ, S]
      calc ((2 ^ digestBits : ℕ) : ℝ≥0∞) * priceNear d ≤ ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (forsTrees : ℝ≥0∞) :=
            mul_le_mul_right (priceNear_le_forsTrees d) _
        _ = ENNReal.ofReal (((forsTrees : ℚ) * (2 : ℚ) ^ digestBits : ℚ) : ℝ) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            congr 1; push_cast; ring
  have hμ_pos : (0 : ℝ≥0) < envMu envE := by
    change (0 : ℝ) < (envMu envE : ℝ); rw [hpE.hμ_eq]; exact_mod_cast hpE.hμ_pos
  have ht1 : ENNReal.ofReal (envE.tail : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by exact_mod_cast hpE.htail_lt1)
  have h1t_pos : (0 : ℝ) < 1 - (envE.tail : ℝ) := by
    have hlt1 : (envE.tail : ℝ) < 1 := by exact_mod_cast hpE.htail_lt1
    linarith
  have hpois := startVal_le_poisIID_mono_mul wbar hwbar x envE.kMax (envMu envE) hμ_pos hf_mono hf_cap hpE.hpois_tail ht1
  have hdecomp := poisIID_cell_decomp (envMu envE) hf_symm envE.cells hpE.hcells_sum
  have hcells_le : ∑ c ∈ envE.cells.toFinset, cellProb (envMu envE) c * cellExpect (envMu envE) c f ≤
      ENNReal.ofReal (cellsSum : ℝ) := by
    rw [sum_toFinset_of_nodup envE.cells hpE.hcells_nodup (0, 0, 0, 0)]
    simp only [cellsSum, list_sum_range_eq_finset, Rat.cast_sum]
    rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => by
      rw [Rat.cast_mul]; exact mul_nonneg (env_cellP_nonneg hpE (Finset.mem_range.1 hi))
        (by exact_mod_cast (htab_ok i (Finset.mem_range.1 hi)).1))]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [Rat.cast_mul, ENNReal.ofReal_mul (env_cellP_nonneg hpE hi')]
    exact mul_le_mul' (hpE.hcellP_ge i hi') (htab_ok i hi').2
  have hrest_le : poisIID (envMu envE) (fun k => if ∀ c ∈ envE.cells.toFinset, ¬isCell c k then avgK f k else 0) 0 ≤
      ENNReal.ofReal (restQ : ℝ) := by
    set g : Multiset View → ℝ≥0∞ := fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (if var = 0 then price d else priceNear d)
    have hg_symm : IndexSymm g := indexSymm_of_price_pair fun P C => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (if var = 0 then P else C)
    have hfg : ∀ d, f d ≤ 1 * g d := fun d => by
      rw [one_mul]; dsimp only [f, g]; refine tsub_le_self.trans (le_of_eq ?_)
      rw [sum_varMark_eq hHD var d]; rcases hvar with rfl | rfl <;> simp
    have hsum_nt : (∑ c ∈ envE.cells.toFinset, cellProb (envMu envE) c * cellExpect (envMu envE) c g) ≠ ⊤ := by
      have hd := poisIID_cell_decomp (envMu envE) hg_symm envE.cells hpE.hcells_sum
      have htot : poisIID (envMu envE) (avgK g) 0 ≠ ⊤ := by
        rcases hvar with rfl | rfl
        · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by simpa [g] using hpE.hmeanPTot)
        · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by simpa [g] using hpE.hmeanCTot)
      exact ne_top_of_le_ne_top htot (le_self_add.trans hd.symm.le)
    refine (poisIID_rest_le_linear (envMu envE) hg_symm hfg envE.cells hpE.hcells_sum hsum_nt).trans ?_
    rw [one_mul]
    rcases hvar with rfl | rfl
    · simpa [g, restQ] using hpE.hrestP
    · simpa [g, restQ] using hpE.hrestC
  have hcells_nn : (0 : ℝ) ≤ cellsSum := by
    simp only [cellsSum, list_sum_range_eq_finset, Rat.cast_sum]
    exact Finset.sum_nonneg fun i hi => by
      rw [Rat.cast_mul]; exact mul_nonneg (env_cellP_nonneg hpE (Finset.mem_range.1 hi))
        (by exact_mod_cast (htab_ok i (Finset.mem_range.1 hi)).1)
  have hrest_nn : (0 : ℝ) ≤ restQ := by
    rcases hvar with rfl | rfl
    · simpa [restQ] using (by exact_mod_cast hpE.hrestP_nn : (0 : ℝ) ≤ envE.restP)
    · simpa [restQ] using (by exact_mod_cast hpE.hrestC_nn : (0 : ℝ) ≤ envE.restC)
  have hcap_nn : (0 : ℝ) ≤ capQ := by rcases hvar with rfl | rfl <;> simp [capQ, S]
  have hxlw_nn : (0 : ℚ) ≤ xlw := by
    have : (0 : ℝ) ≤ (x : ℝ) * (landing * wbar).toReal := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    exact Rat.cast_nonneg.1 (this.trans hxlw)
  have hbin_le : ENNReal.ofReal (Real.exp ((x : ℝ) * (landing * wbar).toReal) / 2 ^ (envE.kMax + 1)) ≤
      ENNReal.ofReal (binE : ℝ) := by
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [binE, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right
      ((Real.exp_le_exp.2 hxlw).trans (exp_le_expUp xlw 4 64 hxlw_nn (by norm_num at hxlw16 ⊢; exact hxlw16))) (by positivity)
  have hbin_nn : (0 : ℝ) ≤ binE := by
    simp only [binE, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_nonneg ((Real.exp_pos _).le.trans (exp_le_expUp xlw 4 64 hxlw_nn (by norm_num at hxlw16 ⊢; exact hxlw16))) (by positivity)
  calc startVal wbar f x
      ≤ poisIID (envMu envE) (avgK f) 0 / (1 - ENNReal.ofReal (envE.tail : ℝ)) +
          ENNReal.ofReal (capQ : ℝ) * ENNReal.ofReal (Real.exp ((x : ℝ) * (landing * wbar).toReal) / 2 ^ (envE.kMax + 1)) := hpois
    _ ≤ ENNReal.ofReal ((cellsSum + restQ : ℚ) : ℝ) / ENNReal.ofReal (1 - (envE.tail : ℝ)) +
          ENNReal.ofReal (capQ : ℝ) * ENNReal.ofReal (binE : ℝ) := by
        refine add_le_add ?_ (mul_le_mul_right hbin_le _)
        rw [hdecomp, ENNReal.ofReal_sub 1 (by exact_mod_cast hpE.htail_pos.le), ENNReal.ofReal_one]
        refine ENNReal.div_le_div_right ?_ _
        calc _ ≤ ENNReal.ofReal (cellsSum : ℝ) + ENNReal.ofReal (restQ : ℝ) := add_le_add hcells_le hrest_le
          _ = ENNReal.ofReal ((cellsSum + restQ : ℚ) : ℝ) := by rw [Rat.cast_add, ENNReal.ofReal_add hcells_nn hrest_nn]
    _ = ENNReal.ofReal (((cellsSum + restQ) / (1 - envE.tail) + capQ * binE : ℚ) : ℝ) := by
        rw [← ENNReal.ofReal_div_of_pos h1t_pos, ← ENNReal.ofReal_mul hcap_nn,
          ← ENNReal.ofReal_add (div_nonneg (by rw [Rat.cast_add]; exact add_nonneg hcells_nn hrest_nn) h1t_pos.le)
            (mul_nonneg hcap_nn hbin_nn)]
        congr 1; simp only [Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_mul]

/-- Lower bound on `wMinOf x` over an interval certificate (a step of `checkInterval_sound`). -/
theorem checkInterval_wMin_ge [Params] {iv : IntervalCert} {x : ℕ} (hxHi : x ≤ iv.xHi)
    (hxS : (x : ℝ) < spaceReal) (h2xHi : 2 * iv.xHi < 2 ^ digestBits) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let pfLo : ℚ := 1 - 1 / (S - (iv.xHi : ℚ))
    let wMinArg : ℚ := (2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)
    let wMinLo : ℚ := 1 / expUp wMinArg 4 64
    wMinArg < 16 → ENNReal.ofReal (pfLo : ℝ) ≤ probeFactor x → (0 : ℝ) ≤ pfLo →
    ENNReal.ofReal (wMinLo : ℝ) ≤ wMinOf x := by
  intro S pfLo wMinArg wMinLo hwMin16 hpf_ge hpf_nn
  unfold wMinOf
  have h2x_le : 2 * x ≤ 2 * iv.xHi := by omega
  have hpf1 : probeFactor x ≤ 1 := by
    unfold probeFactor; rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 0 ≤ 1 / (spaceReal - (x : ℝ)) := div_nonneg zero_le_one (by linarith)
    linarith
  have hden1 : (1 : ℝ) < (S : ℝ) - (iv.xHi : ℝ) := by
    have : iv.xHi + 2 ≤ 2 ^ digestBits := by rw [digestBits_eq] at h2xHi ⊢; omega
    have hR : ((iv.xHi + 2 : ℕ) : ℝ) ≤ (S : ℝ) := by unfold S; exact_mod_cast this
    push_cast at hR; linarith
  have hwArg_nn : (0 : ℚ) ≤ wMinArg := by
    refine div_nonneg (by positivity) ?_
    have : (1 : ℝ) < (S : ℝ) - (iv.xHi : ℝ) := hden1
    exact_mod_cast (by linarith : (0 : ℝ) ≤ (S : ℝ) - (iv.xHi : ℝ) - 1)
  have heUp : Real.exp (wMinArg : ℝ) ≤ (expUp wMinArg 4 64 : ℝ) :=
    exp_le_expUp wMinArg 4 64 hwArg_nn (by norm_num at hwMin16 ⊢; exact hwMin16)
  have hbase : Real.exp (-(1 / ((S : ℝ) - (iv.xHi : ℝ) - 1))) ≤ (pfLo : ℝ) := by
    have h1 := exp_neg_div_le_one_sub (by positivity : (0 : ℝ) ≤ 1 / ((S : ℝ) - (iv.xHi : ℝ)))
      ((div_lt_one (by linarith)).2 hden1)
    have heq : -(1 / ((S : ℝ) - (iv.xHi : ℝ))) / (1 - 1 / ((S : ℝ) - (iv.xHi : ℝ))) =
        -(1 / ((S : ℝ) - (iv.xHi : ℝ) - 1)) := by
      field_simp [(by linarith : (S : ℝ) - (iv.xHi : ℝ) ≠ 0), (by linarith : (S : ℝ) - (iv.xHi : ℝ) - 1 ≠ 0)]
    rw [heq] at h1; simpa [pfLo] using h1
  calc ENNReal.ofReal (wMinLo : ℝ)
      ≤ ENNReal.ofReal ((pfLo : ℝ) ^ (2 * iv.xHi)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [wMinLo, Rat.cast_div, Rat.cast_one]
        calc 1 / (expUp wMinArg 4 64 : ℝ)
            ≤ 1 / Real.exp (wMinArg : ℝ) := one_div_le_one_div_of_le (Real.exp_pos _) heUp
          _ = Real.exp (-(wMinArg : ℝ)) := by rw [Real.exp_neg, one_div]
          _ = (Real.exp (-(1 / ((S : ℝ) - (iv.xHi : ℝ) - 1)))) ^ (2 * iv.xHi) := by
              rw [← Real.exp_nat_mul]; congr 1
              simp only [wMinArg, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]
              push_cast; ring
          _ ≤ (pfLo : ℝ) ^ (2 * iv.xHi) := pow_le_pow_left₀ (Real.exp_pos _).le hbase _
    _ = ENNReal.ofReal (pfLo : ℝ) ^ (2 * iv.xHi) := ENNReal.ofReal_pow hpf_nn _
    _ ≤ probeFactor x ^ (2 * iv.xHi) := pow_le_pow_left' hpf_ge _
    _ ≤ probeFactor x ^ (2 * x) := pow_le_pow_of_le_one bot_le hpf1 h2x_le

/-- Lower bound on `ccStep ^ x` over an interval certificate (a step of `checkInterval_sound`). -/
theorem checkInterval_cc_ge [Params] {v : ℕ} (hv : numChains ≤ v) (hvS : v + 1 < 2 ^ digestBits)
    {iv : IntervalCert} {x : ℕ} (hxHi : x ≤ iv.xHi) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let ccArg : ℚ := ((iv.xHi : ℚ) * ((v + 1 : ℕ) : ℚ)) / (S - ((v + 1 : ℕ) : ℚ))
    let ccLo : ℚ := 1 / expUp ccArg 4 64
    (0 : ℝ) < S → ν = ENNReal.ofReal (1 / (S : ℝ)) → ccArg < 16 →
    ENNReal.ofReal (ccLo : ℝ) ≤ ccStep ^ x := by
  intro S ccArg ccLo hS_pos hνR hccArg16
  have hcc_le1 : ccStep ≤ 1 := tsub_le_self
  have hcc_base : ENNReal.ofReal (1 - ((v + 1 : ℕ) : ℝ) / (S : ℝ)) ≤ ccStep := by
    unfold ccStep
    rw [hνR, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (mul_nonneg (Nat.cast_nonneg _) (by positivity))]
    refine ENNReal.ofReal_le_ofReal ?_
    have : ((numChains + 1 : ℕ) : ℝ) ≤ ((v + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : numChains + 1 ≤ v + 1)
    have : ((numChains + 1 : ℕ) : ℝ) * (1 / (S : ℝ)) ≤ ((v + 1 : ℕ) : ℝ) / (S : ℝ) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right this hS_pos.le
    linarith
  have hv_ltS : ((v + 1 : ℕ) : ℝ) < (S : ℝ) := by unfold S; exact_mod_cast hvS
  have hSv_pos : (0 : ℝ) < (S : ℝ) - ((v + 1 : ℕ) : ℝ) := by linarith
  have hccArg_nn : (0 : ℚ) ≤ ccArg :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by exact_mod_cast hSv_pos.le)
  have heUp : Real.exp (ccArg : ℝ) ≤ (expUp ccArg 4 64 : ℝ) :=
    exp_le_expUp ccArg 4 64 hccArg_nn (by norm_num at hccArg16 ⊢; exact hccArg16)
  have hbase : Real.exp (-(((v + 1 : ℕ) : ℝ) / ((S : ℝ) - ((v + 1 : ℕ) : ℝ)))) ≤ 1 - ((v + 1 : ℕ) : ℝ) / (S : ℝ) := by
    have h1 := exp_neg_div_le_one_sub (by positivity : (0 : ℝ) ≤ ((v + 1 : ℕ) : ℝ) / (S : ℝ))
      ((div_lt_one hS_pos).2 hv_ltS)
    have heq : -(((v + 1 : ℕ) : ℝ) / (S : ℝ)) / (1 - ((v + 1 : ℕ) : ℝ) / (S : ℝ)) =
        -(((v + 1 : ℕ) : ℝ) / ((S : ℝ) - ((v + 1 : ℕ) : ℝ))) := by
      field_simp [hS_pos.ne', hSv_pos.ne']
    rwa [heq] at h1
  calc ENNReal.ofReal (ccLo : ℝ)
      ≤ ENNReal.ofReal ((1 - ((v + 1 : ℕ) : ℝ) / (S : ℝ)) ^ iv.xHi) := by
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [ccLo, Rat.cast_div, Rat.cast_one]
        calc 1 / (expUp ccArg 4 64 : ℝ)
            ≤ 1 / Real.exp (ccArg : ℝ) := one_div_le_one_div_of_le (Real.exp_pos _) heUp
          _ = Real.exp (-(ccArg : ℝ)) := by rw [Real.exp_neg, one_div]
          _ = (Real.exp (-(((v + 1 : ℕ) : ℝ) / ((S : ℝ) - ((v + 1 : ℕ) : ℝ))))) ^ iv.xHi := by
              rw [← Real.exp_nat_mul]; congr 1
              simp only [ccArg, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast]; ring
          _ ≤ (1 - ((v + 1 : ℕ) : ℝ) / (S : ℝ)) ^ iv.xHi := pow_le_pow_left₀ (Real.exp_pos _).le hbase _
    _ = ENNReal.ofReal (1 - ((v + 1 : ℕ) : ℝ) / (S : ℝ)) ^ iv.xHi :=
        ENNReal.ofReal_pow (by rw [sub_nonneg, div_le_one hS_pos]; exact hv_ltS.le) _
    _ ≤ ccStep ^ iv.xHi := pow_le_pow_left' hcc_base _
    _ ≤ ccStep ^ x := pow_le_pow_of_le_one bot_le hcc_le1 hxHi

/-- The Poissonized lower bound on `bellmanDelta` over the cells of `envD` (a step of `checkInterval_sound`). -/
theorem checkInterval_poisDelta_ge [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    (hb32 : 2 ^ subtreeHeight < 2 ^ 32) (hnb : neighborBound + 1 = 1261)
    {envD : PoisEnvCert} (hpD : PoisEnvProps envD) {deltaCands : List DeltaCandCert}
    (hdeltaCands : ∀ dc ∈ deltaCands, checkDeltaCand digestBits totalHeight subtreeHeight forsTrees forsHeight envD dc = true)
    {iv : IntervalCert} {x : ℕ} (hxLo : iv.xLo ≤ x) (hxHi : x ≤ iv.xHi) (hxLo2 : 2 ≤ iv.xLo) (hx1 : 1 ≤ x)
    (hxS : (x : ℝ) < spaceReal) (hbHi0 : 0 ≤ iv.bHi) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let sCap : ℚ := iv.rCap * iv.bHi
    let dlbPois : ℚ := ((List.range envD.cells.length).map fun i =>
      match iv.candChoices.getD i none with
      | none => 0
      | some j =>
          let dc := deltaCands.getD j ⟨0, 0, 0, 0, 0, 0, ⟨0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0,0,0,0⟩⟩
          let arg := ((iv.xHi - 1 : ℕ) : ℚ) / S * (dc.rEff / dc.m0)
          let expF := 1 - 1 / expLow arg iv.jDel 64
          envD.cellPLo.getD i 0 * iv.bHi * dc.mNet * expF).sum
    let dlbPosRat : ℚ := (((iv.xLo - 1 : ℕ) : ℚ) / (iv.xLo : ℚ)) * (dlbPois / (2 * (((iv.xHi - 1 : ℕ) : ℚ) / S)))
    let B_min : ℝ≥0∞ := ENNReal.ofReal (iv.bHi : ℝ)
    let s_cap : ℝ≥0∞ := ENNReal.ofReal (sCap : ℝ)
    (0 : ℝ) < S → ν = ENNReal.ofReal (1 / (S : ℝ)) →
    2 * (x : ℝ≥0∞) * ν = ENNReal.ofReal (2 * (x : ℝ) / (S : ℝ)) → B_min ≤ budget 0 x →
    (iv.candChoices.length = envD.cells.length ∧
      ((List.range envD.cells.length).all fun i =>
        match iv.candChoices.getD i none with
        | none => true
        | some j =>
            let dc := deltaCands.getD j ⟨0, 0, 0, 0, 0, 0, ⟨0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0,0,0,0⟩⟩
            decide (j < deltaCands.length) && decide (dc.cellIdx = i) && decide (dc.rEff ≤ iv.rCap)) = true) →
    (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbPosRat : ℝ) ≤
      poisIID (envMu envD) (avgK fun d => bellmanDelta s_cap B_min x (price d) (priceNear d)) 0 := by
  intro S sCap dlbPois dlbPosRat B_min s_cap hS_pos hνR h2xν_eq hB_le_bud hokCands
  rcases hokCands with ⟨hclen, hcall⟩
  have hdecompD := poisIID_cell_decomp (envMu envD)
    (indexSymm_of_price_pair fun P C => bellmanDelta s_cap B_min x P C) envD.cells hpD.hcells_sum
  refine le_trans ?_ (le_self_add.trans hdecompD.symm.le)
  rw [sum_toFinset_of_nodup envD.cells hpD.hcells_nodup (0, 0, 0, 0)]
  have hfac_eq : (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbPosRat : ℝ) ≤
      ENNReal.ofReal (((x - 1 : ℕ) : ℝ) / ((iv.xHi - 1 : ℕ) : ℝ)) * ENNReal.ofReal (dlbPois : ℝ) := by
    rw [h2xν_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hxLo_pos : (0 : ℝ) < iv.xLo := by exact_mod_cast (by omega : 0 < iv.xLo)
    have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hxHi1_pos : (0 : ℝ) < ((iv.xHi - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < iv.xHi - 1)
    have hratio : ((iv.xLo - 1 : ℕ) : ℝ) / (iv.xLo : ℝ) ≤ ((x - 1 : ℕ) : ℝ) / (x : ℝ) := by
      rw [div_le_div_iff₀ hxLo_pos hx_pos]
      have h1 : ((iv.xLo - 1 : ℕ) : ℝ) = (iv.xLo : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have h2 : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hleR : (iv.xLo : ℝ) ≤ x := by exact_mod_cast hxLo
      rw [h1, h2]
      have hL : ((iv.xLo : ℝ) - 1) * (x : ℝ) = (iv.xLo : ℝ) * (x : ℝ) - (x : ℝ) := by ring
      have hR : ((x : ℝ) - 1) * (iv.xLo : ℝ) = (iv.xLo : ℝ) * (x : ℝ) - (iv.xLo : ℝ) := by ring
      linarith
    have hdlbPois_nn : (0 : ℝ) ≤ dlbPois := by
      simp only [dlbPois, list_sum_range_eq_finset, Rat.cast_sum]
      refine Finset.sum_nonneg fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      have hci := list_all_range_iff.1 hcall i hi'
      cases hch : iv.candChoices.getD i none with
      | none => simp
      | some j =>
          simp only [hch, Bool.and_eq_true, decide_eq_true_eq] at hci ⊢
          set dc := deltaCands.getD j ⟨0, 0, 0, 0, 0, 0, ⟨0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0,0,0,0⟩⟩
          have hdc_mem : dc ∈ deltaCands := by
            rw [show dc = deltaCands[j]'hci.1.1 from List.getD_eq_getElem _ _ hci.1.1]
            exact List.getElem_mem hci.1.1
          have ⟨_, hm0p, hrLo, _, _, hmNet0, _⟩ := checkDeltaCand_sound hHD hk4 hb32 hnb hpD dc (hdeltaCands dc hdc_mem)
          have hr_nn : (0 : ℚ) ≤ dc.rEff := le_trans (by norm_num) hrLo
          have harg_nn : (0 : ℚ) ≤ ((iv.xHi - 1 : ℕ) : ℚ) / S * (dc.rEff / dc.m0) :=
            mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by unfold S; positivity)) (div_nonneg hr_nn hm0p.le)
          have he1 : (1 : ℝ) ≤ (expLow (((iv.xHi - 1 : ℕ) : ℚ) / S * (dc.rEff / dc.m0)) iv.jDel 64 : ℝ) := by
            exact_mod_cast one_le_expLow _ iv.jDel 64 harg_nn
          have hexpF_nn : (0 : ℝ) ≤ ((1 - 1 / expLow (((iv.xHi - 1 : ℕ) : ℚ) / S * (dc.rEff / dc.m0)) iv.jDel 64 : ℚ) : ℝ) := by
            simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_one]
            have : 1 / (expLow (((iv.xHi - 1 : ℕ) : ℚ) / S * (dc.rEff / dc.m0)) iv.jDel 64 : ℝ) ≤ 1 :=
              (div_le_one (by linarith)).2 he1
            linarith
          simp only [Rat.cast_mul]
          exact mul_nonneg (mul_nonneg (mul_nonneg (by exact_mod_cast hpD.hcellPLo_nn i hi') (by exact_mod_cast hbHi0))
            (by exact_mod_cast hmNet0)) hexpF_nn
    have halg : (2 * (x : ℝ) / (S : ℝ)) * ((((iv.xLo - 1 : ℕ) : ℝ) / (iv.xLo : ℝ)) *
        ((dlbPois : ℝ) / (2 * (((iv.xHi - 1 : ℕ) : ℝ) / (S : ℝ))))) =
        (((iv.xLo - 1 : ℕ) : ℝ) / (iv.xLo : ℝ)) * (x : ℝ) / ((iv.xHi - 1 : ℕ) : ℝ) * (dlbPois : ℝ) := by
      field_simp [hS_pos.ne', hxLo_pos.ne', hxHi1_pos.ne']
    simp only [dlbPosRat, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
    rw [halg]
    have hstep : (((iv.xLo - 1 : ℕ) : ℝ) / (iv.xLo : ℝ)) * (x : ℝ) ≤ ((x - 1 : ℕ) : ℝ) := by
      have := (le_div_iff₀ hx_pos).1 hratio; linarith
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hstep hxHi1_pos.le) hdlbPois_nn
  refine hfac_eq.trans ?_
  simp only [dlbPois, list_sum_range_eq_finset, Rat.cast_sum]
  rw [ENNReal.ofReal_sum_of_nonneg, Finset.mul_sum]
  · refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have hci := list_all_range_iff.1 hcall i hi'
    cases hch : iv.candChoices.getD i none with
    | none => simp
    | some j =>
        simp only [hch, Bool.and_eq_true, decide_eq_true_eq] at hci ⊢
        set dc := deltaCands.getD j ⟨0, 0, 0, 0, 0, 0, ⟨0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0,0,0,0⟩⟩
        have hdc_mem : dc ∈ deltaCands := by
          rw [show dc = deltaCands[j]'hci.1.1 from List.getD_eq_getElem _ _ hci.1.1]
          exact List.getElem_mem hci.1.1
        have ⟨hidx_lt, hm0p, hrLo, hrHi, hrdiv, hmNet0, hcand_bd⟩ :=
          checkDeltaCand_sound hHD hk4 hb32 hnb hpD dc (hdeltaCands dc hdc_mem)
        have hr_nn : (0 : ℚ) ≤ dc.rEff := le_trans (by norm_num) hrLo
        set argQ : ℚ := ((iv.xHi - 1 : ℕ) : ℚ) / S * (dc.rEff / dc.m0)
        set expFHiQ : ℚ := 1 - 1 / expLow argQ iv.jDel 64
        have harg_nn : (0 : ℚ) ≤ argQ :=
          mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by unfold S; positivity)) (div_nonneg hr_nn hm0p.le)
        have he1 : (1 : ℝ) ≤ (expLow argQ iv.jDel 64 : ℝ) := by exact_mod_cast one_le_expLow argQ iv.jDel 64 harg_nn
        have he2 : (expLow argQ iv.jDel 64 : ℝ) ≤ Real.exp (argQ : ℝ) := expLow_le argQ iv.jDel 64 harg_nn
        have hexpFHi_nn : (0 : ℝ) ≤ expFHiQ := by
          simp only [expFHiQ, Rat.cast_sub, Rat.cast_div, Rat.cast_one]
          have : 1 / (expLow argQ iv.jDel 64 : ℝ) ≤ 1 := (div_le_one (by linarith)).2 he1
          linarith
        have hexpFHi_le1 : (expFHiQ : ℝ) ≤ 1 := by
          simp only [expFHiQ, Rat.cast_sub, Rat.cast_div, Rat.cast_one]
          have : 0 ≤ 1 / (expLow argQ iv.jDel 64 : ℝ) := div_nonneg zero_le_one (by linarith)
          linarith
        set expFxR : ℝ := (((x - 1 : ℕ) : ℝ) / ((iv.xHi - 1 : ℕ) : ℝ)) * (expFHiQ : ℝ)
        have hexpFx_le1 : ENNReal.ofReal expFxR ≤ 1 := by
          rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
          have hle1 : ((x - 1 : ℕ) : ℝ) / ((iv.xHi - 1 : ℕ) : ℝ) ≤ 1 :=
            (div_le_one (by exact_mod_cast (by omega : 0 < iv.xHi - 1))).2 (by exact_mod_cast (by omega : x - 1 ≤ iv.xHi - 1))
          exact (mul_le_mul_of_nonneg_right hle1 hexpFHi_nn).trans (by linarith)
        have hexpFx_le_pow : ENNReal.ofReal expFxR ≤
            1 - (1 - ENNReal.ofReal ((dc.rEff / dc.m0 : ℚ) : ℝ) * ν) ^ (x - 1) := by
          set α : ℝ := ((dc.rEff / dc.m0 : ℚ) : ℝ) / (S : ℝ)
          have hα0 : 0 ≤ α := div_nonneg (by rw [Rat.cast_div]; exact div_nonneg (by exact_mod_cast hr_nn) (by exact_mod_cast hm0p.le)) hS_pos.le
          have hα1 : α ≤ 1 := (div_le_one hS_pos).2 (by unfold S; exact_mod_cast hrdiv)
          have hR_eq : 1 - (1 - ENNReal.ofReal ((dc.rEff / dc.m0 : ℚ) : ℝ) * ν) ^ (x - 1) =
              ENNReal.ofReal (1 - (1 - α) ^ (x - 1)) := by
            rw [hνR, ← ENNReal.ofReal_mul (by rw [Rat.cast_div]; exact div_nonneg (by exact_mod_cast hr_nn) (by exact_mod_cast hm0p.le)),
              show ((dc.rEff / dc.m0 : ℚ) : ℝ) * (1 / (S : ℝ)) = α by simp only [α]; ring,
              ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hα0,
              ← ENNReal.ofReal_pow (by linarith),
              ← ENNReal.ofReal_sub 1 (pow_nonneg (by linarith) _)]
          rw [hR_eq]; refine ENNReal.ofReal_le_ofReal ?_
          have hanti := one_sub_pow_div_anti hα0 hα1 (by omega : 1 ≤ x - 1) (by omega : x - 1 ≤ iv.xHi - 1)
          have hhi_exp : (expFHiQ : ℝ) ≤ 1 - (1 - α) ^ (iv.xHi - 1) := by
            have hpow : (1 - α) ^ (iv.xHi - 1) ≤ 1 / (expLow argQ iv.jDel 64 : ℝ) := by
              have h1 : 1 - α ≤ Real.exp (-α) := by have := Real.add_one_le_exp (-α); linarith
              calc (1 - α) ^ (iv.xHi - 1) ≤ (Real.exp (-α)) ^ (iv.xHi - 1) := pow_le_pow_left₀ (by linarith) h1 _
                _ = Real.exp (-((iv.xHi - 1 : ℕ) : ℝ) * α) := by rw [← Real.exp_nat_mul]; congr 1; ring
                _ = Real.exp (-(argQ : ℝ)) := by
                    congr 1; simp only [argQ, α, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]; ring
                _ = 1 / Real.exp (argQ : ℝ) := by rw [Real.exp_neg, one_div]
                _ ≤ 1 / (expLow argQ iv.jDel 64 : ℝ) := one_div_le_one_div_of_le (by linarith) he2
            simp only [expFHiQ, Rat.cast_sub, Rat.cast_div, Rat.cast_one]; linarith
          have hx1_pos : (0 : ℝ) < ((x - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < x - 1)
          have hxHi1_pos : (0 : ℝ) < ((iv.xHi - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < iv.xHi - 1)
          have hdiv_le : (expFHiQ : ℝ) / ((iv.xHi - 1 : ℕ) : ℝ) ≤ (1 - (1 - α) ^ (x - 1)) / ((x - 1 : ℕ) : ℝ) :=
            (div_le_div_of_nonneg_right hhi_exp hxHi1_pos.le).trans hanti
          rw [le_div_iff₀ hx1_pos] at hdiv_le
          have heq : expFxR = (expFHiQ : ℝ) / ((iv.xHi - 1 : ℕ) : ℝ) * ((x - 1 : ℕ) : ℝ) := by
            dsimp only [expFxR]; ring
          linarith
        have hrcap : ENNReal.ofReal (dc.rEff : ℝ) * B_min ≤ s_cap := by
          rw [← ENNReal.ofReal_mul (by exact_mod_cast hr_nn)]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [sCap, Rat.cast_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hci.2) (by exact_mod_cast hbHi0)
        have hbd := hcand_bd hx1 hxS hB_le_bud ENNReal.ofReal_ne_top hrcap hexpFx_le1 hexpFx_le_pow
        rw [hci.1.2] at hbd
        calc ENNReal.ofReal (((x - 1 : ℕ) : ℝ) / ((iv.xHi - 1 : ℕ) : ℝ)) *
              ENNReal.ofReal ((envD.cellPLo.getD i 0 * iv.bHi * dc.mNet * expFHiQ : ℚ) : ℝ)
            = ENNReal.ofReal (envD.cellPLo.getD i 0 : ℝ) * (B_min * ENNReal.ofReal (dc.mNet : ℝ) * ENNReal.ofReal expFxR) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by exact_mod_cast hbHi0),
                ← ENNReal.ofReal_mul (mul_nonneg (by exact_mod_cast hbHi0) (by exact_mod_cast hmNet0)),
                ← ENNReal.ofReal_mul (by exact_mod_cast hpD.hcellPLo_nn i hi')]
              congr 1; simp only [expFxR, Rat.cast_mul]; ring
          _ ≤ cellProb (envMu envD) (envD.cells.getD i (0, 0, 0, 0)) *
                cellExpect (envMu envD) (envD.cells.getD i (0, 0, 0, 0))
                  (fun d => bellmanDelta s_cap B_min x (price d) (priceNear d)) :=
              mul_le_mul' (hpD.hcellPLo_le i hi') hbd
  · intro i hi
    have hi' := Finset.mem_range.1 hi
    have hci := list_all_range_iff.1 hcall i hi'
    cases hch : iv.candChoices.getD i none with
    | none => simp
    | some j =>
        simp only [hch, Bool.and_eq_true, decide_eq_true_eq] at hci ⊢
        set dc := deltaCands.getD j ⟨0, 0, 0, 0, 0, 0, ⟨0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0,0,0,0⟩⟩
        have hdc_mem : dc ∈ deltaCands := by
          rw [show dc = deltaCands[j]'hci.1.1 from List.getD_eq_getElem _ _ hci.1.1]
          exact List.getElem_mem hci.1.1
        have ⟨_, hm0p, hrLo, _, _, hmNet0, _⟩ := checkDeltaCand_sound hHD hk4 hb32 hnb hpD dc (hdeltaCands dc hdc_mem)
        have hr_nn : (0 : ℚ) ≤ dc.rEff := le_trans (by norm_num) hrLo
        have harg_nn : (0 : ℚ) ≤ ((iv.xHi - 1 : ℕ) : ℚ) / S * (dc.rEff / dc.m0) :=
          mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by unfold S; positivity)) (div_nonneg hr_nn hm0p.le)
        have he1 : (1 : ℝ) ≤ (expLow (((iv.xHi - 1 : ℕ) : ℚ) / S * (dc.rEff / dc.m0)) iv.jDel 64 : ℝ) := by
          exact_mod_cast one_le_expLow _ iv.jDel 64 harg_nn
        have hexpF_nn : (0 : ℝ) ≤ ((1 - 1 / expLow (((iv.xHi - 1 : ℕ) : ℚ) / S * (dc.rEff / dc.m0)) iv.jDel 64 : ℚ) : ℝ) := by
          simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_one]
          have : 1 / (expLow (((iv.xHi - 1 : ℕ) : ℚ) / S * (dc.rEff / dc.m0)) iv.jDel 64 : ℝ) ≤ 1 :=
            (div_le_one (by linarith)).2 he1
          linarith
        simp only [Rat.cast_mul]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by exact_mod_cast hpD.hcellPLo_nn i hi') (by exact_mod_cast hbHi0))
          (by exact_mod_cast hmNet0)) hexpF_nn

/-- `startVal` of `bellmanUFn` plus the Poissonized `bellmanDelta` credit is at most the loss and excess terms
(a step of `checkInterval_sound`). -/
theorem checkInterval_startBellman_add [Params] {envD : PoisEnvCert} (hpD : PoisEnvProps envD)
    {iv : IntervalCert} {x : ℕ} (hxS : (x : ℝ) < spaceReal) (hwbar1 : H0.wbarOf x ≤ 1)
    {s_cap B_min Dcap : ℝ≥0∞} {dcap sCap binD dlbPosRat lossRat excRat : ℚ}
    (hDcap_le : ∀ d, bellmanDelta s_cap B_min x (price d) (priceNear d) ≤ Dcap) (hDcap_nt : Dcap ≠ ⊤)
    (hdcap_nn : (0 : ℝ) ≤ dcap) (hsCap_nn : (0 : ℝ) ≤ sCap) (h1tD_pos : (0 : ℝ) < 1 - (envD.tail : ℝ))
    (hbinD_nn : (0 : ℝ) ≤ binD)
    (hbinD_le : ENNReal.ofReal (Real.exp ((x : ℝ) * (landing * H0.wbarOf x).toReal) / 2 ^ (envD.kMax + 1)) ≤
      ENNReal.ofReal (binD : ℝ))
    (hμD_pos : (0 : ℝ≥0) < envMu envD) (htD1 : ENNReal.ofReal (envD.tail : ℝ) < 1)
    (hdcap_sub_mono : Monotone' (fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)))
    (hpoisDelta_ge : (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbPosRat : ℝ) ≤
      poisIID (envMu envD) (avgK fun d => bellmanDelta s_cap B_min x (price d) (priceNear d)) 0)
    (hpois_sub : poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) 0 +
      poisIID (envMu envD) (avgK fun d => bellmanDelta s_cap B_min x (price d) (priceNear d)) 0 = Dcap)
    (hloss_le : 1 - budget 0 x ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (lossRat : ℝ))
    (hexc_le : startVal (H0.wbarOf x) (excFn x) x ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ)) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let uLo : ℚ := (iv.xLo : ℚ) / S
    let dcapRatHi : ℚ := if dcap / (2 * uLo) ≤ sCap / 2 then dcap / (2 * uLo) else sCap / 2
    let dlbRat : ℚ :=
      if iv.useMulDelta then dlbPosRat / (1 - envD.tail) - dcapRatHi * (envD.tail / (1 - envD.tail) + binD)
      else dlbPosRat - dcapRatHi * (envD.tail + binD)
    Dcap ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dcapRatHi : ℝ) → 0 ≤ dlbRat →
    startVal (H0.wbarOf x) (bellmanUFn s_cap B_min x) x +
        (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ) ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (lossRat : ℝ) +
        (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ) := by
  intro S uLo dcapRatHi dlbRat hDcap_rat hdlb0
  have hfun := funext (bellmanUFn_add_cap hxS hDcap_le)
  have h1 : startVal (H0.wbarOf x) (bellmanUFn s_cap B_min x) x + Dcap =
      (1 - budget 0 x) + startVal (H0.wbarOf x) (excFn x) x +
        startVal (H0.wbarOf x) (fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) x := by
    conv_lhs => rw [← startVal_const (H0.wbarOf x) hwbar1 Dcap x]
    rw [← startVal_add, hfun, startVal_add, startVal_add, startVal_const (H0.wbarOf x) hwbar1 (1 - budget 0 x) x]
  have hsub_le : startVal (H0.wbarOf x) (fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) x +
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ) ≤ Dcap := by
    have hdcapRat_nn : (0 : ℝ) ≤ dcapRatHi := by
      dsimp only [dcapRatHi]; split_ifs
      · rw [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]; exact div_nonneg hdcap_nn (by unfold uLo S; positivity)
      · rw [Rat.cast_div, Rat.cast_ofNat]; exact div_nonneg hsCap_nn (by norm_num)
    have hdlbPos_nn : (0 : ℝ) ≤ dlbPosRat := by
      by_contra hlt; push Not at hlt
      -- Since `0 ≤ dlbRat` and `dlbRat = dlbPosRat / (1 - tail) - nonneg` or `dlbPosRat - nonneg`, `dlbPosRat ≥ 0`!
      have h0 : (0 : ℝ) ≤ dlbRat := by exact_mod_cast hdlb0
      dsimp only [dlbRat] at h0
      split_ifs at h0
      · simp only [Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_one] at h0
        have hpen_nn : 0 ≤ (dcapRatHi : ℝ) * ((envD.tail : ℝ) / (1 - (envD.tail : ℝ)) + (binD : ℝ)) :=
          mul_nonneg hdcapRat_nn (add_nonneg (div_nonneg (by exact_mod_cast hpD.htail_pos.le) h1tD_pos.le) hbinD_nn)
        have : (dlbPosRat : ℝ) / (1 - (envD.tail : ℝ)) < 0 := div_neg_of_neg_of_pos hlt h1tD_pos
        linarith
      · simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_add] at h0
        have hpen_nn : 0 ≤ (dcapRatHi : ℝ) * ((envD.tail : ℝ) + (binD : ℝ)) :=
          mul_nonneg hdcapRat_nn (add_nonneg (by exact_mod_cast hpD.htail_pos.le) hbinD_nn)
        linarith
    cases hmul : iv.useMulDelta
    · -- Additive Poissonization
      have hpa := startVal_le_poisIID_mono_add (H0.wbarOf x) hwbar1 x envD.kMax (envMu envD) hμD_pos
        hdcap_sub_mono (fun _ => tsub_le_self) hpD.hpois_tail
      have hdlb_add : ENNReal.ofReal (dlbRat : ℝ) +
          ENNReal.ofReal ((dcapRatHi * (envD.tail + binD) : ℚ) : ℝ) = ENNReal.ofReal (dlbPosRat : ℝ) := by
        rw [← ENNReal.ofReal_add (by exact_mod_cast hdlb0) (by
          simp only [Rat.cast_mul, Rat.cast_add]
          exact mul_nonneg hdcapRat_nn (add_nonneg (by exact_mod_cast hpD.htail_pos.le) hbinD_nn))]
        congr 1; simp only [dlbRat, hmul, Bool.false_eq_true, ↓reduceIte, Rat.cast_sub, Rat.cast_mul, Rat.cast_add]; ring
      have hpen_le : Dcap * ENNReal.ofReal (envD.tail : ℝ) +
          Dcap * ENNReal.ofReal (Real.exp ((x : ℝ) * (landing * H0.wbarOf x).toReal) / 2 ^ (envD.kMax + 1)) ≤
          (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal ((dcapRatHi * (envD.tail + binD) : ℚ) : ℝ) := by
        calc _ ≤ ((2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dcapRatHi : ℝ)) * ENNReal.ofReal (envD.tail : ℝ) +
              ((2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dcapRatHi : ℝ)) * ENNReal.ofReal (binD : ℝ) :=
            add_le_add (mul_le_mul_left hDcap_rat _) (mul_le_mul' hDcap_rat hbinD_le)
          _ = (2 * (x : ℝ≥0∞) * ν) * (ENNReal.ofReal (dcapRatHi : ℝ) * (ENNReal.ofReal (envD.tail : ℝ) + ENNReal.ofReal (binD : ℝ))) := by ring
          _ = _ := by
              rw [← ENNReal.ofReal_add (by exact_mod_cast hpD.htail_pos.le) hbinD_nn,
                ← ENNReal.ofReal_mul hdcapRat_nn]
              congr 2; simp only [Rat.cast_mul, Rat.cast_add]
      calc startVal (H0.wbarOf x) (fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) x +
            (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ)
          ≤ (poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) 0 +
              (Dcap * ENNReal.ofReal (envD.tail : ℝ) +
                Dcap * ENNReal.ofReal (Real.exp ((x : ℝ) * (landing * H0.wbarOf x).toReal) / 2 ^ (envD.kMax + 1)))) +
            (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ) := by
            refine add_le_add (hpa.trans (le_of_eq (by ring))) le_rfl
        _ ≤ poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) 0 +
              ((2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal ((dcapRatHi * (envD.tail + binD) : ℚ) : ℝ) +
                (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ)) := by
            rw [add_assoc]; exact add_le_add le_rfl (add_le_add hpen_le le_rfl)
        _ = poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) 0 +
              (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbPosRat : ℝ) := by
            rw [← mul_add, add_comm (ENNReal.ofReal ((dcapRatHi * (envD.tail + binD) : ℚ) : ℝ)), hdlb_add]
        _ ≤ poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) 0 +
              poisIID (envMu envD) (avgK fun d => bellmanDelta s_cap B_min x (price d) (priceNear d)) 0 :=
            add_le_add le_rfl hpoisDelta_ge
        _ = Dcap := hpois_sub
    · -- Multiplicative Poissonization
      have hpm := startVal_le_poisIID_mono_mul (H0.wbarOf x) hwbar1 x envD.kMax (envMu envD) hμD_pos
        hdcap_sub_mono (fun _ => tsub_le_self) hpD.hpois_tail htD1
      have h1tD_eq : 1 - ENNReal.ofReal (envD.tail : ℝ) = ENNReal.ofReal (1 - (envD.tail : ℝ)) := by
        rw [ENNReal.ofReal_sub 1 (by exact_mod_cast hpD.htail_pos.le), ENNReal.ofReal_one]
      have h1tD_posE : ENNReal.ofReal (1 - (envD.tail : ℝ)) ≠ 0 := (ENNReal.ofReal_pos.2 h1tD_pos).ne'
      have hdlb_add : ENNReal.ofReal (dlbRat : ℝ) +
          ENNReal.ofReal ((dcapRatHi * (envD.tail / (1 - envD.tail) + binD) : ℚ) : ℝ) =
          ENNReal.ofReal (dlbPosRat : ℝ) / ENNReal.ofReal (1 - (envD.tail : ℝ)) := by
        rw [← ENNReal.ofReal_add (by exact_mod_cast hdlb0) (by
          simp only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one]
          exact mul_nonneg hdcapRat_nn (add_nonneg (div_nonneg (by exact_mod_cast hpD.htail_pos.le) h1tD_pos.le) hbinD_nn)),
          ← ENNReal.ofReal_div_of_pos h1tD_pos]
        congr 1; simp only [dlbRat, hmul, ↓reduceIte, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_one]; ring
      have hDcap_split : Dcap / ENNReal.ofReal (1 - (envD.tail : ℝ)) =
          Dcap + Dcap * ENNReal.ofReal ((envD.tail / (1 - envD.tail) : ℚ) : ℝ) := by
        rw [← ENNReal.mul_left_inj h1tD_posE ENNReal.ofReal_ne_top, ENNReal.div_mul_cancel h1tD_posE ENNReal.ofReal_ne_top,
          add_mul, mul_assoc, ← ENNReal.ofReal_mul (by rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one]; exact div_nonneg (by exact_mod_cast hpD.htail_pos.le) h1tD_pos.le)]
        have h1 : ((envD.tail / (1 - envD.tail) : ℚ) : ℝ) * (1 - (envD.tail : ℝ)) = (envD.tail : ℝ) := by
          simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_one]; field_simp [h1tD_pos.ne']
        rw [h1, ← mul_add, ← ENNReal.ofReal_add h1tD_pos.le (by exact_mod_cast hpD.htail_pos.le)]
        have : (1 - (envD.tail : ℝ)) + (envD.tail : ℝ) = 1 := by ring
        rw [this, ENNReal.ofReal_one, mul_one]
      have hpois_div : poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) 0 /
          ENNReal.ofReal (1 - (envD.tail : ℝ)) +
          (2 * (x : ℝ≥0∞) * ν) * (ENNReal.ofReal (dlbPosRat : ℝ) / ENNReal.ofReal (1 - (envD.tail : ℝ))) ≤
          Dcap + Dcap * ENNReal.ofReal ((envD.tail / (1 - envD.tail) : ℚ) : ℝ) := by
        conv_rhs => rw [← hDcap_split, ← hpois_sub, ENNReal.add_div]
        rw [← mul_div_assoc]
        exact add_le_add le_rfl (ENNReal.div_le_div_right hpoisDelta_ge _)
      have hpen_le : Dcap * ENNReal.ofReal ((envD.tail / (1 - envD.tail) : ℚ) : ℝ) +
          Dcap * ENNReal.ofReal (Real.exp ((x : ℝ) * (landing * H0.wbarOf x).toReal) / 2 ^ (envD.kMax + 1)) ≤
          (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal ((dcapRatHi * (envD.tail / (1 - envD.tail) + binD) : ℚ) : ℝ) := by
        calc _ ≤ ((2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dcapRatHi : ℝ)) * ENNReal.ofReal ((envD.tail / (1 - envD.tail) : ℚ) : ℝ) +
              ((2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dcapRatHi : ℝ)) * ENNReal.ofReal (binD : ℝ) :=
            add_le_add (mul_le_mul_left hDcap_rat _) (mul_le_mul' hDcap_rat hbinD_le)
          _ = (2 * (x : ℝ≥0∞) * ν) * (ENNReal.ofReal (dcapRatHi : ℝ) *
                (ENNReal.ofReal ((envD.tail / (1 - envD.tail) : ℚ) : ℝ) + ENNReal.ofReal (binD : ℝ))) := by ring
          _ = _ := by
              rw [← ENNReal.ofReal_add (by rw [Rat.cast_div, Rat.cast_sub, Rat.cast_one]; exact div_nonneg (by exact_mod_cast hpD.htail_pos.le) h1tD_pos.le) hbinD_nn,
                ← ENNReal.ofReal_mul hdcapRat_nn]
              congr 2; simp only [Rat.cast_mul, Rat.cast_add]
      have hfin_pen : Dcap * ENNReal.ofReal ((envD.tail / (1 - envD.tail) : ℚ) : ℝ) ≠ ⊤ :=
        ENNReal.mul_ne_top hDcap_nt ENNReal.ofReal_ne_top
      rw [← ENNReal.add_le_add_iff_right hfin_pen]
      calc (startVal (H0.wbarOf x) (fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) x +
            (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ)) +
            Dcap * ENNReal.ofReal ((envD.tail / (1 - envD.tail) : ℚ) : ℝ)
          ≤ (poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) 0 /
              ENNReal.ofReal (1 - (envD.tail : ℝ)) +
              Dcap * ENNReal.ofReal (Real.exp ((x : ℝ) * (landing * H0.wbarOf x).toReal) / 2 ^ (envD.kMax + 1)) +
            (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ)) +
            Dcap * ENNReal.ofReal ((envD.tail / (1 - envD.tail) : ℚ) : ℝ) := by
            rw [h1tD_eq] at hpm; exact add_le_add (add_le_add hpm le_rfl) le_rfl
        _ = poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) 0 /
              ENNReal.ofReal (1 - (envD.tail : ℝ)) +
            ((2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ) +
              (Dcap * ENNReal.ofReal ((envD.tail / (1 - envD.tail) : ℚ) : ℝ) +
                Dcap * ENNReal.ofReal (Real.exp ((x : ℝ) * (landing * H0.wbarOf x).toReal) / 2 ^ (envD.kMax + 1)))) := by ring
        _ ≤ poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) 0 /
              ENNReal.ofReal (1 - (envD.tail : ℝ)) +
            ((2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ) +
              (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal ((dcapRatHi * (envD.tail / (1 - envD.tail) + binD) : ℚ) : ℝ)) :=
            add_le_add le_rfl (add_le_add le_rfl hpen_le)
        _ = poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) 0 /
              ENNReal.ofReal (1 - (envD.tail : ℝ)) +
            (2 * (x : ℝ≥0∞) * ν) * (ENNReal.ofReal (dlbPosRat : ℝ) / ENNReal.ofReal (1 - (envD.tail : ℝ))) := by
            rw [← mul_add, hdlb_add]
        _ ≤ Dcap + Dcap * ENNReal.ofReal ((envD.tail / (1 - envD.tail) : ℚ) : ℝ) := hpois_div
  have htot : (startVal (H0.wbarOf x) (bellmanUFn s_cap B_min x) x +
        (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ)) + Dcap ≤
      ((2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (lossRat : ℝ) +
        (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ)) + Dcap := by
    calc _ = (startVal (H0.wbarOf x) (bellmanUFn s_cap B_min x) x + Dcap) +
            (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ) := by ring
      _ = ((1 - budget 0 x) + startVal (H0.wbarOf x) (excFn x) x) +
            (startVal (H0.wbarOf x) (fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) x +
              (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ)) := by rw [h1]; ring
      _ ≤ ((2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (lossRat : ℝ) +
            (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ)) + Dcap :=
          add_le_add (add_le_add hloss_le hexc_le) hsub_le
  exact (ENNReal.add_le_add_iff_right hDcap_nt).1 htot

/-- The `hExtraRate` term of `small_seedFree_boundBellman` is at most `(2 * x * ν) * hRat`
(a step of `checkInterval_sound`). -/
theorem checkInterval_hh_le [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    (hb32 : 2 ^ subtreeHeight < 2 ^ 32) {envE : PoisEnvCert} (hpE : PoisEnvProps envE)
    {nearTabs p1Tabs : List HingeTableCert}
    (hnearTabs : ∀ t ∈ nearTabs, checkHingeTable digestBits totalHeight subtreeHeight forsTrees forsHeight 1 envE t = true)
    (hp1Tabs : ∀ t ∈ p1Tabs, checkHingeTable digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE t = true)
    {iv : IntervalCert} {x : ℕ} (hxHi : x ≤ iv.xHi) (hxS : (x : ℝ) < spaceReal) (h2xHi : 2 * iv.xHi < 2 ^ digestBits)
    (hwbar1 : H0.wbarOf x ≤ 1) {xlw meanP_mul meanC_mul : ℚ}
    (hxlw_le : (x : ℝ) * (landing * H0.wbarOf x).toReal ≤ (xlw : ℝ)) (hxlw16 : xlw < 16)
    (hcov0 : 0 ≤ iv.covCap) (hLmax_le : H0.LmaxOf x ≤ H0.LmaxOf iv.xHi)
    (hS_mul_ν : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * ν = 1)
    (hP_start : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) price x ≤ ENNReal.ofReal (meanP_mul : ℝ))
    (hC_start : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) priceNear x ≤ ENNReal.ofReal (meanC_mul : ℝ))
    (hmeanP_mul_nn : (0 : ℝ) ≤ meanP_mul) (hmeanC_mul_nn : (0 : ℝ) ≤ meanC_mul)
    (h1tE_pos : (0 : ℝ) < 1 - (envE.tail : ℝ)) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let uHi : ℚ := (iv.xHi : ℚ) / S
    let Mscan := scanMb totalHeight subtreeHeight
    let lmaxHi := lmaxB totalHeight subtreeHeight iv.xHi
    let binE : ℚ := expUp xlw 4 64 / (2 : ℚ) ^ (envE.kMax + 1)
    let pfLo : ℚ := 1 - 1 / (S - (iv.xHi : ℚ))
    let wMinArg : ℚ := (2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)
    let wMinLo : ℚ := 1 / expUp wMinArg 4 64
    let l0 : ℚ := (signatureLimit : ℚ) / (2 : ℚ) ^ subtreeHeight + ((2 * iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S + uHi
    let dcap : ℚ := iv.bHi / 1261
    let sCap : ℚ := iv.rCap * iv.bHi
    let useTabs : Bool := decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length)
    let nearTab := nearTabs.getD iv.nearIdx ⟨0, []⟩
    let p1Tab := p1Tabs.getD iv.p1Idx ⟨0, []⟩
    let c0Thr : ℚ := if useTabs then nearTab.thr else 0
    let p1Thr : ℚ := if useTabs then p1Tab.thr else 0
    let nearHinge : ℚ :=
      if useTabs then
        let nearCells := ((List.range envE.cells.length).map fun i =>
          envE.cellP.getD i 0 * (nearTab.certs.getD i ⟨0,0,0,0,0,0,0,0,0,0,0⟩).val).sum
        (nearCells + envE.restC) / (1 - envE.tail) + (forsTrees : ℚ) * S * binE
      else meanC_mul
    let p1Hinge : ℚ :=
      if useTabs then
        let p1Cells := ((List.range envE.cells.length).map fun i =>
          envE.cellP.getD i 0 * (p1Tab.certs.getD i ⟨0,0,0,0,0,0,0,0,0,0,0⟩).val).sum
        (p1Cells + envE.restP) / (1 - envE.tail) + S * binE
      else meanP_mul
    let hRat : ℚ := ((uHi / (2 ^ forsHeight : ℚ)) * nearHinge + uHi * p1Hinge) / 2
    let B_min : ℝ≥0∞ := ENNReal.ofReal (iv.bHi : ℝ)
    let s_cap : ℝ≥0∞ := ENNReal.ofReal (sCap : ℝ)
    let covCapE : ℝ≥0∞ := ENNReal.ofReal (iv.covCap : ℝ)
    (0 : ℝ) < S → ν = ENNReal.ofReal (1 / (S : ℝ)) → (0 : ℝ) ≤ binE → wMinArg < 16 →
    (0 : ℝ) ≤ pfLo → (0 : ℝ) ≤ wMinLo → ENNReal.ofReal (pfLo : ℝ) ≤ probeFactor x →
    ENNReal.ofReal (wMinLo : ℝ) ≤ wMinOf x → B_min ≤ budget 0 x → (0 : ℝ) ≤ sCap → (0 : ℝ) ≤ dcap →
    deltaCap B_min = ENNReal.ofReal (dcap : ℝ) →
    iv.covCap + sCap + 2 * dcap ≤ wMinLo * pfLo * iv.bHi →
    l0 + uHi / (2 ^ forsHeight : ℚ) * c0Thr ≤ iv.covCap →
    iv.covCap + sCap + 2 * dcap + wMinLo * pfLo * (uHi * p1Thr) ≤ wMinLo * pfLo →
    (x : ℝ≥0∞) * (ν * startVal (H0.wbarOf x) (hExtraRate x (H0.LmaxOf x) s_cap B_min covCapE) x) ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (hRat : ℝ) := by
  intro S uHi Mscan lmaxHi binE pfLo wMinArg wMinLo l0 dcap sCap useTabs nearTab p1Tab c0Thr p1Thr nearHinge
    p1Hinge hRat B_min s_cap covCapE hS_pos hνR hbinE_nn hwMin16 hpf_nn hwMin_nn hpf_ge hwMin_ge hB_le_bud
    hsCap_nn hdcap_nn hdeltaCap_eq hhBgap hhCov hhPgap
  have hc0_nn : (0 : ℚ) ≤ c0Thr := by
    dsimp only [c0Thr]; split_ifs with hut
    · simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq] at hut
      have hmem : nearTab ∈ nearTabs := by
        rw [show nearTab = nearTabs[iv.nearIdx]'hut.1 from List.getD_eq_getElem _ _ hut.1]
        exact List.getElem_mem hut.1
      exact (checkHingeTable_sound hHD hk4 hb32 1 hpE nearTab (hnearTabs nearTab hmem)).1
    · exact le_rfl
  have hp1_nn : (0 : ℚ) ≤ p1Thr := by
    dsimp only [p1Thr]; split_ifs with hut
    · simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq] at hut
      have hmem : p1Tab ∈ p1Tabs := by
        rw [show p1Tab = p1Tabs[iv.p1Idx]'hut.2 from List.getD_eq_getElem _ _ hut.2]
        exact List.getElem_mem hut.2
      exact (checkHingeTable_sound hHD hk4 hb32 0 hpE p1Tab (hp1Tabs p1Tab hmem)).1
    · exact le_rfl
  set C0E : ℝ≥0∞ := ENNReal.ofReal (c0Thr : ℝ) * ν
  set P1E : ℝ≥0∞ := ENNReal.ofReal (p1Thr : ℝ) * ν
  have hcov0_hyp : (signatureLimit : ℝ≥0∞) * idxRate + cCoinDet x (H0.LmaxOf x) + (x : ℝ≥0∞) * ν +
      (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * C0E ≤ covCapE := by
    have hl0_ge : (signatureLimit : ℝ≥0∞) * idxRate + cCoinDet x (H0.LmaxOf x) + (x : ℝ≥0∞) * ν ≤
        ENNReal.ofReal (l0 : ℝ) := by
      have h1 : (signatureLimit : ℝ≥0∞) * idxRate = ENNReal.ofReal ((signatureLimit : ℝ) / (2 : ℝ) ^ subtreeHeight) := by
        unfold idxRate
        rw [← ENNReal.ofReal_natCast signatureLimit, ENNReal.ofReal_div_of_pos (by positivity)]
        rw [div_eq_mul_inv]; congr 1
        rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
      have h2 : cCoinDet x (H0.LmaxOf x) ≤ ENNReal.ofReal ((((2 * iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S : ℚ) : ℝ) := by
        unfold cCoinDet
        have htot : ν * ((x : ℝ≥0∞) + ((H0.scanM - 1 : ℕ) : ℝ≥0∞) * (H0.LmaxOf x : ℝ≥0∞)) + (x : ℝ≥0∞) * ν =
            (((2 * x + (H0.scanM - 1) * H0.LmaxOf x : ℕ) : ℝ≥0∞)) * ν := by push_cast; ring
        rw [htot, hνR, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_one_div, Rat.cast_div, Rat.cast_natCast]
        refine div_le_div_of_nonneg_right ?_ hS_pos.le
        have hmul : (H0.scanM - 1) * H0.LmaxOf x ≤ (Mscan - 1) * lmaxHi := Nat.mul_le_mul_left _ hLmax_le
        exact_mod_cast (by omega : 2 * x + (H0.scanM - 1) * H0.LmaxOf x ≤ 2 * iv.xHi + (Mscan - 1) * lmaxHi)
      have h3 : (x : ℝ≥0∞) * ν ≤ ENNReal.ofReal (uHi : ℝ) := by
        rw [hνR, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_one_div]; simp only [uHi, Rat.cast_div, Rat.cast_natCast]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hxHi) hS_pos.le
      calc _ ≤ ENNReal.ofReal ((signatureLimit : ℝ) / (2 : ℝ) ^ subtreeHeight) +
            ENNReal.ofReal ((((2 * iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S : ℚ) : ℝ) +
            ENNReal.ofReal (uHi : ℝ) := add_le_add (add_le_add (le_of_eq h1) h2) h3
        _ = ENNReal.ofReal (l0 : ℝ) := by
            rw [← ENNReal.ofReal_add (by positivity) (by rw [Rat.cast_div]; exact div_nonneg (Nat.cast_nonneg _) hS_pos.le),
              ← ENNReal.ofReal_add (by positivity) (by simp only [uHi, Rat.cast_div, Rat.cast_natCast]; exact div_nonneg (Nat.cast_nonneg _) hS_pos.le)]
            congr 1; simp only [l0, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
    have hc0_le : (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * C0E ≤
        ENNReal.ofReal (((uHi / (2 ^ forsHeight : ℚ)) * c0Thr : ℚ) : ℝ) := by
      have h1 : (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (c0Thr : ℝ) * ν) =
          ((x : ℝ≥0∞) * ν) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (c0Thr : ℝ) := by ring
      rw [h1, hνR, ← ENNReal.ofReal_natCast x, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        show ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (2 : ℝ) ^ forsHeight) by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]; congr 1; rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [uHi, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
      have hxR : (x : ℝ) ≤ iv.xHi := by exact_mod_cast hxHi
      have h1' : (x : ℝ) * (1 / (S : ℝ)) * (1 / (2 : ℝ) ^ forsHeight) ≤ (iv.xHi : ℝ) / (S : ℝ) / (2 : ℝ) ^ forsHeight := by
        have : (x : ℝ) / (S : ℝ) / (2 : ℝ) ^ forsHeight ≤ (iv.xHi : ℝ) / (S : ℝ) / (2 : ℝ) ^ forsHeight :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hxR hS_pos.le) (by positivity)
        linarith [show (x : ℝ) * (1 / (S : ℝ)) * (1 / (2 : ℝ) ^ forsHeight) = (x : ℝ) / (S : ℝ) / (2 : ℝ) ^ forsHeight by ring]
      exact mul_le_mul_of_nonneg_right h1' (by exact_mod_cast hc0_nn)
    calc _ ≤ ENNReal.ofReal (l0 : ℝ) + ENNReal.ofReal (((uHi / (2 ^ forsHeight : ℚ)) * c0Thr : ℚ) : ℝ) :=
          add_le_add hl0_ge hc0_le
      _ = ENNReal.ofReal ((l0 + (uHi / (2 ^ forsHeight : ℚ)) * c0Thr : ℚ) : ℝ) := by
          have hl0_nn : (0 : ℝ) ≤ (l0 : ℝ) := by
            simp only [l0, uHi, Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
            exact add_nonneg (add_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity))
              (div_nonneg (Nat.cast_nonneg _) hS_pos.le)) (div_nonneg (Nat.cast_nonneg _) hS_pos.le)
          have hc0t_nn : (0 : ℝ) ≤ (((uHi / (2 ^ forsHeight : ℚ)) * c0Thr : ℚ) : ℝ) := by
            simp only [uHi, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
            exact mul_nonneg (div_nonneg (div_nonneg (Nat.cast_nonneg _) hS_pos.le) (by positivity))
              (by exact_mod_cast hc0_nn)
          rw [← ENNReal.ofReal_add hl0_nn hc0t_nn]; congr 1; simp only [Rat.cast_add]
      _ ≤ covCapE := ENNReal.ofReal_le_ofReal (by
          have hq : l0 + uHi / (2 ^ forsHeight : ℚ) * c0Thr ≤ iv.covCap := by
            exact hhCov
          exact_mod_cast hq)
  have hB_gap_hyp : covCapE + s_cap + 2 * deltaCap B_min ≤ wMinOf x * probeFactor x * budget 0 x := by
    rw [hdeltaCap_eq]
    calc covCapE + s_cap + 2 * ENNReal.ofReal (dcap : ℝ)
        = ENNReal.ofReal ((iv.covCap + sCap + 2 * dcap : ℚ) : ℝ) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by exact_mod_cast hcov0) hsCap_nn,
            ← ENNReal.ofReal_add (add_nonneg (by exact_mod_cast hcov0) hsCap_nn) (by positivity)]
          congr 1; simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
      _ ≤ ENNReal.ofReal ((wMinLo * pfLo * iv.bHi : ℚ) : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hhBgap)
      _ = ENNReal.ofReal (wMinLo : ℝ) * ENNReal.ofReal (pfLo : ℝ) * B_min := by
          rw [← ENNReal.ofReal_mul hwMin_nn, ← ENNReal.ofReal_mul (mul_nonneg hwMin_nn hpf_nn)]
          congr 1; simp only [Rat.cast_mul]
      _ ≤ wMinOf x * probeFactor x * budget 0 x := by gcongr
  have hP_gap_hyp : covCapE + s_cap + 2 * deltaCap B_min + wMinOf x * probeFactor x * ((x : ℝ≥0∞) * P1E) ≤
      wMinOf x * probeFactor x := by
    have hxP1_le : (x : ℝ≥0∞) * P1E ≤ ENNReal.ofReal ((uHi * p1Thr : ℚ) : ℝ) := by
      have h1 : (x : ℝ≥0∞) * (ENNReal.ofReal (p1Thr : ℝ) * ν) = ((x : ℝ≥0∞) * ν) * ENNReal.ofReal (p1Thr : ℝ) := by ring
      rw [h1, hνR, ← ENNReal.ofReal_natCast x, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [uHi, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
      rw [mul_one_div]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hxHi) hS_pos.le) (by exact_mod_cast hp1_nn)
    have hpf1 : probeFactor x ≤ 1 := by
      unfold probeFactor; rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 0 ≤ 1 / (spaceReal - (x : ℝ)) := div_nonneg zero_le_one (by linarith)
      linarith
    have hwp_le1 : wMinOf x * probeFactor x ≤ 1 := mul_le_one' (pow_le_one' hpf1 _) hpf1
    have hwp_ge : ENNReal.ofReal ((wMinLo * pfLo : ℚ) : ℝ) ≤ wMinOf x * probeFactor x := by
      rw [Rat.cast_mul, ENNReal.ofReal_mul hwMin_nn]; exact mul_le_mul' hwMin_ge hpf_ge
    -- Notice `covCap + sCap + 2*dcap ≤ wMinLo * pfLo * (1 - uHi * p1Thr) ≤ (wMinOf * probeFactor) * (1 - uHi * p1Thr)`!
    have huP1_le1 : ((uHi * p1Thr : ℚ) : ℝ) ≤ 1 := by
      have hw_pos : (0 : ℝ) < (wMinLo : ℝ) * (pfLo : ℝ) := by
        have h1 : (0 : ℝ) < wMinLo := by
          simp only [wMinLo, Rat.cast_div, Rat.cast_one]
          have hden1 : (1 : ℝ) < (S : ℝ) - (iv.xHi : ℝ) := by
            have : iv.xHi + 2 ≤ 2 ^ digestBits := by rw [digestBits_eq] at h2xHi ⊢; omega
            have hR : ((iv.xHi + 2 : ℕ) : ℝ) ≤ (S : ℝ) := by unfold S; exact_mod_cast this
            push_cast at hR; linarith
          have hwArg_nn : (0 : ℚ) ≤ wMinArg := div_nonneg (by positivity) (by exact_mod_cast (by linarith : (0 : ℝ) ≤ (S : ℝ) - (iv.xHi : ℝ) - 1))
          exact div_pos zero_lt_one (lt_of_lt_of_le (Real.exp_pos _) (exp_le_expUp wMinArg 4 64 hwArg_nn (by norm_num at hwMin16 ⊢; exact hwMin16)))
        have h2 : (0 : ℝ) < pfLo := by
          have hden1 : (1 : ℝ) < (S : ℝ) - (iv.xHi : ℝ) := by
            have : iv.xHi + 2 ≤ 2 ^ digestBits := by rw [digestBits_eq] at h2xHi ⊢; omega
            have hR : ((iv.xHi + 2 : ℕ) : ℝ) ≤ (S : ℝ) := by unfold S; exact_mod_cast this
            push_cast at hR; linarith
          simp only [pfLo, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
          have : 1 / ((S : ℝ) - (iv.xHi : ℝ)) < 1 := (div_lt_one (by linarith)).2 hden1
          linarith
        exact mul_pos h1 h2
      have hqQ : iv.covCap + sCap + 2 * dcap + wMinLo * pfLo * (uHi * p1Thr) ≤ wMinLo * pfLo := by
        exact hhPgap
      have hq : ((iv.covCap + sCap + 2 * dcap + wMinLo * pfLo * (uHi * p1Thr) : ℚ) : ℝ) ≤ ((wMinLo * pfLo : ℚ) : ℝ) := by
        exact_mod_cast hqQ
      have hnn : (0 : ℝ) ≤ (iv.covCap : ℝ) + (sCap : ℝ) + 2 * (dcap : ℝ) := by
        have : (0 : ℝ) ≤ iv.covCap := by exact_mod_cast hcov0
        linarith
      simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat] at hq
      have hmul_le : (wMinLo : ℝ) * (pfLo : ℝ) * ((uHi * p1Thr : ℚ) : ℝ) ≤ (wMinLo : ℝ) * (pfLo : ℝ) := by
        simp only [Rat.cast_mul]; linarith
      exact (mul_le_iff_le_one_right hw_pos).1 hmul_le
    have hsum_le1 : covCapE + s_cap + 2 * deltaCap B_min ≤
        ENNReal.ofReal ((wMinLo * pfLo : ℚ) : ℝ) * ENNReal.ofReal (1 - ((uHi * p1Thr : ℚ) : ℝ)) := by
      rw [hdeltaCap_eq, ← ENNReal.ofReal_mul (by rw [Rat.cast_mul]; exact mul_nonneg hwMin_nn hpf_nn)]
      rw [show covCapE + s_cap + 2 * ENNReal.ofReal (dcap : ℝ) = ENNReal.ofReal ((iv.covCap + sCap + 2 * dcap : ℚ) : ℝ) by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by exact_mod_cast hcov0) hsCap_nn,
          ← ENNReal.ofReal_add (add_nonneg (by exact_mod_cast hcov0) hsCap_nn) (by positivity)]
        congr 1; simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]]
      refine ENNReal.ofReal_le_ofReal ?_
      have hqQ : iv.covCap + sCap + 2 * dcap + wMinLo * pfLo * (uHi * p1Thr) ≤ wMinLo * pfLo := by
        exact hhPgap
      have hq : ((iv.covCap + sCap + 2 * dcap + wMinLo * pfLo * (uHi * p1Thr) : ℚ) : ℝ) ≤ ((wMinLo * pfLo : ℚ) : ℝ) := by
        exact_mod_cast hqQ
      simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat] at hq ⊢; linarith
    calc covCapE + s_cap + 2 * deltaCap B_min + wMinOf x * probeFactor x * ((x : ℝ≥0∞) * P1E)
        ≤ (wMinOf x * probeFactor x) * ENNReal.ofReal (1 - ((uHi * p1Thr : ℚ) : ℝ)) +
          (wMinOf x * probeFactor x) * ENNReal.ofReal ((uHi * p1Thr : ℚ) : ℝ) :=
          add_le_add (hsum_le1.trans (mul_le_mul_left hwp_ge _)) (mul_le_mul_right hxP1_le _)
      _ = (wMinOf x * probeFactor x) * (ENNReal.ofReal (1 - ((uHi * p1Thr : ℚ) : ℝ)) +
            ENNReal.ofReal ((uHi * p1Thr : ℚ) : ℝ)) := by rw [← mul_add]
      _ = wMinOf x * probeFactor x := by
          rw [← ENNReal.ofReal_add (by linarith) (by simp only [uHi, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]; exact mul_nonneg (by positivity) (by exact_mod_cast hp1_nn))]
          have : (1 - ((uHi * p1Thr : ℚ) : ℝ)) + ((uHi * p1Thr : ℚ) : ℝ) = 1 := by ring
          rw [this, ENNReal.ofReal_one, mul_one]
  have hwp_le1 : wMinOf x * probeFactor x ≤ 1 := by
    have hpf1 : probeFactor x ≤ 1 := by
      unfold probeFactor; rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 0 ≤ 1 / (spaceReal - (x : ℝ)) := div_nonneg zero_le_one (by linarith)
      linarith
    exact mul_le_one' (pow_le_one' hpf1 _) hpf1
  have hh_pw := hExtraRate_le hcov0_hyp hB_gap_hyp hP_gap_hyp hwp_le1
  have hnear_bd : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) (fun d => priceNear d - C0E) x ≤
      ENNReal.ofReal (nearHinge : ℝ) := by
    dsimp only [nearHinge, C0E, c0Thr]
    split_ifs with hut
    · simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq] at hut
      have hmem : nearTab ∈ nearTabs := by
        rw [show nearTab = nearTabs[iv.nearIdx]'hut.1 from List.getD_eq_getElem _ _ hut.1]
        exact List.getElem_mem hut.1
      have ⟨hthr0, _, htab_ok⟩ := checkHingeTable_sound hHD hk4 hb32 1 hpE nearTab (hnearTabs nearTab hmem)
      have hht := hingeTab_startVal_le hHD 1 (Or.inr rfl) hpE hthr0 htab_ok hwbar1 hxlw_le hxlw16
      simp only [one_ne_zero, ↓reduceIte] at hht
      exact hht
    · simpa using hC_start
  have hp1_bd : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) (fun d => price d - P1E) x ≤
      ENNReal.ofReal (p1Hinge : ℝ) := by
    dsimp only [p1Hinge, P1E, p1Thr]
    split_ifs with hut
    · simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq] at hut
      have hmem : p1Tab ∈ p1Tabs := by
        rw [show p1Tab = p1Tabs[iv.p1Idx]'hut.2 from List.getD_eq_getElem _ _ hut.2]
        exact List.getElem_mem hut.2
      have ⟨hthr0, _, htab_ok⟩ := checkHingeTable_sound hHD hk4 hb32 0 hpE p1Tab (hp1Tabs p1Tab hmem)
      have hht := hingeTab_startVal_le hHD 0 (Or.inl rfl) hpE hthr0 htab_ok hwbar1 hxlw_le hxlw16
      simp only [↓reduceIte] at hht
      exact hht
    · simpa using hP_start
  have hnearH_nn : (0 : ℝ) ≤ nearHinge := by
    dsimp only [nearHinge]; split_ifs with hut
    · simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq] at hut
      have hmem : nearTab ∈ nearTabs := by
        rw [show nearTab = nearTabs[iv.nearIdx]'hut.1 from List.getD_eq_getElem _ _ hut.1]
        exact List.getElem_mem hut.1
      have ⟨_, _, htab_ok⟩ := checkHingeTable_sound hHD hk4 hb32 1 hpE nearTab (hnearTabs nearTab hmem)
      have hc_nn : (0 : ℝ) ≤ (((List.range envE.cells.length).map fun i =>
          envE.cellP.getD i 0 * (nearTab.certs.getD i ⟨0,0,0,0,0,0,0,0,0,0,0⟩).val).sum : ℚ) := by
        rw [list_sum_range_eq_finset, Rat.cast_sum]
        exact Finset.sum_nonneg fun i hi => by
          rw [Rat.cast_mul]; exact mul_nonneg (env_cellP_nonneg hpE (Finset.mem_range.1 hi))
            (by exact_mod_cast (htab_ok i (Finset.mem_range.1 hi)).1)
      simp only [Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast]
      exact add_nonneg (div_nonneg (add_nonneg hc_nn (by exact_mod_cast hpE.hrestC_nn)) h1tE_pos.le)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hS_pos.le) hbinE_nn)
    · exact hmeanC_mul_nn
  have hp1H_nn : (0 : ℝ) ≤ p1Hinge := by
    dsimp only [p1Hinge]; split_ifs with hut
    · simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq] at hut
      have hmem : p1Tab ∈ p1Tabs := by
        rw [show p1Tab = p1Tabs[iv.p1Idx]'hut.2 from List.getD_eq_getElem _ _ hut.2]
        exact List.getElem_mem hut.2
      have ⟨_, _, htab_ok⟩ := checkHingeTable_sound hHD hk4 hb32 0 hpE p1Tab (hp1Tabs p1Tab hmem)
      have hc_nn : (0 : ℝ) ≤ (((List.range envE.cells.length).map fun i =>
          envE.cellP.getD i 0 * (p1Tab.certs.getD i ⟨0,0,0,0,0,0,0,0,0,0,0⟩).val).sum : ℚ) := by
        rw [list_sum_range_eq_finset, Rat.cast_sum]
        exact Finset.sum_nonneg fun i hi => by
          rw [Rat.cast_mul]; exact mul_nonneg (env_cellP_nonneg hpE (Finset.mem_range.1 hi))
            (by exact_mod_cast (htab_ok i (Finset.mem_range.1 hi)).1)
      simp only [Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_mul]
      exact add_nonneg (div_nonneg (add_nonneg hc_nn (by exact_mod_cast hpE.hrestP_nn)) h1tE_pos.le)
        (mul_nonneg hS_pos.le hbinE_nn)
    · exact hmeanP_mul_nn
  have hstart_h : startVal (H0.wbarOf x) (hExtraRate x (H0.LmaxOf x) s_cap B_min covCapE) x ≤
      ENNReal.ofReal (((uHi / (2 ^ forsHeight : ℚ)) * nearHinge + uHi * p1Hinge : ℚ) : ℝ) := by
    calc startVal (H0.wbarOf x) (hExtraRate x (H0.LmaxOf x) s_cap B_min covCapE) x
        ≤ startVal (H0.wbarOf x) (fun d => (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * (priceNear d - C0E) +
            (x : ℝ≥0∞) * (price d - P1E)) x := startVal_mono _ hh_pw x
      _ = (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * startVal (H0.wbarOf x) (fun d => priceNear d - C0E) x +
          (x : ℝ≥0∞) * startVal (H0.wbarOf x) (fun d => price d - P1E) x := by
          rw [startVal_add, startVal_const_mul, startVal_const_mul]
      _ = ((x : ℝ≥0∞) * ν) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ *
            (((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) (fun d => priceNear d - C0E) x) +
          ((x : ℝ≥0∞) * ν) * (((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) (fun d => price d - P1E) x) := by
          congr 1
          · calc (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * startVal (H0.wbarOf x) (fun d => priceNear d - C0E) x
                = (x : ℝ≥0∞) * ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ *
                    ((ν * ((2 ^ digestBits : ℕ) : ℝ≥0∞)) * startVal (H0.wbarOf x) (fun d => priceNear d - C0E) x) := by
                  rw [mul_comm ν, hS_mul_ν, one_mul]
              _ = _ := by ring
          · calc (x : ℝ≥0∞) * startVal (H0.wbarOf x) (fun d => price d - P1E) x
                = (x : ℝ≥0∞) * ((ν * ((2 ^ digestBits : ℕ) : ℝ≥0∞)) * startVal (H0.wbarOf x) (fun d => price d - P1E) x) := by
                  rw [mul_comm ν, hS_mul_ν, one_mul]
              _ = _ := by ring
      _ ≤ ENNReal.ofReal (uHi : ℝ) * ENNReal.ofReal (1 / (2 : ℝ) ^ forsHeight) * ENNReal.ofReal (nearHinge : ℝ) +
          ENNReal.ofReal (uHi : ℝ) * ENNReal.ofReal (p1Hinge : ℝ) := by
          have hxν_le : (x : ℝ≥0∞) * ν ≤ ENNReal.ofReal (uHi : ℝ) := by
            rw [hνR, ← ENNReal.ofReal_natCast x, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_one_div]; simp only [uHi, Rat.cast_div, Rat.cast_natCast]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hxHi) hS_pos.le
          have ha_eq : ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / (2 : ℝ) ^ forsHeight) := by
            rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]; congr 1; rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
          rw [ha_eq]
          exact add_le_add (mul_le_mul' (mul_le_mul_left hxν_le _) hnear_bd) (mul_le_mul' hxν_le hp1_bd)
      _ = ENNReal.ofReal (((uHi / (2 ^ forsHeight : ℚ)) * nearHinge + uHi * p1Hinge : ℚ) : ℝ) := by
          have huHi_nn : (0 : ℝ) ≤ uHi := by simp only [uHi, Rat.cast_div, Rat.cast_natCast]; exact div_nonneg (Nat.cast_nonneg _) hS_pos.le
          rw [← ENNReal.ofReal_mul huHi_nn, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul huHi_nn,
            ← ENNReal.ofReal_add (mul_nonneg (by positivity) hnearH_nn) (mul_nonneg huHi_nn hp1H_nn)]
          congr 1; simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]; ring
  calc (x : ℝ≥0∞) * (ν * startVal (H0.wbarOf x) (hExtraRate x (H0.LmaxOf x) s_cap B_min covCapE) x)
      ≤ ((x : ℝ≥0∞) * ν) * ENNReal.ofReal (((uHi / (2 ^ forsHeight : ℚ)) * nearHinge + uHi * p1Hinge : ℚ) : ℝ) := by
        rw [← mul_assoc]; exact mul_le_mul_right hstart_h _
    _ = (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (hRat : ℝ) := by
        rw [mul_assoc (2 : ℝ≥0∞), mul_comm (2 : ℝ≥0∞), mul_assoc ((x : ℝ≥0∞) * ν)]
        congr 1; rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; simp only [hRat, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]; ring

/-- The failure coefficient of `small_seedFree_boundBellman` is at most `4 * (x + signatureLimit)`. -/
theorem checkInterval_fail_coef [Params] {x : ℕ} (hx2 : x < 2 ^ digestBits) :
    ((x + signatureLimit : ℕ) : ℝ≥0∞) + (x : ℝ≥0∞) * (ν * failCoefU x) +
      ((x : ℝ≥0∞) * ν) * (signatureLimit : ℝ≥0∞) ≤ ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) := by
  have hS_e_pos : ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hS_e_nt : ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hν_eq : ν = ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ := by unfold ν; push_cast; rfl
  have hxν1 : (x : ℝ≥0∞) * ν ≤ 1 := by
    rw [hν_eq, ← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl hS_e_pos) (Or.inl hS_e_nt), one_mul]
    exact_mod_cast (by omega : x ≤ 2 ^ digestBits)
  have hfU : failCoefU x ≤ ((2 * (x + signatureLimit) : ℕ) : ℝ≥0∞) := by
    unfold failCoefU
    have ha1 : ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ ≤ 1 :=
      ENNReal.inv_le_one.2 (by exact_mod_cast Nat.one_le_two_pow)
    calc (signatureLimit : ℝ≥0∞) + ((2 ^ forsHeight : ℕ) : ℝ≥0∞)⁻¹ * ((x : ℝ≥0∞) + (signatureLimit : ℝ≥0∞))
        ≤ (signatureLimit : ℝ≥0∞) + 1 * ((x : ℝ≥0∞) + (signatureLimit : ℝ≥0∞)) :=
          add_le_add le_rfl (mul_le_mul_left ha1 _)
      _ ≤ ((2 * (x + signatureLimit) : ℕ) : ℝ≥0∞) := by
          rw [one_mul]; norm_cast; omega
  calc ((x + signatureLimit : ℕ) : ℝ≥0∞) + (x : ℝ≥0∞) * (ν * failCoefU x) + ((x : ℝ≥0∞) * ν) * (signatureLimit : ℝ≥0∞)
      = ((x + signatureLimit : ℕ) : ℝ≥0∞) + ((x : ℝ≥0∞) * ν) * failCoefU x + ((x : ℝ≥0∞) * ν) * (signatureLimit : ℝ≥0∞) := by ring
    _ ≤ ((x + signatureLimit : ℕ) : ℝ≥0∞) + 1 * ((2 * (x + signatureLimit) : ℕ) : ℝ≥0∞) + 1 * (signatureLimit : ℝ≥0∞) :=
        add_le_add (add_le_add le_rfl (mul_le_mul' hxν1 hfU)) (mul_le_mul_left hxν1 _)
    _ ≤ ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) := by
        rw [one_mul, one_mul]; norm_cast; omega

/-- The rational terms of `checkInterval` sum to at most `targetRat + dlbRat` (a step of `checkInterval_sound`). -/
theorem checkInterval_rat_sum [Params] (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees)
    (hb32 : 2 ^ subtreeHeight < 2 ^ 32) {envE : PoisEnvCert} (hpE : PoisEnvProps envE)
    {nearTabs p1Tabs : List HingeTableCert}
    (hnearTabs : ∀ t ∈ nearTabs, checkHingeTable digestBits totalHeight subtreeHeight forsTrees forsHeight 1 envE t = true)
    (hp1Tabs : ∀ t ∈ p1Tabs, checkHingeTable digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE t = true)
    {iv : IntervalCert} (hub : iv.useBellman = true) (hcov0 : 0 ≤ iv.covCap) (hbHi0 : 0 ≤ iv.bHi)
    {xlw lwHi meanP_mul meanC_mul lossRat excRat dlbRat : ℚ}
    (hlw_nn : (0 : ℝ) ≤ lwHi) (hmeanP_mul_nn : (0 : ℝ) ≤ meanP_mul) (hmeanC_mul_nn : (0 : ℝ) ≤ meanC_mul)
    (h1tE_pos : (0 : ℝ) < 1 - (envE.tail : ℝ)) (hloss_nn : (0 : ℝ) ≤ lossRat) (hexc_nn : (0 : ℝ) ≤ excRat)
    (hdlb0 : 0 ≤ dlbRat) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let uHi : ℚ := (iv.xHi : ℚ) / S
    let binE : ℚ := expUp xlw 4 64 / (2 : ℚ) ^ (envE.kMax + 1)
    let gNewRat : ℚ := (lwHi / 2) * (meanP_mul + meanC_mul * (if iv.useBellman then iv.bHi / 1261 else 0))
    let price2Rat : ℚ := (uHi * lwHi / 2) * meanP_mul
    let targetRat : ℚ := (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (iv.xHi : ℚ))
    let dcap : ℚ := iv.bHi / 1261
    let sCap : ℚ := iv.rCap * iv.bHi
    let useTabs : Bool := decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length)
    let nearTab := nearTabs.getD iv.nearIdx ⟨0, []⟩
    let p1Tab := p1Tabs.getD iv.p1Idx ⟨0, []⟩
    let nearHinge : ℚ :=
      if useTabs then
        let nearCells := ((List.range envE.cells.length).map fun i =>
          envE.cellP.getD i 0 * (nearTab.certs.getD i ⟨0,0,0,0,0,0,0,0,0,0,0⟩).val).sum
        (nearCells + envE.restC) / (1 - envE.tail) + (forsTrees : ℚ) * S * binE
      else meanC_mul
    let p1Hinge : ℚ :=
      if useTabs then
        let p1Cells := ((List.range envE.cells.length).map fun i =>
          envE.cellP.getD i 0 * (p1Tab.certs.getD i ⟨0,0,0,0,0,0,0,0,0,0,0⟩).val).sum
        (p1Cells + envE.restP) / (1 - envE.tail) + S * binE
      else meanP_mul
    let hRat : ℚ := ((uHi / (2 ^ forsHeight : ℚ)) * nearHinge + uHi * p1Hinge) / 2
    let covRat : ℚ := (iv.covCap / 2) * (uHi * meanP_mul)
    let nearDropRat : ℚ := ((2 : ℚ) ^ 32 / S) * (sCap + 3 * dcap) / 2
    (0 : ℝ) < S → (0 : ℝ) ≤ binE → (0 : ℝ) ≤ sCap → (0 : ℝ) ≤ dcap →
    lossRat - dlbRat + excRat + covRat + hRat + gNewRat + price2Rat + nearDropRat ≤ targetRat →
    ENNReal.ofReal (lossRat : ℝ) + ENNReal.ofReal (excRat : ℝ) + ENNReal.ofReal (hRat : ℝ) +
        ENNReal.ofReal (covRat : ℝ) + ENNReal.ofReal (gNewRat : ℝ) + ENNReal.ofReal (price2Rat : ℝ) +
        ENNReal.ofReal (nearDropRat : ℝ) ≤
      ENNReal.ofReal (targetRat : ℝ) + ENNReal.ofReal (dlbRat : ℝ) := by
  intro S uHi binE gNewRat price2Rat targetRat dcap sCap useTabs nearTab p1Tab nearHinge p1Hinge hRat covRat
    nearDropRat hS_pos hbinE_nn hsCap_nn hdcap_nn hqQ
  have hcov_nn : (0 : ℝ) ≤ covRat := by
    simp only [covRat, uHi, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
    exact mul_nonneg (div_nonneg (by exact_mod_cast hcov0) (by norm_num)) (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hS_pos.le) hmeanP_mul_nn)
  have hgNew_nn : (0 : ℝ) ≤ gNewRat := by
    simp only [gNewRat, hub, ↓reduceIte, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
    exact mul_nonneg (div_nonneg hlw_nn (by norm_num))
      (add_nonneg hmeanP_mul_nn (mul_nonneg hmeanC_mul_nn (div_nonneg (by exact_mod_cast hbHi0) (by norm_num))))
  have hp2_nn : (0 : ℝ) ≤ price2Rat := by
    simp only [price2Rat, uHi, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast]
    exact mul_nonneg (div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hS_pos.le) hlw_nn) (by norm_num)) hmeanP_mul_nn
  have hnd_nn : (0 : ℝ) ≤ nearDropRat := by
    simp only [nearDropRat, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_pow, Rat.cast_ofNat]
    exact div_nonneg (mul_nonneg (by positivity) (add_nonneg hsCap_nn (mul_nonneg (by norm_num) hdcap_nn))) (by norm_num)
  have hh_nn : (0 : ℝ) ≤ hRat := by
    have h1 : (0 : ℝ) ≤ nearHinge := by
      dsimp only [nearHinge]; split_ifs with hut
      · simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq] at hut
        have hmem : nearTab ∈ nearTabs := by
          rw [show nearTab = nearTabs[iv.nearIdx]'hut.1 from List.getD_eq_getElem _ _ hut.1]
          exact List.getElem_mem hut.1
        have ⟨_, _, htab_ok⟩ := checkHingeTable_sound hHD hk4 hb32 1 hpE nearTab (hnearTabs nearTab hmem)
        have hc_nn : (0 : ℝ) ≤ (((List.range envE.cells.length).map fun i =>
            envE.cellP.getD i 0 * (nearTab.certs.getD i ⟨0,0,0,0,0,0,0,0,0,0,0⟩).val).sum : ℚ) := by
          rw [list_sum_range_eq_finset, Rat.cast_sum]
          exact Finset.sum_nonneg fun i hi => by
            rw [Rat.cast_mul]; exact mul_nonneg (env_cellP_nonneg hpE (Finset.mem_range.1 hi))
              (by exact_mod_cast (htab_ok i (Finset.mem_range.1 hi)).1)
        simp only [Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast]
        exact add_nonneg (div_nonneg (add_nonneg hc_nn (by exact_mod_cast hpE.hrestC_nn)) h1tE_pos.le)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hS_pos.le) hbinE_nn)
      · exact hmeanC_mul_nn
    have h2 : (0 : ℝ) ≤ p1Hinge := by
      dsimp only [p1Hinge]; split_ifs with hut
      · simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq] at hut
        have hmem : p1Tab ∈ p1Tabs := by
          rw [show p1Tab = p1Tabs[iv.p1Idx]'hut.2 from List.getD_eq_getElem _ _ hut.2]
          exact List.getElem_mem hut.2
        have ⟨_, _, htab_ok⟩ := checkHingeTable_sound hHD hk4 hb32 0 hpE p1Tab (hp1Tabs p1Tab hmem)
        have hc_nn : (0 : ℝ) ≤ (((List.range envE.cells.length).map fun i =>
            envE.cellP.getD i 0 * (p1Tab.certs.getD i ⟨0,0,0,0,0,0,0,0,0,0,0⟩).val).sum : ℚ) := by
          rw [list_sum_range_eq_finset, Rat.cast_sum]
          exact Finset.sum_nonneg fun i hi => by
            rw [Rat.cast_mul]; exact mul_nonneg (env_cellP_nonneg hpE (Finset.mem_range.1 hi))
              (by exact_mod_cast (htab_ok i (Finset.mem_range.1 hi)).1)
        simp only [Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_mul]
        exact add_nonneg (div_nonneg (add_nonneg hc_nn (by exact_mod_cast hpE.hrestP_nn)) h1tE_pos.le)
          (mul_nonneg hS_pos.le hbinE_nn)
      · exact hmeanP_mul_nn
    simp only [hRat, uHi, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
    exact div_nonneg (add_nonneg (mul_nonneg (div_nonneg (div_nonneg (Nat.cast_nonneg _) hS_pos.le) (by positivity)) h1)
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hS_pos.le) h2)) (by norm_num)
  have htgt_nn : (0 : ℝ) ≤ targetRat := by
    simp only [targetRat, Rat.cast_mul, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
    positivity
  rw [← ENNReal.ofReal_add hloss_nn hexc_nn,
    ← ENNReal.ofReal_add (add_nonneg hloss_nn hexc_nn) hh_nn,
    ← ENNReal.ofReal_add (by linarith) hcov_nn,
    ← ENNReal.ofReal_add (by linarith) hgNew_nn,
    ← ENNReal.ofReal_add (by linarith) hp2_nn,
    ← ENNReal.ofReal_add (by linarith) hnd_nn,
    ← ENNReal.ofReal_add htgt_nn (by exact_mod_cast hdlb0)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hq : ((lossRat - dlbRat + excRat + covRat + hRat + gNewRat + price2Rat + nearDropRat : ℚ) : ℝ) ≤ (targetRat : ℝ) := by
    exact_mod_cast hqQ
  simp only [Rat.cast_add, Rat.cast_sub] at hq; linarith

/-- The `RouteBellman` branch (`iv.useBellman = true`) of `checkInterval_sound`, from the facts its common part
establishes. -/
theorem checkInterval_sound_bellman [Params] (hb0 : 0 < keptHeight topLayer)
    (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees) (hb32 : 2 ^ subtreeHeight < 2 ^ 32)
    (hnb : neighborBound + 1 = 1261) {v : ℕ} (hv : numChains ≤ v) (hvS : v + 1 < 2 ^ digestBits) (hN38 : signatureLimit < 2 ^ 38)
    {envE envD : PoisEnvCert} (hpE : PoisEnvProps envE) (hpD : PoisEnvProps envD)
    {nearTabs p1Tabs : List HingeTableCert} {deltaCands : List DeltaCandCert}
    (hnearTabs : ∀ t ∈ nearTabs, checkHingeTable digestBits totalHeight subtreeHeight forsTrees forsHeight 1 envE t = true)
    (hp1Tabs : ∀ t ∈ p1Tabs, checkHingeTable digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE t = true)
    (hdeltaCands : ∀ dc ∈ deltaCands, checkDeltaCand digestBits totalHeight subtreeHeight forsTrees forsHeight envD dc = true)
    {iv : IntervalCert} (hub : iv.useBellman = true)
    (Q : ℕ) (hQ : Q < 2 ^ 256) (a x : ℕ) (hxLo : iv.xLo ≤ x) (hxHi : x ≤ iv.xHi)
    (adversary : Game.Adversary) (hbound : Game.HasHashQueryBound adversary Q)
    (hown : Game.HasOwnQueryBound adversary a) (hax : a + verifierHashCalls ≤ x)
    {excRat lossRat : ℚ} (hwbar1 : H0.wbarOf x ≤ 1) (hx1 : 1 ≤ x) (hxS : (x : ℝ) < spaceReal)
    (hxHiS : (iv.xHi : ℝ) < spaceReal) (hS_mul_ν : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * ν = 1)
    (h2xHi : 2 * iv.xHi < 2 ^ digestBits) (hbHi0 : 0 ≤ iv.bHi) (hcov0 : 0 ≤ iv.covCap) (hcov1 : iv.covCap ≤ 1)
    (hLmax_le : H0.LmaxOf x ≤ H0.LmaxOf iv.xHi) (hfair_x : FairS (H0.wbarOf x) (x + digestAttemptLimit) (H0.LmaxOf x))
    (hloss_le : 1 - budget 0 x ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (lossRat : ℝ))
    (hexc_le : startVal (H0.wbarOf x) (excFn x) x ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ))
    (h1tE_pos : (0 : ℝ) < 1 - (envE.tail : ℝ)) (hloss_nn : (0 : ℝ) ≤ lossRat) (hexc_nn : (0 : ℝ) ≤ excRat)
    (hxLo2 : 2 ≤ iv.xLo) (hbHi_pos : 0 < iv.bHi) (hrCap0 : 0 ≤ iv.rCap)
    (hokCands : iv.candChoices.length = envD.cells.length ∧
      ((List.range envD.cells.length).all fun i =>
        match iv.candChoices.getD i none with
        | none => true
        | some j =>
            let dc := deltaCands.getD j ⟨0, 0, 0, 0, 0, 0, ⟨0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0,0,0,0⟩⟩
            decide (j < deltaCands.length) && decide (dc.cellIdx = i) && decide (dc.rEff ≤ iv.rCap)) = true) :
    let S : ℚ := (2 : ℚ) ^ digestBits
    let uLo : ℚ := (iv.xLo : ℚ) / S
    let uHi : ℚ := (iv.xHi : ℚ) / S
    let Mscan := scanMb totalHeight subtreeHeight
    let lmaxHi := lmaxB totalHeight subtreeHeight iv.xHi
    let denHi : ℚ := S - ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℚ)
    let lwHi : ℚ := (2 * (Mscan : ℚ) - 1) / ((Mscan : ℚ) * denHi)
    let xlw : ℚ := (iv.xHi : ℚ) * lwHi
    let binE : ℚ := expUp xlw 4 64 / (2 : ℚ) ^ (envE.kMax + 1)
    let binD : ℚ := expUp xlw 4 64 / (2 : ℚ) ^ (envD.kMax + 1)
    let meanP_mul : ℚ := envE.meanPTot / (1 - envE.tail) + S * binE
    let meanC_mul : ℚ := envE.meanCTot / (1 - envE.tail) + (forsTrees : ℚ) * S * binE
    let gNewRat : ℚ := (lwHi / 2) * (meanP_mul + meanC_mul * (if iv.useBellman then iv.bHi / 1261 else 0))
    let price2Rat : ℚ := (uHi * lwHi / 2) * meanP_mul
    let pfLo : ℚ := 1 - 1 / (S - (iv.xHi : ℚ))
    let wMinArg : ℚ := (2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)
    let wMinLo : ℚ := 1 / expUp wMinArg 4 64
    let l0 : ℚ := (signatureLimit : ℚ) / (2 : ℚ) ^ subtreeHeight + ((2 * iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S + uHi
    let targetRat : ℚ := (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (iv.xHi : ℚ))
    let ccArg : ℚ := ((iv.xHi : ℚ) * ((v + 1 : ℕ) : ℚ)) / (S - ((v + 1 : ℕ) : ℚ))
    let ccLo : ℚ := 1 / expUp ccArg 4 64
    let dcap : ℚ := iv.bHi / 1261
    let sCap : ℚ := iv.rCap * iv.bHi
    let useTabs : Bool := decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length)
    let nearTab := nearTabs.getD iv.nearIdx ⟨0, []⟩
    let p1Tab := p1Tabs.getD iv.p1Idx ⟨0, []⟩
    let c0Thr : ℚ := if useTabs then nearTab.thr else 0
    let p1Thr : ℚ := if useTabs then p1Tab.thr else 0
    let nearHinge : ℚ :=
      if useTabs then
        let nearCells := ((List.range envE.cells.length).map fun i =>
          envE.cellP.getD i 0 * (nearTab.certs.getD i ⟨0,0,0,0,0,0,0,0,0,0,0⟩).val).sum
        (nearCells + envE.restC) / (1 - envE.tail) + (forsTrees : ℚ) * S * binE
      else meanC_mul
    let p1Hinge : ℚ :=
      if useTabs then
        let p1Cells := ((List.range envE.cells.length).map fun i =>
          envE.cellP.getD i 0 * (p1Tab.certs.getD i ⟨0,0,0,0,0,0,0,0,0,0,0⟩).val).sum
        (p1Cells + envE.restP) / (1 - envE.tail) + S * binE
      else meanP_mul
    let hRat : ℚ := ((uHi / (2 ^ forsHeight : ℚ)) * nearHinge + uHi * p1Hinge) / 2
    let covRat : ℚ := (iv.covCap / 2) * (uHi * meanP_mul)
    let dlbPois : ℚ := ((List.range envD.cells.length).map fun i =>
      match iv.candChoices.getD i none with
      | none => 0
      | some j =>
          let dc := deltaCands.getD j ⟨0, 0, 0, 0, 0, 0, ⟨0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0,0,0,0⟩⟩
          let arg := ((iv.xHi - 1 : ℕ) : ℚ) / S * (dc.rEff / dc.m0)
          let expF := 1 - 1 / expLow arg iv.jDel 64
          envD.cellPLo.getD i 0 * iv.bHi * dc.mNet * expF).sum
    let dcapRatHi : ℚ := if dcap / (2 * uLo) ≤ sCap / 2 then dcap / (2 * uLo) else sCap / 2
    let dlbPosRat : ℚ := (((iv.xLo - 1 : ℕ) : ℚ) / (iv.xLo : ℚ)) * (dlbPois / (2 * (((iv.xHi - 1 : ℕ) : ℚ) / S)))
    let dlbRat : ℚ :=
      if iv.useMulDelta then dlbPosRat / (1 - envD.tail) - dcapRatHi * (envD.tail / (1 - envD.tail) + binD)
      else dlbPosRat - dcapRatHi * (envD.tail + binD)
    let nearDropRat : ℚ := ((2 : ℚ) ^ 32 / S) * (sCap + 3 * dcap) / 2
    landing * H0.wbarOf x ≤ ENNReal.ofReal (lwHi : ℝ) → (0 : ℝ) < S → ν = ENNReal.ofReal (1 / (S : ℝ)) →
    2 * (x : ℝ≥0∞) * ν = ENNReal.ofReal (2 * (x : ℝ) / (S : ℝ)) → (0 : ℝ) ≤ lwHi →
    (x : ℝ) * (landing * H0.wbarOf x).toReal ≤ (xlw : ℝ) → (0 : ℚ) ≤ xlw → (0 : ℝ) ≤ binE →
    ((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) price x ≤ ENNReal.ofReal (meanP_mul : ℝ) →
    ((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) priceNear x ≤ ENNReal.ofReal (meanC_mul : ℝ) →
    (0 : ℝ) ≤ meanP_mul → (0 : ℝ) ≤ meanC_mul → xlw < 16 → wMinArg < 16 →
    (iv.bHi ≤ (1 - 1 / S) * (1 - uHi) * (1 - uHi) ∨ ((iv.xHi : ℚ) / (S - 1) < 16 ∧
      iv.bHi * expUp ((iv.xHi : ℚ) / (S - 1)) 10 64 ≤ (1 - 1 / S) * (1 - uHi))) →
    ccArg < 16 → sCap + 3 * dcap ≤ (1 / 2 : ℚ) * (1 - 1 / S) * pfLo * iv.bHi →
    sCap + 3 * dcap ≤ pfLo * ccLo * iv.bHi → iv.covCap + sCap + 2 * dcap ≤ wMinLo * pfLo * iv.bHi →
    l0 + uHi / (2 ^ forsHeight : ℚ) * c0Thr ≤ iv.covCap →
    iv.covCap + sCap + 2 * dcap + wMinLo * pfLo * (uHi * p1Thr) ≤ wMinLo * pfLo → 0 ≤ dlbRat →
    lossRat - dlbRat + excRat + covRat + hRat + gNewRat + price2Rat + nearDropRat ≤ targetRat →
    Game.forgeAdvantage adversary ≤
      ((x + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (digestBits - 1) : ℕ) : ℝ≥0∞) +
        2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  intro S uLo uHi Mscan lmaxHi denHi lwHi xlw binE binD meanP_mul meanC_mul gNewRat price2Rat pfLo wMinArg wMinLo l0
    targetRat ccArg ccLo dcap sCap useTabs nearTab p1Tab c0Thr p1Thr nearHinge p1Hinge hRat covRat dlbPois dcapRatHi
    dlbPosRat dlbRat nearDropRat hlw_le hS_pos hνR h2xν_eq hlw_nn hxlw_le hxlw_nn hbinE_nn
    hP_start hC_start hmeanP_mul_nn hmeanC_mul_nn hxlw16 hwMin16 hbHiChk hccArg16 hbpA hbpB hhBgap hhCov' hhPgap'
    hdlb0 hqQ
  set B_min : ℝ≥0∞ := ENNReal.ofReal (iv.bHi : ℝ)
  set s_cap : ℝ≥0∞ := ENNReal.ofReal (sCap : ℝ)
  set covCapE : ℝ≥0∞ := ENNReal.ofReal (iv.covCap : ℝ)
  have hB_le_hi : B_min ≤ (1 - ν) * budget 0 iv.xHi := by
    have h1ν : 1 - ν = ENNReal.ofReal (1 - 1 / (S : ℝ)) := by
      rw [hνR, ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
    have h1S_pos : (0 : ℝ) < 1 - 1 / (S : ℝ) := by
      have : (1 : ℝ) < S := by unfold S; rw [digestBits_eq]; norm_num
      rw [sub_pos, div_lt_one hS_pos]; exact this
    have hb_div : ENNReal.ofReal ((iv.bHi / (1 - 1 / S) : ℚ) : ℝ) ≤ budget 0 iv.xHi := by
      have h1S_posQ : (0 : ℚ) < 1 - 1 / S := by exact_mod_cast h1S_pos
      rcases hbHiChk with hber | ⟨harg, hexp⟩
      · refine budget_zero_ge_bernoulli hxHiS ?_
        rw [div_le_iff₀ h1S_posQ]
        linarith only [hber]
      · refine budget_zero_ge_expUp hxHiS (div_nonneg hbHi0 h1S_posQ.le) harg ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ h1S_posQ]
        linarith only [hexp]
    calc B_min = ENNReal.ofReal (1 - 1 / (S : ℝ)) * ENNReal.ofReal ((iv.bHi / (1 - 1 / S) : ℚ) : ℝ) := by
          dsimp only [B_min]; rw [← ENNReal.ofReal_mul h1S_pos.le]; congr 1
          simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_one]
          exact (mul_div_cancel₀ _ h1S_pos.ne').symm
      _ ≤ (1 - ν) * budget 0 iv.xHi := by rw [h1ν]; exact mul_le_mul_right hb_div _
  have hB_le : B_min ≤ (1 - ν) * budget 0 x :=
    hB_le_hi.trans (mul_le_mul_right (budget_zero_anti hxHi hxHiS) _)
  have hB_le_bud : B_min ≤ budget 0 x := hB_le.trans (mul_le_of_le_one_left' tsub_le_self)
  have hdeltaCap_eq : deltaCap B_min = ENNReal.ofReal (dcap : ℝ) := by
    unfold deltaCap; rw [hnb]
    simp only [B_min, dcap, Rat.cast_div, Rat.cast_ofNat]
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1261)]
    congr 1; norm_num
  -- Lower bounds on `probeFactor x`, `wMinOf x`, `ccStep ^ x`
  have hpf_ge : ENNReal.ofReal (pfLo : ℝ) ≤ probeFactor x := by
    unfold probeFactor; refine ENNReal.ofReal_le_ofReal ?_
    have hxle : (x : ℝ) ≤ iv.xHi := by exact_mod_cast hxHi
    have hsp_eq : spaceReal = (S : ℝ) := by unfold spaceReal S; push_cast; rfl
    have hden_pos : (0 : ℝ) < (S : ℝ) - (iv.xHi : ℝ) := by rw [← hsp_eq]; linarith only [hxHiS]
    simp only [pfLo, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, hsp_eq]
    exact sub_le_sub_left (one_div_le_one_div_of_le hden_pos (by linarith only [hxle])) 1
  have hpf_nn : (0 : ℝ) ≤ pfLo := by
    have h1 : (1 : ℝ) ≤ (S : ℝ) - (iv.xHi : ℝ) := by
      have : iv.xHi + 1 ≤ 2 ^ digestBits := by omega
      have hR : ((iv.xHi + 1 : ℕ) : ℝ) ≤ (S : ℝ) := by unfold S; exact_mod_cast this
      push_cast at hR; linarith only [hR]
    simp only [pfLo, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
    rw [sub_nonneg, div_le_one (by linarith only [h1])]; exact h1
  have hwMin_ge : ENNReal.ofReal (wMinLo : ℝ) ≤ wMinOf x :=
    checkInterval_wMin_ge hxHi hxS h2xHi hwMin16 hpf_ge hpf_nn
  have hcc_ge : ENNReal.ofReal (ccLo : ℝ) ≤ ccStep ^ x := checkInterval_cc_ge hv hvS hxHi hS_pos hνR hccArg16
  -- Verify `BellmanParams x s_cap B_min`
  have hsCap_nn : (0 : ℝ) ≤ sCap := by
    simp only [sCap, Rat.cast_mul]; exact mul_nonneg (by exact_mod_cast hrCap0) (by exact_mod_cast hbHi0)
  have hdcap_nn : (0 : ℝ) ≤ dcap := by
    simp only [dcap, Rat.cast_div, Rat.cast_ofNat]; exact div_nonneg (by exact_mod_cast hbHi0) (by norm_num)
  have hwMin_nn : (0 : ℝ) ≤ wMinLo := by
    simp only [wMinLo, Rat.cast_div, Rat.cast_one]
    have hden1 : (1 : ℝ) < (S : ℝ) - (iv.xHi : ℝ) := by
      have : iv.xHi + 2 ≤ 2 ^ digestBits := by rw [digestBits_eq] at h2xHi ⊢; omega
      have hR : ((iv.xHi + 2 : ℕ) : ℝ) ≤ (S : ℝ) := by unfold S; exact_mod_cast this
      push_cast at hR; linarith only [hR]
    have hwArg_nn : (0 : ℚ) ≤ wMinArg := div_nonneg (by positivity) (by exact_mod_cast (by linarith only [hden1] : (0 : ℝ) ≤ (S : ℝ) - (iv.xHi : ℝ) - 1))
    exact div_nonneg zero_le_one ((Real.exp_pos _).le.trans (exp_le_expUp wMinArg 4 64 hwArg_nn (by norm_num at hwMin16 ⊢; exact hwMin16)))
  have hccLo_nn : (0 : ℝ) ≤ ccLo := by
    simp only [ccLo, Rat.cast_div, Rat.cast_one]
    have hv_ltS : ((v + 1 : ℕ) : ℝ) < (S : ℝ) := by unfold S; exact_mod_cast hvS
    have hccArg_nn : (0 : ℚ) ≤ ccArg := div_nonneg (by positivity) (by exact_mod_cast (by linarith only [hv_ltS] : (0 : ℝ) ≤ (S : ℝ) - ((v + 1 : ℕ) : ℝ)))
    exact div_nonneg zero_le_one ((Real.exp_pos _).le.trans (exp_le_expUp ccArg 4 64 hccArg_nn (by norm_num at hccArg16 ⊢; exact hccArg16)))
  have hbp : BellmanParams x s_cap B_min := {
    hx := by unfold spaceReal; exact_mod_cast (by omega : 2 * x < 2 ^ digestBits),
    hBmin := hB_le,
    hsCap_isA := by
      rw [hdeltaCap_eq]
      have h1ν : 1 - ν = ENNReal.ofReal (1 - 1 / (S : ℝ)) := by
        rw [hνR, ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
      have h1S_nn : (0 : ℝ) ≤ 1 - 1 / (S : ℝ) := by
        have : (1 : ℝ) ≤ S := by unfold S; rw [digestBits_eq]; norm_num
        rw [sub_nonneg, div_le_one hS_pos]; exact this
      calc s_cap + 3 * ENNReal.ofReal (dcap : ℝ)
          = ENNReal.ofReal ((sCap + 3 * dcap : ℚ) : ℝ) := by
            rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add hsCap_nn (by positivity)]
            congr 1; simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
        _ ≤ ENNReal.ofReal (((1 / 2 : ℚ) * (1 - 1 / S) * pfLo * iv.bHi : ℚ) : ℝ) :=
            ENNReal.ofReal_le_ofReal (by exact_mod_cast hbpA)
        _ = (2 : ℝ≥0∞)⁻¹ * (1 - ν) * ENNReal.ofReal (pfLo : ℝ) * B_min := by
            rw [h1ν, show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) by rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
              ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) h1S_nn),
              ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) h1S_nn) hpf_nn)]
            congr 1; simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
        _ ≤ (2 : ℝ≥0∞)⁻¹ * (1 - ν) * probeFactor x * B_min := by gcongr,
    hsCap_isB := by
      rw [hdeltaCap_eq]
      calc s_cap + 3 * ENNReal.ofReal (dcap : ℝ)
          = ENNReal.ofReal ((sCap + 3 * dcap : ℚ) : ℝ) := by
            rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add hsCap_nn (by positivity)]
            congr 1; simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
        _ ≤ ENNReal.ofReal ((pfLo * ccLo * iv.bHi : ℚ) : ℝ) := ENNReal.ofReal_le_ofReal (by exact_mod_cast hbpB)
        _ = ENNReal.ofReal (pfLo : ℝ) * ENNReal.ofReal (ccLo : ℝ) * B_min := by
            rw [← ENNReal.ofReal_mul hpf_nn, ← ENNReal.ofReal_mul (mul_nonneg hpf_nn hccLo_nn)]
            congr 1; simp only [Rat.cast_mul]
        _ ≤ probeFactor x * ccStep ^ x * B_min := by gcongr
  }
  have hcov_le1 : covCapE ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hcov1)
  -- Term A: `bellmanDelta` lower bound via `Dcap = min (deltaCap B_min) (x * (s_cap * ν))`!
  set Dcap : ℝ≥0∞ := min (deltaCap B_min) ((x : ℝ≥0∞) * (s_cap * ν))
  have hDcap_le : ∀ d, bellmanDelta s_cap B_min x (price d) (priceNear d) ≤ Dcap := fun d =>
    le_min (bellmanDelta_le_deltaCap s_cap B_min _ _ x) (bellmanDelta_le_mul_sCap s_cap B_min _ _ x)
  have hDcap_nt : Dcap ≠ ⊤ := ne_top_of_le_ne_top (by rw [hdeltaCap_eq]; exact ENNReal.ofReal_ne_top) (min_le_left _ _)
  have hDcap_rat : Dcap ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dcapRatHi : ℝ) := by
    have hdcapRat_nn : (0 : ℝ) ≤ dcapRatHi := by
      dsimp only [dcapRatHi]; split_ifs
      · rw [Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]; exact div_nonneg hdcap_nn (by unfold uLo S; positivity)
      · rw [Rat.cast_div, Rat.cast_ofNat]; exact div_nonneg hsCap_nn (by norm_num)
    dsimp only [dcapRatHi]; split_ifs with hle
    · refine (min_le_left _ _).trans ?_
      rw [hdeltaCap_eq, h2xν_eq, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hxLo_pos : (0 : ℝ) < iv.xLo := by exact_mod_cast (by omega : 0 < iv.xLo)
      have h1 : (2 * (x : ℝ) / (S : ℝ)) * ((dcap : ℝ) / (2 * ((iv.xLo : ℝ) / (S : ℝ)))) =
          ((x : ℝ) / (iv.xLo : ℝ)) * (dcap : ℝ) := by field_simp [hS_pos.ne', hxLo_pos.ne']
      have hx1 : (1 : ℝ) ≤ (x : ℝ) / (iv.xLo : ℝ) := (one_le_div hxLo_pos).2 (by exact_mod_cast hxLo)
      simp only [uLo, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
      rw [h1]; exact le_mul_of_one_le_left hdcap_nn hx1
    · refine (min_le_right _ _).trans ?_
      rw [show (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal ((sCap / 2 : ℚ) : ℝ) = (x : ℝ≥0∞) * (s_cap * ν) by
        rw [mul_assoc (2 : ℝ≥0∞), mul_comm (2 : ℝ≥0∞), mul_assoc ((x : ℝ≥0∞) * ν),
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        have : (2 : ℝ) * ((sCap / 2 : ℚ) : ℝ) = (sCap : ℝ) := by simp only [Rat.cast_div, Rat.cast_ofNat]; ring
        rw [this]; ring]
  -- Lower bound `poisIID (envMu envD) (avgK (bellmanDelta ...)) 0 ≥ (2 * x * ν) * ofReal dlbPosRat`
  have hpoisDelta_ge : (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbPosRat : ℝ) ≤
      poisIID (envMu envD) (avgK fun d => bellmanDelta s_cap B_min x (price d) (priceNear d)) 0 :=
    checkInterval_poisDelta_ge hHD hk4 hb32 hnb hpD hdeltaCands hxLo hxHi hxLo2 hx1 hxS hbHi0 hS_pos hνR h2xν_eq
      hB_le_bud hokCands
  -- Combine `bellmanUFn` + `Dcap`!
  have hμD_pos : (0 : ℝ≥0) < envMu envD := by
    change (0 : ℝ) < (envMu envD : ℝ); rw [hpD.hμ_eq]; exact_mod_cast hpD.hμ_pos
  have htD1 : ENNReal.ofReal (envD.tail : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by exact_mod_cast hpD.htail_lt1)
  have h1tD_pos : (0 : ℝ) < 1 - (envD.tail : ℝ) := by
    have hlt1 : (envD.tail : ℝ) < 1 := by exact_mod_cast hpD.htail_lt1
    linarith only [hlt1]
  have hbinD_le : ENNReal.ofReal (Real.exp ((x : ℝ) * (landing * H0.wbarOf x).toReal) / 2 ^ (envD.kMax + 1)) ≤
      ENNReal.ofReal (binD : ℝ) := by
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [binD, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right
      ((Real.exp_le_exp.2 hxlw_le).trans (exp_le_expUp xlw 4 64 hxlw_nn (by norm_num at hxlw16 ⊢; exact hxlw16))) (by positivity)
  have hbinD_nn : (0 : ℝ) ≤ binD := by
    simp only [binD, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_nonneg ((Real.exp_pos _).le.trans (exp_le_expUp xlw 4 64 hxlw_nn (by norm_num at hxlw16 ⊢; exact hxlw16))) (by positivity)
  have hdcap_sub_mono : Monotone' (fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) :=
    fun d₁ d₂ hle => tsub_le_tsub_left (bellmanDelta_anti s_cap B_min x (price_mono d₁ d₂ hle) (priceNear_mono hle)) Dcap
  have hpois_sub : poisIID (envMu envD) (avgK fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) 0 +
      poisIID (envMu envD) (avgK fun d => bellmanDelta s_cap B_min x (price d) (priceNear d)) 0 = Dcap := by
    have hsum_fun : (fun d => (Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) +
        bellmanDelta s_cap B_min x (price d) (priceNear d)) = fun _ => Dcap :=
      funext fun d => tsub_add_cancel_of_le (hDcap_le d)
    have havg_add : ∀ k, avgK (fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) k +
        avgK (fun d => bellmanDelta s_cap B_min x (price d) (priceNear d)) k = Dcap := fun k => by
      have h1 : avgK (fun d => (Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) +
          bellmanDelta s_cap B_min x (price d) (priceNear d)) k =
        avgK (fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) k +
          avgK (fun d => bellmanDelta s_cap B_min x (price d) (priceNear d)) k := by
        unfold avgK; exact avgMs_add _ _ _
      rw [← h1, hsum_fun]; unfold avgK; exact avgMs_const Dcap _
    -- `poisIID` is additive and preserves constants!
    rw [← poisIID_add]
    have hconst : (fun k => avgK (fun d => Dcap - bellmanDelta s_cap B_min x (price d) (priceNear d)) k +
        avgK (fun d => bellmanDelta s_cap B_min x (price d) (priceNear d)) k) = fun _ => Dcap := funext havg_add
    rw [hconst, poisIID_const]
  have hstartBellman_add : startVal (H0.wbarOf x) (bellmanUFn s_cap B_min x) x +
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ) ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (lossRat : ℝ) +
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ) :=
    checkInterval_startBellman_add (iv := iv) hpD hxS hwbar1 hDcap_le hDcap_nt hdcap_nn hsCap_nn h1tD_pos hbinD_nn
      hbinD_le hμD_pos htD1 hdcap_sub_mono hpoisDelta_ge hpois_sub hloss_le hexc_le hDcap_rat hdlb0
  -- Term B: `hExtraRate` bound (`hRat`)
  have hh_le : (x : ℝ≥0∞) * (ν * startVal (H0.wbarOf x) (hExtraRate x (H0.LmaxOf x) s_cap B_min covCapE) x) ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (hRat : ℝ) :=
    checkInterval_hh_le hHD hk4 hb32 hpE hnearTabs hp1Tabs hxHi hxS h2xHi hwbar1 hxlw_le hxlw16 hcov0 hLmax_le
      hS_mul_ν hP_start hC_start hmeanP_mul_nn hmeanC_mul_nn h1tE_pos hS_pos hνR hbinE_nn hwMin16 hpf_nn hwMin_nn
      hpf_ge hwMin_ge hB_le_bud hsCap_nn hdcap_nn hdeltaCap_eq hhBgap hhCov' hhPgap'
  -- Term C: `covFn x` bound (`covRat`)
  have hcov_le : (x : ℝ≥0∞) * (ν * covCapE * startVal (H0.wbarOf x) (covFn x) x) ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (covRat : ℝ) := by
    have hstart_cov : startVal (H0.wbarOf x) (covFn x) x ≤ ENNReal.ofReal ((uHi * meanP_mul : ℚ) : ℝ) := by
      calc startVal (H0.wbarOf x) (covFn x) x
          ≤ startVal (H0.wbarOf x) (fun d => (x : ℝ≥0∞) * price d) x :=
            startVal_mono _ (fun d => one_sub_pow_le_mul (price d) x) x
        _ = ((x : ℝ≥0∞) * ν) * (((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) price x) := by
            rw [startVal_const_mul]
            calc (x : ℝ≥0∞) * startVal (H0.wbarOf x) price x
                = (x : ℝ≥0∞) * ((ν * ((2 ^ digestBits : ℕ) : ℝ≥0∞)) * startVal (H0.wbarOf x) price x) := by
                  rw [mul_comm ν, hS_mul_ν, one_mul]
              _ = _ := by ring
        _ ≤ ENNReal.ofReal (uHi : ℝ) * ENNReal.ofReal (meanP_mul : ℝ) := by
            refine mul_le_mul' ?_ hP_start
            rw [hνR, ← ENNReal.ofReal_natCast x, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [mul_one_div]; simp only [uHi, Rat.cast_div, Rat.cast_natCast]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hxHi) hS_pos.le
        _ = ENNReal.ofReal ((uHi * meanP_mul : ℚ) : ℝ) := by
            rw [Rat.cast_mul, ENNReal.ofReal_mul (by simp only [uHi, Rat.cast_div, Rat.cast_natCast]; exact div_nonneg (Nat.cast_nonneg _) hS_pos.le)]
    calc (x : ℝ≥0∞) * (ν * covCapE * startVal (H0.wbarOf x) (covFn x) x)
        = ((x : ℝ≥0∞) * ν) * (covCapE * startVal (H0.wbarOf x) (covFn x) x) := by ring
      _ ≤ ((x : ℝ≥0∞) * ν) * (ENNReal.ofReal (iv.covCap : ℝ) * ENNReal.ofReal ((uHi * meanP_mul : ℚ) : ℝ)) :=
          mul_le_mul_right (mul_le_mul_right hstart_cov _) _
      _ = (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (covRat : ℝ) := by
          rw [← ENNReal.ofReal_mul (by exact_mod_cast hcov0), mul_assoc (2 : ℝ≥0∞), mul_comm (2 : ℝ≥0∞),
            mul_assoc ((x : ℝ≥0∞) * ν)]
          congr 1; rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; simp only [covRat, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]; ring
  -- Term D: `gNew B_min` bound (`gNewRat`)
  have hgNew_le : (x : ℝ≥0∞) * (landing * H0.wbarOf x * startVal (H0.wbarOf x) (gNew B_min) x) ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (gNewRat : ℝ) := by
    have hg_start : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) (gNew B_min) x ≤
        ENNReal.ofReal ((meanP_mul + meanC_mul * (iv.bHi / 1261) : ℚ) : ℝ) := by
      have hfun : gNew B_min = fun d => price d + deltaCap B_min * priceNear d := funext fun d => by unfold gNew; ring
      rw [hfun, startVal_add, startVal_const_mul, mul_add, hdeltaCap_eq]
      calc ((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) price x +
            ((2 ^ digestBits : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (dcap : ℝ) * startVal (H0.wbarOf x) priceNear x)
          = ((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) price x +
            ENNReal.ofReal (dcap : ℝ) * (((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) priceNear x) := by ring
        _ ≤ ENNReal.ofReal (meanP_mul : ℝ) + ENNReal.ofReal (dcap : ℝ) * ENNReal.ofReal (meanC_mul : ℝ) :=
            add_le_add hP_start (mul_le_mul_right hC_start _)
        _ = ENNReal.ofReal ((meanP_mul + meanC_mul * (iv.bHi / 1261) : ℚ) : ℝ) := by
            rw [← ENNReal.ofReal_mul hdcap_nn, ← ENNReal.ofReal_add hmeanP_mul_nn (mul_nonneg hdcap_nn hmeanC_mul_nn)]
            congr 1; simp only [dcap, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]; ring
    calc (x : ℝ≥0∞) * (landing * H0.wbarOf x * startVal (H0.wbarOf x) (gNew B_min) x)
        = ((x : ℝ≥0∞) * ν) * ((landing * H0.wbarOf x) * (((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) (gNew B_min) x)) := by
          calc _ = (x : ℝ≥0∞) * (landing * H0.wbarOf x * ((ν * ((2 ^ digestBits : ℕ) : ℝ≥0∞)) * startVal (H0.wbarOf x) (gNew B_min) x)) := by
                rw [mul_comm ν, hS_mul_ν, one_mul]
            _ = _ := by ring
      _ ≤ ((x : ℝ≥0∞) * ν) * (ENNReal.ofReal (lwHi : ℝ) * ENNReal.ofReal ((meanP_mul + meanC_mul * (iv.bHi / 1261) : ℚ) : ℝ)) :=
          mul_le_mul_right (mul_le_mul' hlw_le hg_start) _
      _ = (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (gNewRat : ℝ) := by
          rw [← ENNReal.ofReal_mul hlw_nn, mul_assoc (2 : ℝ≥0∞), mul_comm (2 : ℝ≥0∞), mul_assoc ((x : ℝ≥0∞) * ν)]
          congr 1; rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; simp only [gNewRat, hub, ↓reduceIte, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]; ring
  -- Term E: `x * x * ν * landing * wbar * price` bound (`price2Rat`)
  have hprice2_le : (x : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * H0.wbarOf x * startVal (H0.wbarOf x) price x) ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (price2Rat : ℝ) := by
    have hxν_le : (x : ℝ≥0∞) * ν ≤ ENNReal.ofReal (uHi : ℝ) := by
      rw [hνR, ← ENNReal.ofReal_natCast x, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_one_div]; simp only [uHi, Rat.cast_div, Rat.cast_natCast]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hxHi) hS_pos.le
    calc (x : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * H0.wbarOf x * startVal (H0.wbarOf x) price x)
        = ((x : ℝ≥0∞) * ν) * (((x : ℝ≥0∞) * ν) * (landing * H0.wbarOf x) *
            (((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) price x)) := by
          calc _ = (x : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * H0.wbarOf x *
                ((ν * ((2 ^ digestBits : ℕ) : ℝ≥0∞)) * startVal (H0.wbarOf x) price x)) := by
                rw [mul_comm ν, hS_mul_ν, one_mul]
            _ = _ := by ring
      _ ≤ ((x : ℝ≥0∞) * ν) * (ENNReal.ofReal (uHi : ℝ) * ENNReal.ofReal (lwHi : ℝ) * ENNReal.ofReal (meanP_mul : ℝ)) :=
          mul_le_mul_right (mul_le_mul' (mul_le_mul' hxν_le hlw_le) hP_start) _
      _ = (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (price2Rat : ℝ) := by
          have huHi_nn : (0 : ℝ) ≤ uHi := by simp only [uHi, Rat.cast_div, Rat.cast_natCast]; exact div_nonneg (Nat.cast_nonneg _) hS_pos.le
          rw [← ENNReal.ofReal_mul huHi_nn, ← ENNReal.ofReal_mul (mul_nonneg huHi_nn hlw_nn),
            mul_assoc (2 : ℝ≥0∞), mul_comm (2 : ℝ≥0∞), mul_assoc ((x : ℝ≥0∞) * ν)]
          congr 1; rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; simp only [price2Rat, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]; ring
  -- Term F: `cNearDrop` bound (`nearDropRat`)
  have hnearDrop_le : (x : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) ≤
      (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (nearDropRat : ℝ) := by
    have hcnd : cNearDrop = ENNReal.ofReal ((2 : ℝ) ^ 32 / (S : ℝ)) := by
      unfold cNearDrop digestAttemptLimit
      rw [hνR, two_pow_eq_ofReal 32, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [hcnd, hdeltaCap_eq]
    refine le_of_eq ?_
    calc (x : ℝ≥0∞) * (ENNReal.ofReal ((2 : ℝ) ^ 32 / (S : ℝ)) * (s_cap + 3 * ENNReal.ofReal (dcap : ℝ)) * ν)
        = ((x : ℝ≥0∞) * ν) * (ENNReal.ofReal ((2 : ℝ) ^ 32 / (S : ℝ)) * ENNReal.ofReal ((sCap + 3 * dcap : ℚ) : ℝ)) := by
          rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add hsCap_nn (by positivity),
            show (sCap : ℝ) + 3 * (dcap : ℝ) = ((sCap + 3 * dcap : ℚ) : ℝ) by simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]]
          ring
      _ = (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (nearDropRat : ℝ) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc (2 : ℝ≥0∞), mul_comm (2 : ℝ≥0∞), mul_assoc ((x : ℝ≥0∞) * ν)]
          congr 1; rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; simp only [nearDropRat, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_pow, Rat.cast_ofNat]; ring
  -- Combine ALL terms in `small_seedFree_boundBellman` and invoke `cHit_slack_absorb`!
  have hfail_coef : ((x + signatureLimit : ℕ) : ℝ≥0∞) + (x : ℝ≥0∞) * (ν * failCoefU x) +
      ((x : ℝ≥0∞) * ν) * (signatureLimit : ℝ≥0∞) ≤ ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) :=
    checkInterval_fail_coef (by omega)
  set RHS : ℝ≥0∞ := (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (targetRat : ℝ) +
    lam (H0.LmaxOf x) 0 x + (x : ℝ≥0∞) * ν * ν + ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) * expectedFail
  have hc_pos : cHit ≠ 0 := by
    unfold cHit digestAttemptLimit
    rw [GraphView.card_randomness, digestBits_eq, two_pow_eq_ofReal 32, two_pow_eq_ofReal 144,
      ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
    exact (ENNReal.ofReal_pos.2 (by
      have hpow : (2 : ℝ) ^ 144 = (2 : ℝ) ^ 32 * (2 : ℝ) ^ 112 := by rw [← pow_add]
      have : (2 : ℝ) ^ 32 / (2 : ℝ) ^ 144 = 1 / (2 : ℝ) ^ 112 := by
        rw [hpow]; field_simp [(by positivity : (2 : ℝ) ^ 32 ≠ 0), (by positivity : (2 : ℝ) ^ 112 ≠ 0)]
      rw [this]; norm_num)).ne'
  have hc_nt : cHit ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top cHit_le_one
  have hstep_seed : ∀ gs : Absorb.STab,
      Pr{let r ← seedFreeExperiment (Internalize.internalize (Memo.memoAdv (Absorb.absorb gs adversary))) Q}[Win r] ≤ RHS / cHit := by
    intro gs
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc_pos) (Or.inl hc_nt), mul_comm]
    have hbell := small_seedFree_boundBellman hb0 (Memo.memoAdv (Absorb.absorb gs adversary))
      (Memo.memoAdv_noRepeat _) Q hQ a x (ownBound_memo_absorb gs adversary a hown) hax
      (H0.wbarOf x) (H0.LmaxOf x) s_cap B_min covCapE hfair_x hbp hcov_le1
    refine hbell.trans ?_
    -- Cancel `(2 * x * ν) * ofReal dlbRat` after adding it to both sides!
    have hfin_dlb : (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ) ≠ ⊤ :=
      ENNReal.mul_ne_top (by rw [h2xν_eq]; exact ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
    rw [← ENNReal.add_le_add_iff_right hfin_dlb]
    have hrat_sum : ENNReal.ofReal (lossRat : ℝ) + ENNReal.ofReal (excRat : ℝ) + ENNReal.ofReal (hRat : ℝ) +
        ENNReal.ofReal (covRat : ℝ) + ENNReal.ofReal (gNewRat : ℝ) + ENNReal.ofReal (price2Rat : ℝ) +
        ENNReal.ofReal (nearDropRat : ℝ) ≤
        ENNReal.ofReal (targetRat : ℝ) + ENNReal.ofReal (dlbRat : ℝ) :=
      checkInterval_rat_sum (xlw := xlw) (dlbRat := dlbRat) hHD hk4 hb32 hpE hnearTabs hp1Tabs hub hcov0 hbHi0
        hlw_nn hmeanP_mul_nn hmeanC_mul_nn h1tE_pos hloss_nn hexc_nn hdlb0 hS_pos hbinE_nn hsCap_nn hdcap_nn hqQ
    calc _ = (startVal (H0.wbarOf x) (bellmanUFn s_cap B_min x) x + (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ)) +
          (x : ℝ≥0∞) * (ν * startVal (H0.wbarOf x) (hExtraRate x (H0.LmaxOf x) s_cap B_min covCapE) x) +
          (x : ℝ≥0∞) * (ν * covCapE * startVal (H0.wbarOf x) (covFn x) x) +
          (x : ℝ≥0∞) * (landing * H0.wbarOf x * startVal (H0.wbarOf x) (gNew B_min) x) +
          (x : ℝ≥0∞) * ((x : ℝ≥0∞) * ν * landing * H0.wbarOf x * startVal (H0.wbarOf x) price x) +
          (x : ℝ≥0∞) * (cNearDrop * (s_cap + 3 * deltaCap B_min) * ν) +
          lam (H0.LmaxOf x) 0 x + (x : ℝ≥0∞) * ν * ν +
          (((x + signatureLimit : ℕ) : ℝ≥0∞) + (x : ℝ≥0∞) * (ν * failCoefU x) +
            ((x : ℝ≥0∞) * ν) * (signatureLimit : ℝ≥0∞)) * expectedFail := by ring
      _ ≤ ((2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (lossRat : ℝ) + (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ)) +
          (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (hRat : ℝ) +
          (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (covRat : ℝ) +
          (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (gNewRat : ℝ) +
          (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (price2Rat : ℝ) +
          (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (nearDropRat : ℝ) +
          lam (H0.LmaxOf x) 0 x + (x : ℝ≥0∞) * ν * ν + ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) * expectedFail :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          hstartBellman_add hh_le) hcov_le) hgNew_le) hprice2_le) hnearDrop_le) le_rfl) le_rfl)
          (mul_le_mul_left hfail_coef _)
      _ = (2 * (x : ℝ≥0∞) * ν) * (ENNReal.ofReal (lossRat : ℝ) + ENNReal.ofReal (excRat : ℝ) +
            ENNReal.ofReal (hRat : ℝ) + ENNReal.ofReal (covRat : ℝ) + ENNReal.ofReal (gNewRat : ℝ) +
            ENNReal.ofReal (price2Rat : ℝ) + ENNReal.ofReal (nearDropRat : ℝ)) +
          lam (H0.LmaxOf x) 0 x + (x : ℝ≥0∞) * ν * ν + ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) * expectedFail := by ring
      _ ≤ (2 * (x : ℝ≥0∞) * ν) * (ENNReal.ofReal (targetRat : ℝ) + ENNReal.ofReal (dlbRat : ℝ)) +
          lam (H0.LmaxOf x) 0 x + (x : ℝ≥0∞) * ν * ν + ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) * expectedFail :=
        add_le_add (add_le_add (add_le_add (mul_le_mul_right hrat_sum _) le_rfl) le_rfl) le_rfl
      _ = RHS + (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (dlbRat : ℝ) := by simp only [RHS]; ring
  exact (Det.forgeAdvantage_le_seedFree adversary Q hbound (RHS / cHit) hstep_seed).trans
    (cHit_slack_absorb hx1 hxHi h2xHi hN38 (RHS / cHit) (le_of_eq (ENNReal.mul_div_cancel hc_pos hc_nt)))

set_option maxHeartbeats 1200000 in
/-- Soundness of one interval certificate `iv` for any `x ∈ [iv.xLo, iv.xHi]`. -/
theorem checkInterval_sound [Params] (hb0 : 0 < keptHeight topLayer)
    (hHD : totalHeight ≤ digestBits) (hk4 : 4 ≤ forsTrees) (hb32 : 2 ^ subtreeHeight < 2 ^ 32)
    (hnb : neighborBound + 1 = 1261) {v : ℕ} (hv : numChains ≤ v) (hvS : v + 1 < 2 ^ digestBits) (hN38 : signatureLimit < 2 ^ 38)
    {envE envD : PoisEnvCert} (hpE : PoisEnvProps envE) (hpD : PoisEnvProps envD)
    {excTabs nearTabs p1Tabs : List HingeTableCert} {deltaCands : List DeltaCandCert}
    (hexcTabs : ∀ t ∈ excTabs, checkHingeTable digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE t = true)
    (hnearTabs : ∀ t ∈ nearTabs, checkHingeTable digestBits totalHeight subtreeHeight forsTrees forsHeight 1 envE t = true)
    (hp1Tabs : ∀ t ∈ p1Tabs, checkHingeTable digestBits totalHeight subtreeHeight forsTrees forsHeight 0 envE t = true)
    (hdeltaCands : ∀ dc ∈ deltaCands, checkDeltaCand digestBits totalHeight subtreeHeight forsTrees forsHeight envD dc = true)
    {iv : IntervalCert}
    (hok : checkInterval digestBits v totalHeight subtreeHeight forsTrees forsHeight signatureLimit
      envE envD excTabs nearTabs p1Tabs deltaCands iv = true)
    (Q : ℕ) (hQ : Q < 2 ^ 256) (a x : ℕ) (hxLo : iv.xLo ≤ x) (hxHi : x ≤ iv.xHi)
    (adversary : Game.Adversary) (hbound : Game.HasHashQueryBound adversary Q)
    (hown : Game.HasOwnQueryBound adversary a) (hax : a + verifierHashCalls ≤ x) :
    Game.forgeAdvantage adversary ≤
      ((x + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (digestBits - 1) : ℕ) : ℝ≥0∞) +
        2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  -- Unpack `checkInterval` cleanly
  unfold checkInterval at hok
  dsimp only at hok
  -- Common abbreviations
  set S : ℚ := (2 : ℚ) ^ digestBits
  set uLo : ℚ := (iv.xLo : ℚ) / S
  set uHi : ℚ := (iv.xHi : ℚ) / S
  set Mscan := scanMb totalHeight subtreeHeight
  set lmaxHi := lmaxB totalHeight subtreeHeight iv.xHi
  set denHi : ℚ := S - ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℚ)
  set lwHi : ℚ := (2 * (Mscan : ℚ) - 1) / ((Mscan : ℚ) * denHi)
  set xlw : ℚ := (iv.xHi : ℚ) * lwHi
  set binE : ℚ := expUp xlw 4 64 / (2 : ℚ) ^ (envE.kMax + 1)
  set binD : ℚ := expUp xlw 4 64 / (2 : ℚ) ^ (envD.kMax + 1)
  set excTab := excTabs.getD iv.excIdx ⟨0, []⟩
  set bStar := excTab.thr
  set cStar := bStar / (1 - bStar / S) - 1
  set bLoUb : ℚ := (1 - uLo) / expLow uLo 16 64
  set excCells : ℚ := ((List.range envE.cells.length).map fun i =>
    let p := envE.cellP.getD i 0
    let h := (excTab.certs.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).val
    let a0 := h / (S - bStar)
    let lin := (iv.xLo : ℚ) * a0
    let expB := if (iv.xLo : ℚ) * a0 / (1 - a0) < 16 then
        1 - 1 / expUp ((iv.xLo : ℚ) * a0 / (1 - a0)) 4 64 else 1
    p * (if lin ≤ expB then lin else expB)).sum
  set excRest : ℚ := if bLoUb * envE.restProb ≤ uLo * envE.restP then bLoUb * envE.restProb else uLo * envE.restP
  set excRat : ℚ := ((bLoUb * excCells + excRest) / (1 - envE.tail) + binE) / (2 * uLo)
  set lossRat : ℚ := (1 - iv.bLo) / (2 * uLo)
  set meanP_mul : ℚ := envE.meanPTot / (1 - envE.tail) + S * binE
  set meanC_mul : ℚ := envE.meanCTot / (1 - envE.tail) + (forsTrees : ℚ) * S * binE
  set gNewRat : ℚ := (lwHi / 2) * (meanP_mul + meanC_mul * (if iv.useBellman then iv.bHi / 1261 else 0))
  set price2Rat : ℚ := (uHi * lwHi / 2) * meanP_mul
  set pfLo : ℚ := 1 - 1 / (S - (iv.xHi : ℚ))
  set wMinArg : ℚ := (2 * (iv.xHi : ℚ)) / (S - (iv.xHi : ℚ) - 1)
  set wMinLo : ℚ := 1 / expUp wMinArg 4 64
  set l0 : ℚ := (signatureLimit : ℚ) / (2 : ℚ) ^ subtreeHeight + ((2 * iv.xHi + (Mscan - 1) * lmaxHi : ℕ) : ℚ) / S + uHi
  set targetRat : ℚ := (1 - 1 / (2 : ℚ) ^ 40) * (1 + 1 / (iv.xHi : ℚ))
  -- Extract `okCommon` from either branch
  have hok_common :
      1 ≤ iv.xLo ∧ iv.xLo ≤ iv.xHi ∧ 2 * iv.xHi < 2 ^ digestBits ∧
      iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi + (2 * Mscan - 1) ≤ 2 ^ digestBits ∧
      xlw < 16 ∧ wMinArg < 16 ∧ iv.excIdx < excTabs.length ∧
      0 ≤ bStar ∧ bStar < S ∧ 0 ≤ cStar ∧ uLo * cStar < 16 ∧
      (cStar ≤ 1 ∨ (1 - uLo) * expUp (uLo * cStar) 4 64 ≤ 1) ∧
      0 ≤ iv.bLo ∧ (iv.bLo ≤ (1 - uLo) * (1 - uLo) ∨ ((iv.xLo : ℚ) / (S - 1) < 16 ∧ iv.bLo * expUp ((iv.xLo : ℚ) / (S - 1)) 10 64 ≤ 1 - uLo)) ∧
      0 ≤ iv.bHi ∧ (iv.bHi ≤ (1 - 1 / S) * (1 - uHi) * (1 - uHi) ∨ ((iv.xHi : ℚ) / (S - 1) < 16 ∧ iv.bHi * expUp ((iv.xHi : ℚ) / (S - 1)) 10 64 ≤ (1 - 1 / S) * (1 - uHi))) ∧
      0 ≤ iv.covCap ∧ iv.covCap ≤ 1 ∧
      (∀ i < envE.cells.length, (excTab.certs.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).val < S - bStar) := by
    have hsplit : (decide (1 ≤ iv.xLo) && decide (iv.xLo ≤ iv.xHi) && decide (2 * iv.xHi < 2 ^ digestBits) &&
      decide (iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi + (2 * Mscan - 1) ≤ 2 ^ digestBits) &&
      decide (xlw < 16) && decide (wMinArg < 16) && decide (iv.excIdx < excTabs.length) &&
      decide (0 ≤ bStar) && decide (bStar < S) && decide (0 ≤ cStar) && decide (uLo * cStar < 16) &&
      (decide (cStar ≤ 1) || decide ((1 - uLo) * expUp (uLo * cStar) 4 64 ≤ 1)) &&
      decide (0 ≤ iv.bLo) &&
      (decide (iv.bLo ≤ (1 - uLo) * (1 - uLo)) ||
        (decide ((iv.xLo : ℚ) / (S - 1) < 16) && decide (iv.bLo * expUp ((iv.xLo : ℚ) / (S - 1)) 10 64 ≤ 1 - uLo))) &&
      decide (0 ≤ iv.bHi) &&
      (decide (iv.bHi ≤ (1 - 1 / S) * (1 - uHi) * (1 - uHi)) ||
        (decide ((iv.xHi : ℚ) / (S - 1) < 16) && decide (iv.bHi * expUp ((iv.xHi : ℚ) / (S - 1)) 10 64 ≤ (1 - 1 / S) * (1 - uHi)))) &&
      decide (0 ≤ iv.covCap) && decide (iv.covCap ≤ 1) &&
      ((List.range envE.cells.length).all fun i =>
        decide ((excTab.certs.getD i ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩).val < S - bStar))) = true := by
      cases hub : iv.useBellman
      · simp only [hub, Bool.not_false, ↓reduceIte] at hok
        exact ((Bool.and_eq_true _ _).mp hok).1
      · simp only [hub, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        have h1 := ((Bool.and_eq_true _ _).mp hok).1
        have h2 := ((Bool.and_eq_true _ _).mp h1).1
        have h3 := ((Bool.and_eq_true _ _).mp h2).1
        have h4 := ((Bool.and_eq_true _ _).mp h3).1
        have h5 := ((Bool.and_eq_true _ _).mp h4).1
        have h6 := ((Bool.and_eq_true _ _).mp h5).1
        have h7 := ((Bool.and_eq_true _ _).mp h6).1
        have h8 := ((Bool.and_eq_true _ _).mp h7).1
        have h9 := ((Bool.and_eq_true _ _).mp h8).1
        have h10 := ((Bool.and_eq_true _ _).mp h9).1
        have h11 := ((Bool.and_eq_true _ _).mp h10).1
        have h12 := ((Bool.and_eq_true _ _).mp h11).1
        exact ((Bool.and_eq_true _ _).mp h12).1
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hsplit
    rcases hsplit with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩,
      h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      fun i hi => of_decide_eq_true (list_all_range_iff.1 h19 i hi)⟩
  rcases hok_common with ⟨hxLo1, hxLoHi, h2xHi, hfairHi_q, hxlw16, hwMin16, hexcIdx, hbStar0, hbStarS,
    hcStar0, huc16, hucChk, hbLo0, hbLoChk, hbHi0, hbHiChk, hcov0, hcov1, ha0lt⟩
  have hMscan_eq : Mscan = H0.scanM := rfl
  have hlmax_eq : lmaxHi = H0.LmaxOf iv.xHi := rfl
  have hfairHi : iv.xHi + 2 ^ 32 + (H0.scanM - 1) * H0.LmaxOf iv.xHi + (2 * H0.scanM - 1) ≤ 2 ^ digestBits := by
    rwa [← hMscan_eq, ← hlmax_eq]
  have ⟨hLmax_le, hfair_x, hlw_le'⟩ := wbarOf_mul_landing_le hxHi hfairHi
  have hlw_le : landing * H0.wbarOf x ≤ ENNReal.ofReal (lwHi : ℝ) := by
    simpa only [lwHi, denHi, S, hMscan_eq, hlmax_eq] using hlw_le'
  have hwbar1 : H0.wbarOf x ≤ 1 := hfair_x.1
  have hx1 : 1 ≤ x := by omega
  have hxS : (x : ℝ) < spaceReal := by unfold spaceReal; exact_mod_cast (by omega : x < 2 ^ digestBits)
  have hxLoS : (iv.xLo : ℝ) < spaceReal := lt_of_le_of_lt (by exact_mod_cast hxLo) hxS
  have hxHiS : (iv.xHi : ℝ) < spaceReal := by unfold spaceReal; exact_mod_cast (by omega : iv.xHi < 2 ^ digestBits)
  have hS_pos : (0 : ℝ) < S := by unfold S; positivity
  have hS_e_pos : ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
  have hS_e_nt : ((2 ^ digestBits : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hν_eq : ν = ((2 ^ digestBits : ℕ) : ℝ≥0∞)⁻¹ := by unfold ν; push_cast; rfl
  have hS_mul_ν : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * ν = 1 := by rw [hν_eq, ENNReal.mul_inv_cancel hS_e_pos hS_e_nt]
  have hνR : ν = ENNReal.ofReal (1 / (S : ℝ)) := by
    rw [hν_eq, one_div, ENNReal.ofReal_inv_of_pos hS_pos]
    congr 1; unfold S; rw [← ENNReal.ofReal_natCast]; congr 1; push_cast; rfl
  have h2xν_eq : 2 * (x : ℝ≥0∞) * ν = ENNReal.ofReal (2 * (x : ℝ) / (S : ℝ)) := by
    rw [hνR, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_natCast x,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hlw_nn : (0 : ℝ) ≤ lwHi := by
    have hM1 : (1 : ℝ) ≤ H0.scanM := by exact_mod_cast H0.scanM_pos
    have hden_pos : (0 : ℝ) < denHi := by
      have : (iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) < 2 ^ digestBits := by
        have := H0.scanM_pos; omega
      simp only [denHi, S, Rat.cast_sub, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast]
      have hR : ((iv.xHi + 2 ^ 32 + (Mscan - 1) * lmaxHi : ℕ) : ℝ) < (2 : ℝ) ^ digestBits := by exact_mod_cast this
      linarith only [hR]
    simp only [lwHi, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_one, Rat.cast_natCast]
    exact div_nonneg (by rw [hMscan_eq]; linarith only [hM1]) (mul_nonneg (by rw [hMscan_eq]; linarith only [hM1]) hden_pos.le)
  have hxlw_le : (x : ℝ) * (landing * H0.wbarOf x).toReal ≤ (xlw : ℝ) := by
    have h1 : (landing * H0.wbarOf x).toReal ≤ (lwHi : ℝ) := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlw_le
      rwa [ENNReal.toReal_ofReal hlw_nn] at hto
    calc (x : ℝ) * (landing * H0.wbarOf x).toReal ≤ (iv.xHi : ℝ) * (lwHi : ℝ) :=
          mul_le_mul (by exact_mod_cast hxHi) h1 ENNReal.toReal_nonneg (Nat.cast_nonneg _)
      _ = (xlw : ℝ) := by simp only [xlw, Rat.cast_mul, Rat.cast_natCast]
  -- Common bounds: `lossRat`, `excRat`, `meanP_mul`, `meanC_mul`
  have hbLo_le : ENNReal.ofReal (iv.bLo : ℝ) ≤ budget 0 iv.xLo := by
    rcases hbLoChk with hber | ⟨harg, hexp⟩
    · exact budget_zero_ge_bernoulli hxLoS hber
    · exact budget_zero_ge_expUp hxLoS hbLo0 harg hexp
  have hloss_le : 1 - budget 0 x ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (lossRat : ℝ) := by
    have hB1 : budget 0 x ≤ 1 := budget_le_one 0 x (by simpa using hxS)
    have hB1Lo : budget 0 iv.xLo ≤ 1 := budget_le_one 0 iv.xLo (by simpa using hxLoS)
    have hB_nt : budget 0 x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hB1
    have hBLo_nt : budget 0 iv.xLo ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hB1Lo
    rw [h2xν_eq, ← ENNReal.ofReal_mul (by positivity)]
    have hL : 1 - budget 0 x = ENNReal.ofReal (1 - (budget 0 x).toReal) := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hB_nt]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 ENNReal.toReal_nonneg]
    rw [hL]; refine ENNReal.ofReal_le_ofReal ?_
    have hanti := one_sub_budget_div_anti hxLo1 hxLo hxS
    have hbLo_toR : (iv.bLo : ℝ) ≤ (budget 0 iv.xLo).toReal := by
      have h := ENNReal.toReal_mono hBLo_nt hbLo_le
      rwa [ENNReal.toReal_ofReal (by exact_mod_cast hbLo0)] at h
    have hx_pos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hxLo_pos : (0 : ℝ) < iv.xLo := by exact_mod_cast (by omega : 0 < iv.xLo)
    have h1 : 1 - (budget 0 x).toReal ≤ ((x : ℝ) / (iv.xLo : ℝ)) * (1 - (iv.bLo : ℝ)) := by
      have h2 : (1 - (budget 0 x).toReal) / (x : ℝ) ≤ (1 - (iv.bLo : ℝ)) / (iv.xLo : ℝ) :=
        hanti.trans (div_le_div_of_nonneg_right (by linarith only [hbLo_toR]) hxLo_pos.le)
      rw [div_le_iff₀ hx_pos] at h2; calc _ ≤ _ := h2
        _ = _ := by ring
    refine h1.trans (le_of_eq ?_)
    simp only [lossRat, uLo, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]
    field_simp [hxLo_pos.ne', hS_pos.ne']
  have hexcTab_mem : excTab ∈ excTabs := by
    rw [show excTab = excTabs[iv.excIdx]'hexcIdx from List.getD_eq_getElem _ _ hexcIdx]
    exact List.getElem_mem hexcIdx
  have ⟨_, hexc_len, hexc_ok⟩ := checkHingeTable_sound hHD hk4 hb32 0 hpE excTab (hexcTabs excTab hexcTab_mem)
  have hexc_le : startVal (H0.wbarOf x) (excFn x) x ≤ (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (excRat : ℝ) :=
    excRat_sound hHD hpE hexc_len hexc_ok hxLo1 hxLo hxHi h2xHi hwbar1 hxlw_le hxlw16
      hbStar0 hbStarS hcStar0 huc16 hucChk ha0lt
  -- Bound `2^D * startVal wbar price x ≤ ofReal meanP_mul` and `2^D * startVal wbar priceNear x ≤ ofReal meanC_mul`
  have hμE_pos : (0 : ℝ≥0) < envMu envE := by
    change (0 : ℝ) < (envMu envE : ℝ); rw [hpE.hμ_eq]; exact_mod_cast hpE.hμ_pos
  have htE1 : ENNReal.ofReal (envE.tail : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by exact_mod_cast hpE.htail_lt1)
  have h1tE_pos : (0 : ℝ) < 1 - (envE.tail : ℝ) := by
    have hlt1 : (envE.tail : ℝ) < 1 := by exact_mod_cast hpE.htail_lt1
    linarith only [hlt1]
  have hxlw_nn : (0 : ℚ) ≤ xlw := by
    have : (0 : ℝ) ≤ (x : ℝ) * (landing * H0.wbarOf x).toReal := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    exact Rat.cast_nonneg.1 (this.trans hxlw_le)
  have hbinE_le : ENNReal.ofReal (Real.exp ((x : ℝ) * (landing * H0.wbarOf x).toReal) / 2 ^ (envE.kMax + 1)) ≤
      ENNReal.ofReal (binE : ℝ) := by
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [binE, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_le_div_of_nonneg_right
      ((Real.exp_le_exp.2 hxlw_le).trans (exp_le_expUp xlw 4 64 hxlw_nn (by norm_num at hxlw16 ⊢; exact hxlw16))) (by positivity)
  have hbinE_nn : (0 : ℝ) ≤ binE := by
    simp only [binE, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    exact div_nonneg ((Real.exp_pos _).le.trans (exp_le_expUp xlw 4 64 hxlw_nn (by norm_num at hxlw16 ⊢; exact hxlw16))) (by positivity)
  have hmeanP_nn : (0 : ℝ) ≤ envE.meanPTot := by
    by_contra hlt; push Not at hlt
    have h0 := hpE.hmeanPTot; rw [ENNReal.ofReal_eq_zero.2 hlt.le] at h0
    have hpos : 0 < poisIID (envMu envE) (avgK fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d) 0 := by
      have hrew : (fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d) = fun d => ∑ l : Idx, varMark 0 (marksAt l d) := by
        funext d; exact (sum_varMark_eq hHD 0 d).symm
      rw [hrew, poisIID_sum_marks]
      have hpw1 : 0 < poisW (envMu envE) 1 := by
        rw [poisW_eq_pR, ENNReal.ofReal_pos]; unfold pR
        have hμR : (0 : ℝ) < (envMu envE : ℝ) := by rw [hpE.hμ_eq]; exact_mod_cast hpE.hμ_pos
        positivity
      have hterm1 : 0 < poisW (envMu envE) 1 * avgN (varMark 0) 1 0 := by
        refine ENNReal.mul_pos hpw1.ne' ?_
        rw [show avgN (varMark 0) 1 0 = ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Ψ1R 1) ^ forsTrees by
          unfold varMark; simp only [↓reduceIte]; rw [avgN_const_mul, avgN_yM]]
        refine mul_ne_zero (by positivity) (pow_ne_zero _ (ENNReal.ofReal_pos.2 ?_).ne')
        rw [Ψ1R_eq]; simp only [pow_one, _root_.sub_sub_cancel]
        exact div_pos one_pos leavesR_pos
      exact ENNReal.mul_pos (by positivity) (lt_of_lt_of_le hterm1
        (le_tsum (fun n => poisW (envMu envE) n * avgN (varMark 0) n 0) 1)).ne'
    exact hpos.not_ge h0
  have hmeanC_nn : (0 : ℝ) ≤ envE.meanCTot := by
    by_contra hlt; push Not at hlt
    have h0 := hpE.hmeanCTot; rw [ENNReal.ofReal_eq_zero.2 hlt.le] at h0
    have hpos : 0 < poisIID (envMu envE) (avgK fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * priceNear d) 0 := by
      have hrew : (fun d => ((2 ^ digestBits : ℕ) : ℝ≥0∞) * priceNear d) = fun d => ∑ l : Idx, varMark 1 (marksAt l d) := by
        funext d; exact (sum_varMark_eq hHD 1 d).symm
      rw [hrew, poisIID_sum_marks]
      have hpw1 : 0 < poisW (envMu envE) 1 := by
        rw [poisW_eq_pR, ENNReal.ofReal_pos]; unfold pR
        have hμR : (0 : ℝ) < (envMu envE : ℝ) := by rw [hpE.hμ_eq]; exact_mod_cast hpE.hμ_pos
        positivity
      have hterm1 : 0 < poisW (envMu envE) 1 * avgN (varMark 1) 1 0 := by
        refine ENNReal.mul_pos hpw1.ne' ?_
        rw [show avgN (varMark 1) 1 0 = ((2 ^ (digestBits - totalHeight) : ℕ) : ℝ≥0∞) *
            ((forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ1R 1) ^ (forsTrees - 1)) by
          unfold varMark; simp only [one_ne_zero, ↓reduceIte]
          rw [avgN_const_mul, avgN_yNU, Finset.sum_const, Finset.card_univ, card_ftree, nsmul_eq_mul]]
        refine mul_ne_zero (by positivity) (mul_ne_zero (by exact_mod_cast Params.forsTrees_pos.ne')
          (pow_ne_zero _ (ENNReal.ofReal_pos.2 ?_).ne'))
        rw [Ψ1R_eq]; simp only [pow_one, _root_.sub_sub_cancel]
        exact div_pos one_pos leavesR_pos
      exact ENNReal.mul_pos (by positivity) (lt_of_lt_of_le hterm1
        (le_tsum (fun n => poisW (envMu envE) n * avgN (varMark 1) n 0) 1)).ne'
    exact hpos.not_ge h0
  have hP_start : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) price x ≤ ENNReal.ofReal (meanP_mul : ℝ) := by
    rw [← startVal_const_mul]
    have hcapP : ∀ d, ((2 ^ digestBits : ℕ) : ℝ≥0∞) * price d ≤ ENNReal.ofReal (S : ℝ) := fun d =>
      (mul_le_mul_right (price_le_one d) _).trans (le_of_eq (by
        rw [mul_one, two_pow_eq_ofReal]; congr 1; unfold S; push_cast; rfl))
    have hpois := startVal_le_poisIID_mono_mul (H0.wbarOf x) hwbar1 x envE.kMax (envMu envE) hμE_pos
      (fun d₁ d₂ hle => mul_le_mul_right (price_mono d₁ d₂ hle) _) hcapP hpE.hpois_tail htE1
    refine hpois.trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by exact_mod_cast hpE.htail_pos.le)]
    calc _ ≤ ENNReal.ofReal (envE.meanPTot : ℝ) / ENNReal.ofReal (1 - (envE.tail : ℝ)) +
          ENNReal.ofReal (S : ℝ) * ENNReal.ofReal (binE : ℝ) :=
        add_le_add (ENNReal.div_le_div_right hpE.hmeanPTot _) (mul_le_mul_right hbinE_le _)
      _ = ENNReal.ofReal (meanP_mul : ℝ) := by
        rw [← ENNReal.ofReal_div_of_pos h1tE_pos, ← ENNReal.ofReal_mul hS_pos.le,
          ← ENNReal.ofReal_add (div_nonneg hmeanP_nn h1tE_pos.le) (mul_nonneg hS_pos.le hbinE_nn)]
        congr 1; simp only [meanP_mul, Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_mul]
  have hC_start : ((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) priceNear x ≤ ENNReal.ofReal (meanC_mul : ℝ) := by
    rw [← startVal_const_mul]
    have hcapC : ∀ d, ((2 ^ digestBits : ℕ) : ℝ≥0∞) * priceNear d ≤ ENNReal.ofReal ((forsTrees : ℝ) * (S : ℝ)) := fun d =>
      (mul_le_mul_right (priceNear_le_forsTrees d) _).trans (le_of_eq (by
        rw [two_pow_eq_ofReal, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; unfold S; push_cast; ring))
    have hpois := startVal_le_poisIID_mono_mul (H0.wbarOf x) hwbar1 x envE.kMax (envMu envE) hμE_pos
      (fun d₁ d₂ hle => mul_le_mul_right (priceNear_mono hle) _) hcapC hpE.hpois_tail htE1
    refine hpois.trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by exact_mod_cast hpE.htail_pos.le)]
    calc _ ≤ ENNReal.ofReal (envE.meanCTot : ℝ) / ENNReal.ofReal (1 - (envE.tail : ℝ)) +
          ENNReal.ofReal ((forsTrees : ℝ) * (S : ℝ)) * ENNReal.ofReal (binE : ℝ) :=
        add_le_add (ENNReal.div_le_div_right hpE.hmeanCTot _) (mul_le_mul_right hbinE_le _)
      _ = ENNReal.ofReal (meanC_mul : ℝ) := by
        rw [← ENNReal.ofReal_div_of_pos h1tE_pos, ← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) hS_pos.le),
          ← ENNReal.ofReal_add (div_nonneg hmeanC_nn h1tE_pos.le) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hS_pos.le) hbinE_nn)]
        congr 1; simp only [meanC_mul, Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast]
  have hmeanP_mul_nn : (0 : ℝ) ≤ meanP_mul := by
    simp only [meanP_mul, Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_mul]
    exact add_nonneg (div_nonneg hmeanP_nn h1tE_pos.le) (mul_nonneg hS_pos.le hbinE_nn)
  have hmeanC_mul_nn : (0 : ℝ) ≤ meanC_mul := by
    simp only [meanC_mul, Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast]
    exact add_nonneg (div_nonneg hmeanC_nn h1tE_pos.le) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hS_pos.le) hbinE_nn)
  have hloss_nn : (0 : ℝ) ≤ lossRat := by
    have h1 : (iv.bLo : ℝ) ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (hbLo_le.trans (budget_le_one 0 iv.xLo (by simpa using hxLoS)))
      rwa [ENNReal.toReal_ofReal (by exact_mod_cast hbLo0), ENNReal.toReal_one] at this
    simp only [lossRat, uLo, Rat.cast_div, Rat.cast_sub, Rat.cast_mul, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]
    exact div_nonneg (by linarith only [h1]) (by positivity)
  have hexc_nn : (0 : ℝ) ≤ excRat := by
    have hrest_nn : (0 : ℝ) ≤ excRest := by
      dsimp only [excRest]; split_ifs
      · rw [Rat.cast_mul]
        have hbUb_nn' : (0 : ℝ) ≤ bLoUb := by
          have huR : (iv.xLo : ℝ) / (S : ℝ) = (uLo : ℝ) := by simp only [uLo, Rat.cast_div, Rat.cast_natCast]
          have h1u : (0 : ℝ) ≤ 1 - (uLo : ℝ) := by
            rw [← huR, sub_nonneg, div_le_one hS_pos]; unfold S; exact_mod_cast (by omega : iv.xLo ≤ 2 ^ digestBits)
          have he1 : (1 : ℝ) ≤ (expLow uLo 16 64 : ℝ) := by exact_mod_cast one_le_expLow uLo 16 64 (by unfold uLo S; positivity)
          simp only [bLoUb, Rat.cast_div, Rat.cast_sub, Rat.cast_one]; exact div_nonneg h1u (by linarith only [he1])
        exact mul_nonneg hbUb_nn' (by exact_mod_cast hpE.hrestProb_nn)
      · rw [Rat.cast_mul]; exact mul_nonneg (by unfold uLo S; positivity) (by exact_mod_cast hpE.hrestP_nn)
    have hcells_nn : (0 : ℝ) ≤ excCells := by
      simp only [excCells, list_sum_range_eq_finset, Rat.cast_sum]
      refine Finset.sum_nonneg fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      exact excCells_term_nonneg iv.xLo (env_cellP_nonneg hpE hi')
        (div_nonneg (hexc_ok i hi').1 (sub_nonneg.2 hbStarS.le)) ((div_lt_one (sub_pos.2 hbStarS)).2 (ha0lt i hi'))
    have hbUb_nn' : (0 : ℝ) ≤ bLoUb := by
      have huR : (iv.xLo : ℝ) / (S : ℝ) = (uLo : ℝ) := by simp only [uLo, Rat.cast_div, Rat.cast_natCast]
      have h1u : (0 : ℝ) ≤ 1 - (uLo : ℝ) := by
        rw [← huR, sub_nonneg, div_le_one hS_pos]; unfold S; exact_mod_cast (by omega : iv.xLo ≤ 2 ^ digestBits)
      have he1 : (1 : ℝ) ≤ (expLow uLo 16 64 : ℝ) := by exact_mod_cast one_le_expLow uLo 16 64 (by unfold uLo S; positivity)
      simp only [bLoUb, Rat.cast_div, Rat.cast_sub, Rat.cast_one]; exact div_nonneg h1u (by linarith only [he1])
    simp only [excRat, uLo, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast]
    exact div_nonneg (add_nonneg (div_nonneg (add_nonneg (mul_nonneg hbUb_nn' hcells_nn) hrest_nn) h1tE_pos.le) hbinE_nn)
      (by positivity)
  -- Now split on `iv.useBellman`!
  cases hub : iv.useBellman
  · -- Branch 1: Pure `RouteOnlyA` (`!iv.useBellman`)
    simp only [hub, Bool.not_false, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
    have hsum_le : lossRat + excRat + gNewRat ≤ targetRat := hok.2
    set RHS : ℝ≥0∞ := (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (targetRat : ℝ) +
      lam (H0.LmaxOf x) 0 x + (x : ℝ≥0∞) * ν * ν + ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) * expectedFail
    have hc_pos : cHit ≠ 0 := by
      unfold cHit digestAttemptLimit
      rw [GraphView.card_randomness, digestBits_eq, two_pow_eq_ofReal 32, two_pow_eq_ofReal 144,
        ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by positivity)]
      exact (ENNReal.ofReal_pos.2 (by
        have hpow : (2 : ℝ) ^ 144 = (2 : ℝ) ^ 32 * (2 : ℝ) ^ 112 := by rw [← pow_add]
        have : (2 : ℝ) ^ 32 / (2 : ℝ) ^ 144 = 1 / (2 : ℝ) ^ 112 := by
          rw [hpow]; field_simp [(by positivity : (2 : ℝ) ^ 32 ≠ 0), (by positivity : (2 : ℝ) ^ 112 ≠ 0)]
        rw [this]; norm_num)).ne'
    have hc_nt : cHit ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top cHit_le_one
    have hstep_seed : ∀ gs : Absorb.STab,
        Pr{let r ← seedFreeExperiment (Internalize.internalize (Memo.memoAdv (Absorb.absorb gs adversary))) Q}[Win r] ≤ RHS / cHit := by
      intro gs
      rw [ENNReal.le_div_iff_mul_le (Or.inl hc_pos) (Or.inl hc_nt), mul_comm]
      have honlyA := large_seedFree_boundOnlyA hb0 (Memo.memoAdv (Absorb.absorb gs adversary))
        (Memo.memoAdv_noRepeat _) Q hQ a x (ownBound_memo_absorb gs adversary a hown) hax
        (fun _ _ _ _ _ hprep => targetingAll _ _ _ _ _ hprep)
        (fun _ _ _ _ _ hprep => prepared_clean _ _ _ _ _ hprep)
        (H0.wbarOf x) (H0.LmaxOf x) hfair_x hxS
      refine honlyA.trans ?_
      have hstartA : startVal (H0.wbarOf x) (onlyAFn x) x ≤
          (2 * (x : ℝ≥0∞) * ν) * (ENNReal.ofReal (lossRat : ℝ) + ENNReal.ofReal (excRat : ℝ)) := by
        have hfun : onlyAFn x = fun d => (1 - budget 0 x) + excFn x d := funext (onlyAFn_eq_add_excFn hxS)
        rw [hfun, startVal_add, startVal_const _ hwbar1, mul_add]
        exact add_le_add hloss_le hexc_le
      have hgNew_le : (x : ℝ≥0∞) * (landing * H0.wbarOf x * startVal (H0.wbarOf x) price x) ≤
          (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (gNewRat : ℝ) := by
        have h1 : (x : ℝ≥0∞) * (landing * H0.wbarOf x * startVal (H0.wbarOf x) price x) =
            (x : ℝ≥0∞) * ν * ((landing * H0.wbarOf x) * (((2 ^ digestBits : ℕ) : ℝ≥0∞) * startVal (H0.wbarOf x) price x)) := by
          calc (x : ℝ≥0∞) * (landing * H0.wbarOf x * startVal (H0.wbarOf x) price x)
              = (x : ℝ≥0∞) * (landing * H0.wbarOf x * (1 * startVal (H0.wbarOf x) price x)) := by rw [one_mul]
            _ = (x : ℝ≥0∞) * (landing * H0.wbarOf x * ((ν * ((2 ^ digestBits : ℕ) : ℝ≥0∞)) * startVal (H0.wbarOf x) price x)) := by
                rw [mul_comm ν, hS_mul_ν]
            _ = _ := by ring
        rw [h1]
        calc _ ≤ (x : ℝ≥0∞) * ν * (ENNReal.ofReal (lwHi : ℝ) * ENNReal.ofReal (meanP_mul : ℝ)) :=
              mul_le_mul_right (mul_le_mul' hlw_le hP_start) _
          _ = (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (gNewRat : ℝ) := by
              rw [← ENNReal.ofReal_mul hlw_nn, mul_assoc (2 : ℝ≥0∞), mul_comm (2 : ℝ≥0∞), mul_assoc ((x : ℝ≥0∞) * ν)]
              congr 1
              rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
              congr 1; simp only [gNewRat, hub, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
              ring
      have hgNew_nn : (0 : ℝ) ≤ gNewRat := by
        simp only [gNewRat, hub, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat]
        exact mul_nonneg (div_nonneg hlw_nn (by norm_num)) hmeanP_mul_nn
      have hfail_le : ((x + signatureLimit : ℕ) : ℝ≥0∞) * expectedFail ≤ ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) * expectedFail :=
        mul_le_mul_left (by exact_mod_cast (by omega : x + signatureLimit ≤ 4 * (x + signatureLimit))) _
      calc (startVal (H0.wbarOf x) (onlyAFn x) x + (x : ℝ≥0∞) * (landing * H0.wbarOf x * startVal (H0.wbarOf x) price x) +
              lam (H0.LmaxOf x) 0 x) + ((x + signatureLimit : ℕ) : ℝ≥0∞) * expectedFail
          ≤ ((2 * (x : ℝ≥0∞) * ν) * (ENNReal.ofReal (lossRat : ℝ) + ENNReal.ofReal (excRat : ℝ)) +
              (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal (gNewRat : ℝ) + lam (H0.LmaxOf x) 0 x) +
              ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) * expectedFail :=
            add_le_add (add_le_add (add_le_add hstartA hgNew_le) le_rfl) hfail_le
        _ = (2 * (x : ℝ≥0∞) * ν) * ENNReal.ofReal ((lossRat + excRat + gNewRat : ℚ) : ℝ) +
              lam (H0.LmaxOf x) 0 x + ((4 * (x + signatureLimit) : ℕ) : ℝ≥0∞) * expectedFail := by
            rw [← mul_add, ← ENNReal.ofReal_add hloss_nn hexc_nn, ← ENNReal.ofReal_add (add_nonneg hloss_nn hexc_nn) hgNew_nn]
            simp only [Rat.cast_add]
        _ ≤ RHS := (add_le_add (add_le_add (mul_le_mul_right (ENNReal.ofReal_le_ofReal (by exact_mod_cast hsum_le)) _) le_rfl) le_rfl).trans
              (add_le_add le_self_add le_rfl)
    exact (Det.forgeAdvantage_le_seedFree adversary Q hbound (RHS / cHit) hstep_seed).trans
      (cHit_slack_absorb hx1 hxHi h2xHi hN38 (RHS / cHit) (le_of_eq (ENNReal.mul_div_cancel hc_pos hc_nt)))
  · -- Branch 2: Full `RouteBellman` (`iv.useBellman = true`)
    simp only [hub, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hxLo2⟩, hbHi_pos⟩, hrCap0⟩, hrCap1⟩, hccArg16⟩, hbpA⟩, hbpB⟩,
      hhCov⟩, hhBgap⟩, hhPgap⟩, hokCands⟩, hdlb0⟩, hsum_le⟩
    set ccArg : ℚ := ((iv.xHi : ℚ) * ((v + 1 : ℕ) : ℚ)) / (S - ((v + 1 : ℕ) : ℚ))
    set ccLo : ℚ := 1 / expUp ccArg 4 64
    set dcap : ℚ := iv.bHi / 1261
    set sCap : ℚ := iv.rCap * iv.bHi
    set useTabs : Bool := decide (iv.nearIdx < nearTabs.length) && decide (iv.p1Idx < p1Tabs.length)
    set nearTab := nearTabs.getD iv.nearIdx ⟨0, []⟩
    set p1Tab := p1Tabs.getD iv.p1Idx ⟨0, []⟩
    set c0Thr : ℚ := if useTabs then nearTab.thr else 0
    set p1Thr : ℚ := if useTabs then p1Tab.thr else 0
    set nearHinge : ℚ :=
      if useTabs then
        let nearCells := ((List.range envE.cells.length).map fun i =>
          envE.cellP.getD i 0 * (nearTab.certs.getD i ⟨0,0,0,0,0,0,0,0,0,0,0⟩).val).sum
        (nearCells + envE.restC) / (1 - envE.tail) + (forsTrees : ℚ) * S * binE
      else meanC_mul
    set p1Hinge : ℚ :=
      if useTabs then
        let p1Cells := ((List.range envE.cells.length).map fun i =>
          envE.cellP.getD i 0 * (p1Tab.certs.getD i ⟨0,0,0,0,0,0,0,0,0,0,0⟩).val).sum
        (p1Cells + envE.restP) / (1 - envE.tail) + S * binE
      else meanP_mul
    set hRat : ℚ := ((uHi / (2 ^ forsHeight : ℚ)) * nearHinge + uHi * p1Hinge) / 2
    set covRat : ℚ := (iv.covCap / 2) * (uHi * meanP_mul)
    set dlbPois : ℚ := ((List.range envD.cells.length).map fun i =>
      match iv.candChoices.getD i none with
      | none => 0
      | some j =>
          let dc := deltaCands.getD j ⟨0, 0, 0, 0, 0, 0, ⟨0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0,0,0,0⟩, ⟨0,0,0,0,0,0,0,0,0,0,0⟩⟩
          let arg := ((iv.xHi - 1 : ℕ) : ℚ) / S * (dc.rEff / dc.m0)
          let expF := 1 - 1 / expLow arg iv.jDel 64
          envD.cellPLo.getD i 0 * iv.bHi * dc.mNet * expF).sum
    set dcapRatHi : ℚ := if dcap / (2 * uLo) ≤ sCap / 2 then dcap / (2 * uLo) else sCap / 2
    set dlbPosRat : ℚ := (((iv.xLo - 1 : ℕ) : ℚ) / (iv.xLo : ℚ)) * (dlbPois / (2 * (((iv.xHi - 1 : ℕ) : ℚ) / S)))
    set dlbRat : ℚ :=
      if iv.useMulDelta then dlbPosRat / (1 - envD.tail) - dcapRatHi * (envD.tail / (1 - envD.tail) + binD)
      else dlbPosRat - dcapRatHi * (envD.tail + binD)
    set nearDropRat : ℚ := ((2 : ℚ) ^ 32 / S) * (sCap + 3 * dcap) / 2
    have hhCov' : l0 + uHi / (2 ^ forsHeight : ℚ) * c0Thr ≤ iv.covCap := by
      dsimp only [c0Thr]; simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq]; exact hhCov
    have hhPgap' : iv.covCap + sCap + 2 * dcap + wMinLo * pfLo * (uHi * p1Thr) ≤ wMinLo * pfLo := by
      dsimp only [p1Thr]; simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq]; exact hhPgap
    have hqQ : lossRat - dlbRat + excRat + covRat + hRat + gNewRat + price2Rat + nearDropRat ≤ targetRat := by
      dsimp only [hRat, nearHinge, p1Hinge]; simp only [useTabs, Bool.and_eq_true, decide_eq_true_eq]
      exact hsum_le
    exact checkInterval_sound_bellman (excRat := excRat) (lossRat := lossRat) hb0 hHD hk4 hb32 hnb hv hvS hN38 hpE hpD
      hnearTabs hp1Tabs hdeltaCands hub Q hQ a x hxLo hxHi adversary hbound hown hax hwbar1 hx1 hxS hxHiS hS_mul_ν
      h2xHi hbHi0 hcov0 hcov1 hLmax_le hfair_x hloss_le hexc_le h1tE_pos hloss_nn hexc_nn hxLo2 hbHi_pos hrCap0
      hokCands hlw_le hS_pos hνR h2xν_eq hlw_nn hxlw_le hxlw_nn hbinE_nn hP_start hC_start hmeanP_mul_nn
      hmeanC_mul_nn hxlw16 hwMin16 hbHiChk hccArg16 hbpA hbpB hhBgap hhCov' hhPgap' hdlb0 hqQ

end Interval

/-! ### Section 5: Interval Covering and `det_small_caseUnified` -/

section UnifiedClosing

theorem checkIntervalsCover_sound (qCut : ℕ) : ∀ (cur : ℕ) (ivs : List IntervalCert),
    checkIntervalsCover qCut cur ivs = true →
    ∀ x : ℕ, cur ≤ x → x ≤ qCut → ∃ iv ∈ ivs, iv.xLo ≤ x ∧ x ≤ iv.xHi
  | cur, [], hok, x, hcur, hq => by
      simp only [checkIntervalsCover, decide_eq_true_eq] at hok; omega
  | cur, iv :: rest, hok, x, hcur, hq => by
      simp only [checkIntervalsCover, Bool.and_eq_true, decide_eq_true_eq] at hok
      rcases hok with ⟨⟨hlo, hhi⟩, hrest⟩
      by_cases hle : x ≤ iv.xHi
      · exact ⟨iv, List.mem_cons_self .., by omega, hle⟩
      · obtain ⟨iv', hmem, h1, h2⟩ := checkIntervalsCover_sound qCut (iv.xHi + 1) rest hrest x (by omega) hq
        exact ⟨iv', List.mem_cons_of_mem _ hmem, h1, h2⟩

/-- Main unified small-budget theorem covering every `x ∈ [1, cert.qCut]`. -/
theorem det_small_caseUnified [Params] (hb0 : 0 < keptHeight topLayer) (D v H b k a N : ℕ)
    (hD : digestBits = D) (hv : numChains ≤ v) (hvS : v + 1 < 2 ^ D) (hnb : neighborBound + 1 = 1261)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a)
    (hN : signatureLimit = N)
    (cert : UnifiedCert) (hok : checkUnifiedCert D v H b k a N cert = true)
    (Q : ℕ) (hQ : Q < 2 ^ 256) (own x : ℕ) (hx1 : 1 ≤ x) (hxCut : x ≤ cert.qCut)
    (adversary : Game.Adversary) (hbound : Game.HasHashQueryBound adversary Q)
    (hown : Game.HasOwnQueryBound adversary own) (hax : own + verifierHashCalls ≤ x) :
    Game.forgeAdvantage adversary ≤
      ((x + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (digestBits - 1) : ℕ) : ℝ≥0∞) +
        2 * (((Q - (x + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
  subst hD hH hb hk ha hN
  unfold checkUnifiedCert at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hHD, hk4⟩, _⟩, hEnvE⟩, hEnvD⟩, hExc⟩, hNear⟩, hP1⟩, hDC⟩, hCov⟩, hIvs⟩
  have hpE := checkPoisEnv_sound hHD cert.envExc hEnvE
  have hpD := checkPoisEnv_sound hHD cert.envDelta hEnvD
  have hb32 : 2 ^ subtreeHeight < 2 ^ 32 := by
    unfold checkPoisEnv at hEnvE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hEnvE
    exact hEnvE.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hN38 : signatureLimit < 2 ^ 38 := by
    unfold checkPoisEnv at hEnvE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hEnvE
    have hμ45 : cert.envExc.mu < 45 := hEnvE.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have hdel : 0 < (2 ^ subtreeHeight : ℚ) * cert.envExc.mu - ((signatureLimit + cert.envExc.kMax - 1 : ℕ) : ℚ) :=
      hEnvE.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    have h1 : ((signatureLimit + cert.envExc.kMax - 1 : ℕ) : ℚ) < (2 ^ 32 : ℚ) * 45 := by
      have h2b : (2 ^ subtreeHeight : ℚ) < (2 ^ 32 : ℚ) := by exact_mod_cast hb32
      have hμ0 : (0 : ℚ) < cert.envExc.mu := hpE.hμ_pos
      have h3 : (2 ^ subtreeHeight : ℚ) * cert.envExc.mu < (2 ^ 32 : ℚ) * 45 :=
        calc (2 ^ subtreeHeight : ℚ) * cert.envExc.mu < (2 ^ 32 : ℚ) * cert.envExc.mu :=
              mul_lt_mul_of_pos_right h2b hμ0
          _ < (2 ^ 32 : ℚ) * 45 := mul_lt_mul_of_pos_left hμ45 (by norm_num)
      linarith only [hdel, h3]
    have h2 : signatureLimit + cert.envExc.kMax - 1 < 2 ^ 32 * 45 := by exact_mod_cast h1
    have hS2 : 2 ≤ signatureLimit + cert.envExc.kMax :=
      hEnvE.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
    omega
  obtain ⟨iv, hiv_mem, hiv_lo, hiv_hi⟩ := checkIntervalsCover_sound cert.qCut 1 cert.intervals hCov x hx1 hxCut
  rw [List.all_eq_true] at hExc hNear hP1 hDC hIvs
  exact checkInterval_sound hb0 hHD hk4 hb32 hnb hv hvS hN38 hpE hpD hExc hNear hP1 hDC (hIvs iv hiv_mem)
    Q hQ own x hiv_lo hiv_hi adversary hbound hown hax

end UnifiedClosing

end leanSphincs.Security.Unified

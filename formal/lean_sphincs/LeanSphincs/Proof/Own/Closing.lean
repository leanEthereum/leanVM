module

public import LeanSphincs.Proof.Unified.ThinningCert

@[expose] public section

/-! Closing theorems at the adversary's own count: an adversary that itself makes at most `q` hash calls, in
a game of at most `q + 2^70` hash calls in all, forges with probability at most
`(q + verifierHashCalls + 2) / 2^(D - 1)`. The level of the routes is `x = q + verifierHashCalls`; they give
`(x + 1) / 2^(D - 1)`, and one more unit pays the guesses of the seed and of `SK.prf` among the hash calls
that are not charged, at most `2 · 2^70 / 2^256`.

The active lifetimes (`Proof/LifetimesH28.lean`) use the unified Monotone-Poissonization + Cell-Thinning +
Bellman route (`UnifiedCert`, `Checkers/Unified.lean`):
- `det_bitsUnifiedFull`: a single unified certificate covering the entire range `1 ≤ x < 2^(D - 1)`
  (used for `r = 28`, 32,610,000 signatures);
- `det_bitsUnified`: a unified certificate covering `1 ≤ x ≤ cert.qCut` paired with a chain of covers
  checked with cushion 1 for `cert.qCut + 1 ≤ x < 2^(D - 1)` (used for `r = 20`, 340,000 signatures, with one
  heavy cover). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenReveal
  leanSphincs.Base.Domination
open HiddenBridge PotentialA

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

/-- A bound `(x + 1) / 2^(D - 1)` plus the guesses of the seed among at most `2^70` other hash calls is at most
`(x + 2) / 2^(D - 1)`. -/
theorem own_absorb (x m s : ℕ) (hm : m ≤ 2 ^ 70) (hs : x + 2 ≤ s) :
    ((x + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (digestBits - 1) : ℕ) : ℝ≥0∞) + 2 * ((m : ℝ≥0∞) / 2 ^ 256) ≤
      (s : ℝ≥0∞) / ((2 ^ (digestBits - 1) : ℕ) : ℝ≥0∞) := by
  have hm256 : (m : ℝ≥0∞) / 2 ^ 256 = ENNReal.ofReal ((m : ℝ) / 2 ^ 256) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_natCast]
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by rw [ENNReal.ofReal_ofNat]
  rw [budget_div_ofReal, budget_div_ofReal, hm256, h2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmR : (m : ℝ) ≤ 2 ^ 70 := by exact_mod_cast hm
  have hsR : ((x + 1 : ℕ) : ℝ) + 1 ≤ s := by exact_mod_cast hs
  rw [digestBits_eq]
  have h1 : (2 : ℝ) * ((m : ℝ) / 2 ^ 256) ≤ 1 / 2 ^ (144 - 1) := by
    calc (2 : ℝ) * ((m : ℝ) / 2 ^ 256) ≤ 2 * (2 ^ 70 / 2 ^ 256) := by gcongr
      _ ≤ 1 / 2 ^ (144 - 1) := by norm_num
  have h3 : ((x + 1 : ℕ) : ℝ) / 2 ^ (144 - 1) + 1 / 2 ^ (144 - 1) ≤ (s : ℝ) / 2 ^ (144 - 1) := by
    rw [← add_div]
    gcongr
  linarith

/-- `D - 1` bits at the adversary's own count, with the slack `verifierHashCalls + 2`, from a unified
Monotone-Poissonization + Cell-Thinning + Bellman certificate (`UnifiedCert`) covering `1 ≤ x ≤ cert.qCut`
and a chain of light then heavy covers for `cert.qCut + 1 ≤ x < 2^(D - 1)`. -/
theorem det_bitsUnified (hb0 : 0 < keptHeight topLayer) (D v H b k a N : ℕ)
    (hD : digestBits = D) (hv : numChains ≤ v) (hvS : v + 1 < 2 ^ D) (hnb : EncodingCode.neighborBound + 1 = 1261)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a)
    (hN : signatureLimit = N) (hV1 : 1 ≤ verifierHashCalls)
    (cert : Unified.UnifiedCert) (hsmall : Unified.checkUnifiedCert D v H b k a N cert = true)
    (covers heavy : List H0.CoverW) (hcov : checkCoversHD D H b k a 1 N (cert.qCut + 1) covers heavy = true) :
    Game.HasSecurityBits (D - 1) (verifierHashCalls + 2) := by
  subst hD
  intro q adversary hown hbound
  by_cases hbig : 2 ^ (digestBits - 1) ≤ q + (verifierHashCalls + 2)
  · refine le_trans (prEvent_le_one _) ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact_mod_cast hbig
  have hq : q + (verifierHashCalls + 2) < 2 ^ (digestBits - 1) := Nat.lt_of_not_le hbig
  have hQ : q + 2 ^ 70 < 2 ^ 256 := by
    have h1 : 2 ^ (digestBits - 1) + 2 ^ 70 < 2 ^ 256 := by rw [digestBits_eq]; norm_num
    omega
  have hkey : Game.forgeAdvantage adversary ≤
      ((q + verifierHashCalls + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (digestBits - 1) : ℕ) : ℝ≥0∞) +
        2 * (((q + 2 ^ 70 - (q + verifierHashCalls + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) := by
    by_cases hs : q + verifierHashCalls ≤ cert.qCut
    · exact Unified.det_small_caseUnified hb0 digestBits v H b k a N rfl hv hvS hnb hH hb hk ha hN
        cert hsmall (q + 2 ^ 70) hQ q (q + verifierHashCalls) (by omega) hs adversary hbound hown le_rfl
    · exact det_large_caseD hb0 digestBits H b k a N rfl hH hb hk ha hN (cert.qCut + 1) covers heavy hcov
        (q + 2 ^ 70) hQ adversary hbound q (q + verifierHashCalls) hown le_rfl (by omega) (by omega)
  refine le_trans hkey (le_trans (own_absorb (q + verifierHashCalls) _ (q + (verifierHashCalls + 2))
    (by omega) (by omega)) (le_of_eq ?_))
  push_cast
  rfl

/-- `D - 1` bits at the adversary's own count, with the slack `verifierHashCalls + 2`, from a single
unified `UnifiedCert` covering the entire range `1 ≤ x ≤ cert.qCut` with `2^(D - 1) ≤ cert.qCut + 2`
(no large-budget covers needed). -/
theorem det_bitsUnifiedFull (hb0 : 0 < keptHeight topLayer) (D v H b k a N : ℕ)
    (hD : digestBits = D) (hv : numChains ≤ v) (hvS : v + 1 < 2 ^ D) (hnb : EncodingCode.neighborBound + 1 = 1261)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a)
    (hN : signatureLimit = N) (hV1 : 1 ≤ verifierHashCalls)
    (cert : Unified.UnifiedCert) (hsmall : Unified.checkUnifiedCert D v H b k a N cert = true)
    (hqCut : 2 ^ (D - 1) ≤ cert.qCut + 2) :
    Game.HasSecurityBits (D - 1) (verifierHashCalls + 2) := by
  subst hD
  intro q adversary hown hbound
  by_cases hbig : 2 ^ (digestBits - 1) ≤ q + (verifierHashCalls + 2)
  · refine le_trans (prEvent_le_one _) ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
    exact_mod_cast hbig
  have hq : q + (verifierHashCalls + 2) < 2 ^ (digestBits - 1) := Nat.lt_of_not_le hbig
  have hQ : q + 2 ^ 70 < 2 ^ 256 := by
    have h1 : 2 ^ (digestBits - 1) + 2 ^ 70 < 2 ^ 256 := by rw [digestBits_eq]; norm_num
    omega
  have hkey : Game.forgeAdvantage adversary ≤
      ((q + verifierHashCalls + 1 : ℕ) : ℝ≥0∞) / ((2 ^ (digestBits - 1) : ℕ) : ℝ≥0∞) +
        2 * (((q + 2 ^ 70 - (q + verifierHashCalls + 1) : ℕ) : ℝ≥0∞) / 2 ^ 256) :=
    Unified.det_small_caseUnified hb0 digestBits v H b k a N rfl hv hvS hnb hH hb hk ha hN
      cert hsmall (q + 2 ^ 70) hQ q (q + verifierHashCalls) (by omega) (by omega) adversary hbound hown le_rfl
  refine le_trans hkey (le_trans (own_absorb (q + verifierHashCalls) _ (q + (verifierHashCalls + 2))
    (by omega) (by omega)) (le_of_eq ?_))
  push_cast
  rfl

end leanSphincs.Security.ForsPotential

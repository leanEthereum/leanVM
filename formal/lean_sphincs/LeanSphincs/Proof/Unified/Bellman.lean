module

public import LeanSphincs.Proof.LazyRun.Saturation
public import LeanSphincs.Proof.SmallBudget.Linear.Potential

@[expose] public section

/-! Exact Bellman survival functions for the unified small+large route:
  - `bellmanA p r u := min (budget p r) (u ^ r)`
    satisfies both the probe step (`bellmanA p (r + 1) u ≤ probeFactor p * (1 - 1 / space) * bellmanA (p + 1) r u`)
    and the digest step (`bellmanA p (r + 1) u ≤ u * bellmanA p r u`), with zero threshold loss.
  - `bellmanDelta s_cap B_min r P C` captures the exact delayed-arming survival bonus from free-roll
    search-and-cover queries, satisfying every query-class recurrence simultaneously (IsMsgInput, IsA,
    IsB, IsEnc, IsFleafIn) and remaining antitone in `(P, C)`. -/

open ENNReal

namespace leanSphincs.Security.Unified

variable [Params]

open Concrete HiddenDebt PotentialA EncodingCode

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
attribute [local instance] Classical.propDecidable

/-! ### Exact survival budget `budget` (linear probe factor × geometric fresh factor) -/

/-- Tight survival budget after `probes` probes with `remaining` queries left:
`(1 - remaining / (S - probes)) * (1 - 1 / S) ^ remaining`. -/
noncomputable def budget (probes remaining : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((spaceReal - probes - remaining) / (spaceReal - probes) * (1 - 1 / spaceReal) ^ remaining)

theorem budget_le_one (probes remaining : ℕ) (hbudget : (probes + remaining : ℝ) < spaceReal) :
    budget probes remaining ≤ 1 := by
  rw [budget, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hden : 0 < spaceReal - probes := by linarith
  have h1 : (spaceReal - probes - remaining) / (spaceReal - probes) ≤ 1 :=
    (div_le_one hden).mpr (by linarith [(Nat.cast_nonneg remaining : (0 : ℝ) ≤ remaining)])
  have h2 : 0 ≤ (spaceReal - probes - remaining) / (spaceReal - probes) :=
    div_nonneg (by linarith) hden.le
  have h1s_nn : 0 ≤ 1 - 1 / spaceReal := by
    have hge : (1 : ℝ) ≤ spaceReal := by
      unfold spaceReal; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ digestBits)
    rw [sub_nonneg, div_le_one hsp]; exact hge
  have h1s_le : 1 - 1 / spaceReal ≤ 1 := by linarith [div_pos one_pos hsp]
  have hpow : (1 - 1 / spaceReal) ^ remaining ≤ 1 := pow_le_one₀ h1s_nn h1s_le
  nlinarith

theorem budget_succ_le (probes remaining : ℕ) (hbudget : (probes + remaining + 1 : ℝ) ≤ spaceReal) :
    budget probes (remaining + 1) ≤ budget probes remaining := by
  rw [budget, budget]
  apply ENNReal.ofReal_le_ofReal
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hden : 0 < spaceReal - probes := by linarith
  have h1s_nn : 0 ≤ 1 - 1 / spaceReal := by
    have hge : (1 : ℝ) ≤ spaceReal := by
      unfold spaceReal; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ digestBits)
    rw [sub_nonneg, div_le_one hsp]; exact hge
  have h1s_le : 1 - 1 / spaceReal ≤ 1 := by linarith [div_pos one_pos hsp]
  push_cast
  have hlow : 0 ≤ (spaceReal - probes - (remaining + 1)) / (spaceReal - probes) :=
    div_nonneg (by linarith) hden.le
  have hord : (spaceReal - probes - (remaining + 1)) / (spaceReal - probes) ≤
      (spaceReal - probes - remaining) / (spaceReal - probes) :=
    div_le_div_of_nonneg_right (by linarith) hden.le
  have hpow : (1 - 1 / spaceReal) ^ (remaining + 1) ≤ (1 - 1 / spaceReal) ^ remaining := by
    rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg h1s_nn _) h1s_le
  exact mul_le_mul hord hpow (pow_nonneg h1s_nn _) (hlow.trans hord)

theorem budget_probe (probes remaining : ℕ) (hbudget : (probes + remaining + 1 : ℝ) < spaceReal) :
    budget probes (remaining + 1) = probeFactor probes * (1 - 1 / space) * budget (probes + 1) remaining := by
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hden : 0 < spaceReal - probes - 1 := by linarith [(Nat.cast_nonneg remaining : (0 : ℝ) ≤ remaining)]
  have hden' : 0 < spaceReal - probes := by linarith
  have hfactor : 0 ≤ 1 - 1 / (spaceReal - probes) := by
    rw [sub_nonneg, div_le_one hden']; linarith
  have h1s_nn : 0 ≤ 1 - 1 / spaceReal := by
    have hge : (1 : ℝ) ≤ spaceReal := by
      unfold spaceReal; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ digestBits)
    rw [sub_nonneg, div_le_one hsp]; exact hge
  have hfresh : (1 : ℝ≥0∞) - 1 / space = ENNReal.ofReal (1 - 1 / spaceReal) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos hsp,
      ENNReal.ofReal_one]
    congr 1; unfold space spaceReal
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hden1 : spaceReal - ((probes : ℝ) + 1) ≠ 0 := by linarith
  have hden0 : spaceReal - (probes : ℝ) ≠ 0 := hden'.ne'
  rw [budget, budget, probeFactor, hfresh, ← ENNReal.ofReal_mul hfactor,
    ← ENNReal.ofReal_mul (mul_nonneg hfactor h1s_nn)]
  congr 1
  push_cast
  have key : (spaceReal - probes - (remaining + 1)) / (spaceReal - probes) =
      (1 - 1 / (spaceReal - probes)) * ((spaceReal - (probes + 1) - remaining) / (spaceReal - (probes + 1))) := by
    field_simp; ring
  rw [key, pow_succ']; ring

/-! ### Exact multiplicative cover + probe survival `bellmanA` -/

noncomputable def bellmanA (p r : ℕ) (u : ℝ≥0∞) : ℝ≥0∞ :=
  min (budget p r) (u ^ r)

theorem bellmanA_le_one (p r : ℕ) (u : ℝ≥0∞) (hb : (p + r : ℝ) < spaceReal) : bellmanA p r u ≤ 1 :=
  (min_le_left _ _).trans (budget_le_one p r hb)

theorem bellmanA_le_budget (p r : ℕ) (u : ℝ≥0∞) : bellmanA p r u ≤ budget p r :=
  min_le_left _ _

theorem bellmanA_mono_u (p r : ℕ) {u v : ℝ≥0∞} (h : u ≤ v) :
    bellmanA p r u ≤ bellmanA p r v :=
  min_le_min le_rfl (pow_le_pow_left' h r)

theorem bellmanA_anti_r (p : ℕ) {r : ℕ} {u : ℝ≥0∞} (hu : u ≤ 1)
    (hb : (p + r + 1 : ℝ) < spaceReal) :
    bellmanA p (r + 1) u ≤ bellmanA p r u := by
  refine min_le_min ?_ ?_
  · exact budget_succ_le p r hb.le
  · rw [pow_succ']
    exact mul_le_of_le_one_left' hu

/-! ### Probe step for `bellmanA` (Bernoulli bound) -/

theorem budget_le_probeFactor_mul_fresh_pow (p r : ℕ) (hb : (p + r : ℝ) < spaceReal) :
    budget p r ≤ (probeFactor p * (1 - 1 / space)) ^ r := by
  unfold budget probeFactor
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hpos : (0 : ℝ) < spaceReal - p := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    linarith
  have h1s : (0 : ℝ) ≤ 1 - 1 / spaceReal := by
    have hge : (1 : ℝ) ≤ spaceReal := by
      unfold spaceReal
      exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ digestBits)
    rw [sub_nonneg, div_le_one hsp]
    exact hge
  have hp1 : (0 : ℝ) ≤ (spaceReal - p - 1) / (spaceReal - p) := by
    by_cases hr : r = 0
    · subst hr
      have : (p : ℝ) < spaceReal := by simpa using hb
      have hnat : p < 2 ^ digestBits := by
        have : (p : ℝ) < (2 ^ digestBits : ℕ) := by simpa [spaceReal] using this
        exact_mod_cast this
      have : (p : ℝ) + 1 ≤ spaceReal := by
        unfold spaceReal; exact_mod_cast (Nat.succ_le_of_lt hnat)
      exact div_nonneg (by linarith) hpos.le
    · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hr
      exact div_nonneg (by linarith) hpos.le
  have hfresh : (1 : ℝ≥0∞) - 1 / space = ENNReal.ofReal (1 - 1 / spaceReal) := by
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_div_of_pos hsp,
      ENNReal.ofReal_one]
    congr 1
    unfold space spaceReal
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hp1_eq : 1 - 1 / (spaceReal - p) = (spaceReal - p - 1) / (spaceReal - p) := by
    field_simp [hpos.ne']
  rw [hp1_eq, hfresh, ← ENNReal.ofReal_mul hp1, ← ENNReal.ofReal_pow (mul_nonneg hp1 h1s)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h1s r)
  have hbern : 1 + (r : ℝ) * (-(1 / (spaceReal - p))) ≤ (1 + -(1 / (spaceReal - p))) ^ r := by
    apply one_add_mul_le_pow
    have hge1 : (1 : ℝ) ≤ spaceReal - p := by
      have : (p : ℝ) < (2 ^ digestBits : ℕ) := by
        have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
        simpa [spaceReal] using (by linarith : (p : ℝ) < spaceReal)
      have hnat : p < 2 ^ digestBits := by exact_mod_cast this
      unfold spaceReal
      have : p + 1 ≤ 2 ^ digestBits := Nat.succ_le_of_lt hnat
      have : (p : ℝ) + 1 ≤ (2 ^ digestBits : ℕ) := by exact_mod_cast this
      push_cast at this
      linarith
    have : 1 / (spaceReal - p) ≤ 1 := by rw [div_le_one hpos]; exact hge1
    linarith
  have heq1 : 1 + (r : ℝ) * (-(1 / (spaceReal - p))) = (spaceReal - p - r) / (spaceReal - p) := by
    field_simp [hpos.ne']; ring
  have heq2 : 1 + -(1 / (spaceReal - p)) = (spaceReal - p - 1) / (spaceReal - p) := by
    field_simp [hpos.ne']; ring
  rw [heq1, heq2] at hbern
  exact hbern

theorem mul_min_ennreal (c a b : ℝ≥0∞) : c * min a b = min (c * a) (c * b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (mul_le_mul_right h c)]
  · rw [min_eq_right h, min_eq_right (mul_le_mul_right h c)]

theorem bellmanA_probe (p r : ℕ) (u : ℝ≥0∞) (hb : (p + r + 1 : ℝ) < spaceReal) :
    bellmanA p (r + 1) u ≤ probeFactor p * (1 - 1 / space) * bellmanA (p + 1) r u := by
  unfold bellmanA
  rw [mul_min_ennreal]
  refine le_min ?_ ?_
  · calc min (budget p (r + 1)) (u ^ (r + 1)) ≤ budget p (r + 1) := min_le_left _ _
      _ = probeFactor p * (1 - 1 / space) * budget (p + 1) r := budget_probe p r hb
  · set f := probeFactor p * (1 - 1 / space) with hf
    rcases le_total u f with huf | hfu
    · calc min (budget p (r + 1)) (u ^ (r + 1)) ≤ u ^ (r + 1) := min_le_right _ _
        _ = u * u ^ r := pow_succ' u r
        _ ≤ f * u ^ r := mul_le_mul_left huf _
    · have hle : budget p (r + 1) ≤ f ^ (r + 1) := by
        have hb' : (p : ℝ) + ((r + 1 : ℕ) : ℝ) < spaceReal := by push_cast; linarith
        exact budget_le_probeFactor_mul_fresh_pow p (r + 1) hb'
      calc min (budget p (r + 1)) (u ^ (r + 1)) ≤ budget p (r + 1) := min_le_left _ _
        _ ≤ f ^ (r + 1) := hle
        _ = f * f ^ r := pow_succ' f r
        _ ≤ f * u ^ r := mul_le_mul_right (pow_le_pow_left' hfu r) _

/-! ### Digest step for `bellmanA` (log-concavity of `budget`) -/

theorem budget_step_ratio_pow_le (p r : ℕ) (hb : (p + r + 1 : ℝ) < spaceReal) :
    ((spaceReal - p - r - 1) / (spaceReal - p - r)) ^ r ≤ (spaceReal - p - r) / (spaceReal - p) := by
  have hden0 : (0 : ℝ) < spaceReal - p - r := by linarith
  have hdenp : (0 : ℝ) < spaceReal - p := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    linarith
  -- Induction on r: prove for all k ≤ r, ((N - p - r - 1)/(N - p - r))^k ≤ (N - p - k)/(N - p)
  suffices h : ∀ k : ℕ, k ≤ r →
      ((spaceReal - p - r - 1) / (spaceReal - p - r)) ^ k ≤ (spaceReal - p - k) / (spaceReal - p) by
    exact h r le_rfl
  intro k hk
  induction k with
  | zero => simp [div_self hdenp.ne']
  | succ k ih =>
      have hk' : k ≤ r := Nat.le_of_succ_le hk
      have hih := ih hk'
      have hk1 : (k : ℝ) + 1 ≤ r := by exact_mod_cast hk
      have hposk : (0 : ℝ) < spaceReal - p - k := by linarith
      have hfac0 : (0 : ℝ) ≤ (spaceReal - p - r - 1) / (spaceReal - p - r) :=
        div_nonneg (by linarith) hden0.le
      have hfac_le : (spaceReal - p - r - 1) / (spaceReal - p - r) ≤
          (spaceReal - p - (k + 1 : ℕ)) / (spaceReal - p - k) := by
        rw [div_le_div_iff₀ hden0 hposk]
        push_cast
        nlinarith
      calc ((spaceReal - p - r - 1) / (spaceReal - p - r)) ^ (k + 1)
          = ((spaceReal - p - r - 1) / (spaceReal - p - r)) ^ k *
              ((spaceReal - p - r - 1) / (spaceReal - p - r)) := pow_succ _ k
        _ ≤ ((spaceReal - p - k) / (spaceReal - p)) *
              ((spaceReal - p - (k + 1 : ℕ)) / (spaceReal - p - k)) := by
            apply mul_le_mul hih hfac_le hfac0
            exact div_nonneg hposk.le hdenp.le
        _ = (spaceReal - p - (k + 1 : ℕ)) / (spaceReal - p) := by
            field_simp [hposk.ne', hdenp.ne']

theorem bellmanA_digest (p r : ℕ) (u : ℝ≥0∞) (hb : (p + r + 1 : ℝ) < spaceReal) :
    bellmanA p (r + 1) u ≤ u * bellmanA p r u := by
  unfold bellmanA
  rw [mul_min_ennreal]
  refine le_min ?_ ?_
  · rcases le_total (budget p (r + 1)) (u * budget p r) with hle | hge
    · exact (min_le_left _ _).trans hle
    · -- Since u * budget p r ≤ budget p (r + 1), u ≤ ratio, so u^r ≤ budget p r!
      have hu_le : u ≤ ENNReal.ofReal (((spaceReal - p - r - 1) / (spaceReal - p - r)) * (1 - 1 / spaceReal)) := by
        have hpos1 : (0 : ℝ) < spaceReal - p - r := by linarith
        have hposp : (0 : ℝ) < spaceReal - p := by
          have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
          linarith
        have h1s_pos : (0 : ℝ) < 1 - 1 / spaceReal := by
          have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
          have hgt1 : (1 : ℝ) < spaceReal := by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
          rw [sub_pos, div_lt_one hsp]
          exact hgt1
        have hbud_pos : (0 : ℝ) < ((spaceReal - p - r) / (spaceReal - p)) * (1 - 1 / spaceReal) ^ r := by
          positivity
        have hbud_ne0 : budget p r ≠ 0 := by
          unfold budget
          exact (ENNReal.ofReal_pos.2 hbud_pos).ne'
        have hbud_netop : budget p r ≠ ⊤ := ENNReal.ofReal_ne_top
        have hmul_eq : ENNReal.ofReal (((spaceReal - p - r - 1) / (spaceReal - p - r)) * (1 - 1 / spaceReal)) *
            budget p r = budget p (r + 1) := by
          unfold budget
          rw [← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (by linarith) hpos1.le) h1s_pos.le)]
          congr 1
          rw [pow_succ]
          push_cast
          field_simp [hpos1.ne', hposp.ne']
          ring
        rw [← hmul_eq] at hge
        exact (ENNReal.mul_le_mul_iff_left hbud_ne0 hbud_netop).1 hge
      have hpow_le : u ^ r ≤ budget p r := by
        have hpos1 : (0 : ℝ) < spaceReal - p - r := by linarith
        have h1s_nonneg : (0 : ℝ) ≤ 1 - 1 / spaceReal := by
          have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
          have hgt1 : (1 : ℝ) < spaceReal := by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
          rw [sub_nonneg, div_le_one hsp]; linarith
        have hfac0 : (0 : ℝ) ≤ ((spaceReal - p - r - 1) / (spaceReal - p - r)) * (1 - 1 / spaceReal) :=
          mul_nonneg (div_nonneg (by linarith) hpos1.le) h1s_nonneg
        calc u ^ r ≤ (ENNReal.ofReal (((spaceReal - p - r - 1) / (spaceReal - p - r)) * (1 - 1 / spaceReal))) ^ r :=
              pow_le_pow_left' hu_le r
          _ = ENNReal.ofReal ((((spaceReal - p - r - 1) / (spaceReal - p - r)) * (1 - 1 / spaceReal)) ^ r) :=
              (ENNReal.ofReal_pow hfac0 r).symm
          _ ≤ budget p r := by
              unfold budget
              apply ENNReal.ofReal_le_ofReal
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_right (budget_step_ratio_pow_le p r hb) (pow_nonneg h1s_nonneg r)
      calc min (budget p (r + 1)) (u ^ (r + 1)) ≤ u ^ (r + 1) := min_le_right _ _
        _ = u * u ^ r := pow_succ' u r
        _ ≤ u * budget p r := mul_le_mul_right hpow_le u
  · calc min (budget p (r + 1)) (u ^ (r + 1)) ≤ u ^ (r + 1) := min_le_right _ _
      _ = u * u ^ r := pow_succ' u r

/-! ### Digest surplus monotonicity in `p` -/

theorem budget_digest_surplus_mono_p (p r : ℕ) (P : ℝ≥0∞) (hP : P ≤ 1)
    (hb : (p + r + 1 : ℝ) < spaceReal) :
    (1 - P) * budget 0 r - budget 0 (r + 1) ≤ (1 - P) * budget p r - budget p (r + 1) := by
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hPnt : P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hP
  have hP0 : (0 : ℝ) ≤ P.toReal := ENNReal.toReal_nonneg
  have hP1 : P.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using hP)
  have h1P : (1 : ℝ≥0∞) - P = ENNReal.ofReal (1 - P.toReal) := by
    rw [ENNReal.ofReal_sub _ hP0, ENNReal.ofReal_one, ENNReal.ofReal_toReal hPnt]
  have h1s : (0 : ℝ) ≤ 1 - 1 / spaceReal := by
    have hgt1 : (1 : ℝ) < spaceReal := by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p), (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    rw [sub_nonneg, div_le_one hsp]; linarith
  have hposp : (0 : ℝ) < spaceReal - p := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    linarith
  have hpos0 : (0 : ℝ) ≤ (spaceReal - (0 : ℕ) - r) / (spaceReal - (0 : ℕ)) * (1 - 1 / spaceReal) ^ r := by
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    rw [Nat.cast_zero, sub_zero]
    exact mul_nonneg (div_nonneg (by linarith) hsp.le) (pow_nonneg h1s r)
  have hposp_b : (0 : ℝ) ≤ (spaceReal - p - r) / (spaceReal - p) * (1 - 1 / spaceReal) ^ r :=
    mul_nonneg (div_nonneg (by linarith) hposp.le) (pow_nonneg h1s r)
  have hpos0_s : (0 : ℝ) ≤ (spaceReal - (0 : ℕ) - (r + 1 : ℕ)) / (spaceReal - (0 : ℕ)) * (1 - 1 / spaceReal) ^ (r + 1) := by
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    rw [Nat.cast_zero, sub_zero]
    push_cast
    exact mul_nonneg (div_nonneg (by linarith) hsp.le) (pow_nonneg h1s (r + 1))
  have hposp_s : (0 : ℝ) ≤ (spaceReal - p - (r + 1 : ℕ)) / (spaceReal - p) * (1 - 1 / spaceReal) ^ (r + 1) := by
    push_cast
    exact mul_nonneg (div_nonneg (by linarith) hposp.le) (pow_nonneg h1s (r + 1))
  rw [h1P]
  unfold budget
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_sub _ hpos0_s, ← ENNReal.ofReal_sub _ hposp_s]
  apply ENNReal.ofReal_le_ofReal
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  rw [Nat.cast_zero, sub_zero]
  have hdiff : ((1 - P.toReal) * ((spaceReal - p - r) / (spaceReal - p) * (1 - 1 / spaceReal) ^ r) -
        (spaceReal - p - (r + 1 : ℕ)) / (spaceReal - p) * (1 - 1 / spaceReal) ^ (r + 1)) -
      ((1 - P.toReal) * ((spaceReal - r) / spaceReal * (1 - 1 / spaceReal) ^ r) -
        (spaceReal - (r + 1 : ℕ)) / spaceReal * (1 - 1 / spaceReal) ^ (r + 1)) =
      (1 - 1 / spaceReal) ^ r * (p / (spaceReal * (spaceReal - p))) *
        ((spaceReal - r - 1) / spaceReal + r * P.toReal) := by
    rw [pow_succ]
    push_cast
    field_simp [hsp.ne', hposp.ne']
    ring
  have hnonneg : (0 : ℝ) ≤ (1 - 1 / spaceReal) ^ r * (p / (spaceReal * (spaceReal - p))) *
      ((spaceReal - r - 1) / spaceReal + r * P.toReal) := by
    apply mul_nonneg
    · apply mul_nonneg (pow_nonneg h1s r)
      exact div_nonneg hp0 (mul_nonneg hsp.le hposp.le)
    · exact add_nonneg (div_nonneg (by linarith) hsp.le) (mul_nonneg hr0 hP0)
  linarith

/-! ### Exact delayed-arming bonus `bellmanDelta` -/

theorem budget_anti_p (p r : ℕ) (hb : (p + r : ℝ) < spaceReal) :
    budget p r ≤ budget 0 r := by
  unfold budget
  apply ENNReal.ofReal_le_ofReal
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hposp : (0 : ℝ) < spaceReal - p := by
    have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    linarith
  have h1s : (0 : ℝ) ≤ 1 - 1 / spaceReal := by
    have hgt1 : (1 : ℝ) ≤ spaceReal := by
      unfold spaceReal; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ digestBits)
    rw [sub_nonneg, div_le_one hsp]; exact hgt1
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg h1s r)
  rw [Nat.cast_zero, sub_zero, div_le_div_iff₀ hposp hsp]
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  nlinarith

/-- Surplus released by `budget 0` on a digest query when `(1 - P)^r > budget 0 r`. -/
noncomputable def digestSurplus (r : ℕ) (P : ℝ≥0∞) : ℝ≥0∞ :=
  if (1 - P) ^ r ≤ budget 0 r then 0 else (1 - P) * budget 0 r - budget 0 (r + 1)

theorem digestSurplus_anti (r : ℕ) {P P' : ℝ≥0∞} (hP : P ≤ P') :
    digestSurplus r P' ≤ digestSurplus r P := by
  unfold digestSurplus
  have hpow : (1 - P') ^ r ≤ (1 - P) ^ r := pow_le_pow_left' (tsub_le_tsub_left hP 1) r
  by_cases h1 : (1 - P') ^ r ≤ budget 0 r
  · rw [ite_eq_left h1]; exact bot_le
  · rw [ite_eq_right h1]
    have h2 : ¬(1 - P) ^ r ≤ budget 0 r := fun h => h1 (hpow.trans h)
    rw [ite_eq_right h2]
    exact tsub_le_tsub_right (mul_le_mul_left (tsub_le_tsub_left hP 1) _) _

theorem digestSurplus_le_raw (r : ℕ) (P : ℝ≥0∞) :
    digestSurplus r P ≤ (1 - P) * budget 0 r - budget 0 (r + 1) := by
  unfold digestSurplus
  split_ifs
  · exact bot_le
  · exact le_rfl

/-- Exact Bellman delayed-arming bonus at `r` remaining paid queries, cover rate `P`, and strict
near-cover rate `C` (so total near-or-cover rate is `P + C`).
It simultaneously satisfies:
1. Step-size cap `s_cap * ν` (for `IsA`, `IsB`, and unarmed `IsFleafIn`),
2. WOTS `IsEnc` arming recurrence `B_min * ν + (1 - neighborBound * ν) * δ`,
3. Free-roll `IsMsgInput` recurrence `digestSurplus r P + (1 - (P + C)) * δ`. -/
noncomputable def bellmanDelta (s_cap B_min : ℝ≥0∞) : ℕ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞
  | 0, _, _ => 0
  | r + 1, P, C =>
      let prev := bellmanDelta s_cap B_min r P C
      min (prev + s_cap * ν)
        (min (B_min * ν + (1 - ((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν) * prev)
          (digestSurplus r P + (1 - (P + C)) * prev))

theorem bellmanDelta_zero (s_cap B_min P C : ℝ≥0∞) :
    bellmanDelta s_cap B_min 0 P C = 0 := rfl

theorem bellmanDelta_anti (s_cap B_min : ℝ≥0∞) :
    ∀ (r : ℕ) {P P' C C' : ℝ≥0∞}, P ≤ P' → C ≤ C' →
      bellmanDelta s_cap B_min r P' C' ≤ bellmanDelta s_cap B_min r P C
  | 0, _, _, _, _, _, _ => le_rfl
  | r + 1, P, P', C, C', hP, hC => by
      have ih := bellmanDelta_anti s_cap B_min r hP hC
      simp only [bellmanDelta]
      refine min_le_min (add_le_add ih le_rfl) (min_le_min (add_le_add le_rfl (mul_le_mul_right ih _)) ?_)
      exact add_le_add (digestSurplus_anti r hP) (mul_le_mul' (tsub_le_tsub_left (add_le_add hP hC) 1) ih)

theorem bellmanDelta_step_le_cap (s_cap B_min : ℝ≥0∞) (r : ℕ) (P C : ℝ≥0∞) :
    bellmanDelta s_cap B_min (r + 1) P C ≤ bellmanDelta s_cap B_min r P C + s_cap * ν :=
  min_le_left _ _

theorem bellmanDelta_step_le_enc (s_cap B_min : ℝ≥0∞) (r : ℕ) (P C : ℝ≥0∞) :
    bellmanDelta s_cap B_min (r + 1) P C ≤
      B_min * ν + (1 - ((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν) * bellmanDelta s_cap B_min r P C :=
  (min_le_right _ _).trans (min_le_left _ _)

theorem bellmanDelta_step_le_digest (s_cap B_min : ℝ≥0∞) (r : ℕ) (P C : ℝ≥0∞) :
    bellmanDelta s_cap B_min (r + 1) P C ≤
      digestSurplus r P + (1 - (P + C)) * bellmanDelta s_cap B_min r P C :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem budget_add_bellmanDelta_le_one (s_cap B_min : ℝ≥0∞) (P C : ℝ≥0∞) :
    ∀ r : ℕ, (r : ℝ) < spaceReal → budget 0 r + bellmanDelta s_cap B_min r P C ≤ 1
  | 0, hr => by
      rw [bellmanDelta_zero, add_zero]
      exact budget_le_one 0 0 (by simpa using hr)
  | r + 1, hr => by
      have hih := budget_add_bellmanDelta_le_one s_cap B_min P C r (by push_cast at hr; linarith)
      have hstep := (bellmanDelta_step_le_digest s_cap B_min r P C).trans
        (add_le_add (digestSurplus_le_raw r P) le_rfl)
      have h1PC : 1 - (P + C) ≤ 1 - P := tsub_le_tsub_left le_self_add 1
      calc budget 0 (r + 1) + bellmanDelta s_cap B_min (r + 1) P C
          ≤ budget 0 (r + 1) + (((1 - P) * budget 0 r - budget 0 (r + 1)) +
              (1 - (P + C)) * bellmanDelta s_cap B_min r P C) := add_le_add le_rfl hstep
        _ = (budget 0 (r + 1) + ((1 - P) * budget 0 r - budget 0 (r + 1))) +
              (1 - (P + C)) * bellmanDelta s_cap B_min r P C := by rw [add_assoc]
        _ ≤ max (budget 0 (r + 1)) ((1 - P) * budget 0 r) +
              (1 - P) * bellmanDelta s_cap B_min r P C := by
            refine add_le_add ?_ (mul_le_mul_left h1PC _)
            rcases le_total (budget 0 (r + 1)) ((1 - P) * budget 0 r) with hle | hge
            · rw [add_tsub_cancel_of_le hle, max_eq_right hle]
            · rw [tsub_eq_zero_of_le hge, add_zero, max_eq_left hge]
        _ ≤ budget 0 r + bellmanDelta s_cap B_min r P C := by
            refine add_le_add ?_ (mul_le_of_le_one_left' tsub_le_self)
            refine max_le ?_ (mul_le_of_le_one_left' tsub_le_self)
            exact budget_succ_le 0 r (by push_cast at hr ⊢; linarith)
        _ ≤ 1 := hih

theorem bellmanDelta_le_one (s_cap B_min P C : ℝ≥0∞) (r : ℕ) (hr : (r : ℝ) < spaceReal) :
    bellmanDelta s_cap B_min r P C ≤ 1 :=
  le_add_self.trans (budget_add_bellmanDelta_le_one s_cap B_min P C r hr)

/-- Combined Bellman digest step: `I_cov * A + I_both * δ` is a submartingale on a fresh digest query! -/
theorem bellman_digest_step (s_cap B_min : ℝ≥0∞) (p r : ℕ) (P C : ℝ≥0∞)
    (hP : P ≤ 1) (hb : (p + r + 1 : ℝ) < spaceReal)
    (I_cov I_both : ℝ≥0∞) (hI : I_both ≤ I_cov) :
    I_cov * bellmanA p (r + 1) (1 - P) + I_both * bellmanDelta s_cap B_min (r + 1) P C ≤
      I_cov * (1 - P) * bellmanA p r (1 - P) + I_both * (1 - (P + C)) * bellmanDelta s_cap B_min r P C := by
  have hA := bellmanA_digest p r (1 - P) hb
  rcases le_total ((1 - P) ^ r) (budget p r) with hpow | hbud
  · have h0 : (1 - P) ^ r ≤ budget 0 r :=
      hpow.trans (budget_anti_p p r (by linarith))
    have hds : digestSurplus r P = 0 := by unfold digestSurplus; rw [ite_eq_left h0]
    have hdel := bellmanDelta_step_le_digest s_cap B_min r P C
    rw [hds, zero_add] at hdel
    calc I_cov * bellmanA p (r + 1) (1 - P) + I_both * bellmanDelta s_cap B_min (r + 1) P C
        ≤ I_cov * ((1 - P) * bellmanA p r (1 - P)) +
            I_both * ((1 - (P + C)) * bellmanDelta s_cap B_min r P C) :=
          add_le_add (mul_le_mul_right hA _) (mul_le_mul_right hdel _)
      _ = _ := by ring
  · have hAr : bellmanA p r (1 - P) = budget p r := min_eq_left hbud
    have hAs : bellmanA p (r + 1) (1 - P) ≤ budget p (r + 1) := min_le_left _ _
    have hsurp : digestSurplus r P ≤ (1 - P) * budget p r - budget p (r + 1) :=
      (digestSurplus_le_raw r P).trans (budget_digest_surplus_mono_p p r P hP hb)
    have hdel := bellmanDelta_step_le_digest s_cap B_min r P C
    rcases le_total (budget p (r + 1)) ((1 - P) * budget p r) with hle | hge
    · calc I_cov * bellmanA p (r + 1) (1 - P) + I_both * bellmanDelta s_cap B_min (r + 1) P C
          ≤ I_cov * budget p (r + 1) + I_both * (digestSurplus r P +
              (1 - (P + C)) * bellmanDelta s_cap B_min r P C) :=
            add_le_add (mul_le_mul_right hAs _) (mul_le_mul_right hdel _)
        _ ≤ I_cov * budget p (r + 1) + (I_cov * ((1 - P) * budget p r - budget p (r + 1)) +
              I_both * (1 - (P + C)) * bellmanDelta s_cap B_min r P C) := by
            rw [mul_add, ← mul_assoc]
            exact add_le_add le_rfl (add_le_add (mul_le_mul' hI hsurp) le_rfl)
        _ = I_cov * (budget p (r + 1) + ((1 - P) * budget p r - budget p (r + 1))) +
              I_both * (1 - (P + C)) * bellmanDelta s_cap B_min r P C := by ring
        _ = I_cov * (1 - P) * bellmanA p r (1 - P) + I_both * (1 - (P + C)) * bellmanDelta s_cap B_min r P C := by
            rw [add_tsub_cancel_of_le hle, hAr]; ring
    · have h0 : digestSurplus r P = 0 :=
        le_antisymm (hsurp.trans (tsub_eq_zero_of_le hge).le) bot_le
      rw [h0, zero_add] at hdel
      calc I_cov * bellmanA p (r + 1) (1 - P) + I_both * bellmanDelta s_cap B_min (r + 1) P C
          ≤ I_cov * ((1 - P) * bellmanA p r (1 - P)) +
              I_both * ((1 - (P + C)) * bellmanDelta s_cap B_min r P C) :=
            add_le_add (mul_le_mul_right hA _) (mul_le_mul_right hdel _)
        _ = _ := by ring

/-! ### Additional Bellman inequalities for `RouteBellman` -/

theorem budget_zero_le_budget_of_add_le {p r x : ℕ} (hle : p + r ≤ x) (hx : (x : ℝ) < spaceReal) :
    budget 0 x ≤ budget p r := by
  unfold budget
  apply ENNReal.ofReal_le_ofReal
  have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
  have hposp : (0 : ℝ) < spaceReal - p := by
    have : (p : ℝ) ≤ x := by exact_mod_cast (Nat.le_add_right p r).trans hle
    linarith
  have h1s : (0 : ℝ) ≤ 1 - 1 / spaceReal := by
    have hgt1 : (1 : ℝ) ≤ spaceReal := by unfold spaceReal; exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ digestBits)
    rw [sub_nonneg, div_le_one hsp]; exact hgt1
  have h1s_le1 : 1 - 1 / spaceReal ≤ 1 := by linarith [div_nonneg zero_le_one hsp.le]
  have hr_le_x : r ≤ x := (Nat.le_add_left r p).trans hle
  have hpow : (1 - 1 / spaceReal) ^ x ≤ (1 - 1 / spaceReal) ^ r :=
    pow_le_pow_of_le_one h1s h1s_le1 hr_le_x
  have hfrac : (spaceReal - (0 : ℕ) - x) / (spaceReal - (0 : ℕ)) ≤ (spaceReal - p - r) / (spaceReal - p) := by
    rw [Nat.cast_zero, sub_zero, div_le_div_iff₀ hsp hposp]
    have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    have hpr : (p : ℝ) + r ≤ x := by exact_mod_cast hle
    nlinarith
  exact mul_le_mul hfrac hpow (pow_nonneg h1s x) (div_nonneg (by
    have hpr : (p : ℝ) + r ≤ x := by exact_mod_cast hle
    linarith) hposp.le)

theorem pow_le_budget_zero_of_succ {r : ℕ} {u : ℝ≥0∞} (hb : (r + 1 : ℝ) < spaceReal)
    (h : u ^ (r + 1) ≤ budget 0 (r + 1)) : u ^ r ≤ budget 0 r := by
  by_cases hr : r = 0
  · subst hr
    rw [pow_zero]
    have h0 : budget 0 0 = 1 := by
      unfold budget
      have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
      simp [div_self hsp.ne']
    rw [h0]
  · by_contra hgt
    push Not at hgt
    have hsp : (0 : ℝ) < spaceReal := spaceReal_pos
    have hpos1 : (0 : ℝ) < spaceReal - r := by linarith
    have h1s : (0 : ℝ) < 1 - 1 / spaceReal := by
      have hgt1 : (1 : ℝ) < spaceReal := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      rw [sub_pos, div_lt_one hsp]; exact hgt1
    have hbud_pos : (0 : ℝ) < ((spaceReal - r) / spaceReal) * (1 - 1 / spaceReal) ^ r := by positivity
    have hbud_ne0 : budget 0 r ≠ 0 := by
      unfold budget
      have hEq : (spaceReal - (0 : ℕ) - r) / (spaceReal - (0 : ℕ)) * (1 - 1 / spaceReal) ^ r =
          (spaceReal - r) / spaceReal * (1 - 1 / spaceReal) ^ r := by simp
      rw [hEq]; exact (ENNReal.ofReal_pos.2 hbud_pos).ne'
    have hbud_netop : budget 0 r ≠ ⊤ := ENNReal.ofReal_ne_top
    have hmul_eq : ENNReal.ofReal (((spaceReal - r - 1) / (spaceReal - r)) * (1 - 1 / spaceReal)) *
        budget 0 r = budget 0 (r + 1) := by
      unfold budget
      rw [← ENNReal.ofReal_mul (mul_nonneg (div_nonneg (by linarith) hpos1.le) h1s.le)]
      congr 1; rw [pow_succ]; push_cast; field_simp [hpos1.ne', hsp.ne']; ring
    have hu_lt : u < ENNReal.ofReal (((spaceReal - r - 1) / (spaceReal - r)) * (1 - 1 / spaceReal)) := by
      by_contra hge
      push Not at hge
      have h1 : budget 0 (r + 1) < u ^ (r + 1) := by
        rw [← hmul_eq, pow_succ']
        calc ENNReal.ofReal _ * budget 0 r ≤ u * budget 0 r := mul_le_mul_left hge _
          _ < u * u ^ r := by
              have hu0 : u ≠ 0 := by
                intro h0; rw [h0, zero_pow hr] at hgt; exact not_lt_of_ge bot_le hgt
              have hunt : u ≠ ⊤ := by
                intro ht; rw [ht, top_pow (Nat.succ_ne_zero r)] at h
                exact ENNReal.ofReal_ne_top (top_unique h)
              exact ENNReal.mul_lt_mul_right hu0 hunt hgt
      exact not_lt_of_ge h h1
    have hfac0 : (0 : ℝ) ≤ ((spaceReal - r - 1) / (spaceReal - r)) * (1 - 1 / spaceReal) :=
      mul_nonneg (div_nonneg (by linarith) hpos1.le) h1s.le
    have hpow_le : u ^ r ≤ budget 0 r := by
      calc u ^ r ≤ (ENNReal.ofReal (((spaceReal - r - 1) / (spaceReal - r)) * (1 - 1 / spaceReal))) ^ r :=
            pow_le_pow_left' hu_lt.le r
        _ = ENNReal.ofReal ((((spaceReal - r - 1) / (spaceReal - r)) * (1 - 1 / spaceReal)) ^ r) :=
            (ENNReal.ofReal_pow hfac0 r).symm
        _ ≤ budget 0 r := by
            unfold budget
            apply ENNReal.ofReal_le_ofReal
            rw [mul_pow, Nat.cast_zero, sub_zero]
            have hr0 := budget_step_ratio_pow_le 0 r (by simpa using hb)
            rw [Nat.cast_zero, sub_zero] at hr0
            exact mul_le_mul_of_nonneg_right hr0 (pow_nonneg h1s.le r)
    exact not_lt_of_ge hpow_le hgt

theorem bellmanDelta_eq_zero_of_pow_le_budget (s_cap B_min P C : ℝ≥0∞) :
    ∀ r : ℕ, (r : ℝ) < spaceReal → (1 - P) ^ r ≤ budget 0 r → bellmanDelta s_cap B_min r P C = 0
  | 0, _, _ => rfl
  | r + 1, hr, hpow => by
      have hr' : (r : ℝ) + 1 < spaceReal := by push_cast at hr; linarith
      have hprev_pow : (1 - P) ^ r ≤ budget 0 r := pow_le_budget_zero_of_succ hr' hpow
      have hprev : bellmanDelta s_cap B_min r P C = 0 :=
        bellmanDelta_eq_zero_of_pow_le_budget s_cap B_min P C r (by linarith) hprev_pow
      have hds : digestSurplus r P = 0 := by unfold digestSurplus; rw [ite_eq_left hprev_pow]
      have hle := bellmanDelta_step_le_digest s_cap B_min r P C
      rw [hds, hprev, mul_zero, add_zero] at hle
      exact le_antisymm hle bot_le

theorem budget_zero_le_bellmanA_of_delta_ne_zero (s_cap B_min P C : ℝ≥0∞) {p r x : ℕ}
    (hle : p + r + 1 ≤ x) (hx : (x : ℝ) < spaceReal)
    (hpos : bellmanDelta s_cap B_min (r + 1) P C ≠ 0) :
    budget 0 x ≤ bellmanA (p + 1) r (1 - P) ∧ budget 0 x ≤ bellmanA p r (1 - P) := by
  have hr1 : ((r + 1 : ℕ) : ℝ) < spaceReal := by
    have : (r + 1 : ℕ) ≤ x := by omega
    have : ((r + 1 : ℕ) : ℝ) ≤ x := by exact_mod_cast this
    linarith
  have hlt1 : budget 0 (r + 1) < (1 - P) ^ (r + 1) := by
    by_contra hle'
    push Not at hle'
    exact hpos (bellmanDelta_eq_zero_of_pow_le_budget s_cap B_min P C (r + 1) hr1 hle')
  have hlt0 : budget 0 r < (1 - P) ^ r := by
    by_contra hle0
    push Not at hle0
    have hprev : bellmanDelta s_cap B_min r P C = 0 :=
      bellmanDelta_eq_zero_of_pow_le_budget s_cap B_min P C r (by push_cast at hr1; linarith) hle0
    have hds : digestSurplus r P = 0 := by unfold digestSurplus; rw [ite_eq_left hle0]
    have hstep := bellmanDelta_step_le_digest s_cap B_min r P C
    rw [hds, hprev, mul_zero, add_zero] at hstep
    exact hpos (le_antisymm hstep bot_le)
  have hpx1 : (p + 1 + r : ℝ) < spaceReal := by
    have : ((p + 1 + r : ℕ) : ℝ) ≤ x := by exact_mod_cast (by omega : p + 1 + r ≤ x)
    push_cast at this; linarith
  have hpx0 : (p + r : ℝ) < spaceReal := by linarith
  have hb1 : bellmanA (p + 1) r (1 - P) = budget (p + 1) r :=
    min_eq_left ((budget_anti_p (p + 1) r (by push_cast; linarith)).trans hlt0.le)
  have hb0 : bellmanA p r (1 - P) = budget p r :=
    min_eq_left ((budget_anti_p p r hpx0).trans hlt0.le)
  rw [hb1, hb0]
  exact ⟨budget_zero_le_budget_of_add_le (by omega) hx, budget_zero_le_budget_of_add_le (by omega) hx⟩

theorem bellmanDelta_le_wots_cap (s_cap B_min P C : ℝ≥0∞)
    (hkν : ((neighborBound + 1 : ℕ) : ℝ≥0∞) * ν ≤ 1) :
    ∀ r : ℕ, bellmanDelta s_cap B_min r P C ≤ B_min / ((neighborBound + 1 : ℕ) : ℝ≥0∞)
  | 0 => bot_le
  | r + 1 => by
      have ih := bellmanDelta_le_wots_cap s_cap B_min P C hkν r
      set k : ℝ≥0∞ := ((neighborBound + 1 : ℕ) : ℝ≥0∞)
      have hk0 : k ≠ 0 := by simp [k]
      have hknt : k ≠ ⊤ := ENNReal.natCast_ne_top _
      calc bellmanDelta s_cap B_min (r + 1) P C
          ≤ B_min * ν + (1 - k * ν) * bellmanDelta s_cap B_min r P C :=
            bellmanDelta_step_le_enc s_cap B_min r P C
        _ ≤ B_min * ν + (1 - k * ν) * (B_min / k) := add_le_add le_rfl (mul_le_mul_right ih _)
        _ = (k * ν) * (B_min / k) + (1 - k * ν) * (B_min / k) := by
            congr 1
            rw [mul_comm k ν, mul_assoc, div_eq_mul_inv, mul_left_comm k B_min,
              ENNReal.mul_inv_cancel hk0 hknt, mul_one, mul_comm]
        _ = (k * ν + (1 - k * ν)) * (B_min / k) := (add_mul _ _ _).symm
        _ = B_min / k := by rw [add_tsub_cancel_of_le hkν, one_mul]

end leanSphincs.Security.Unified

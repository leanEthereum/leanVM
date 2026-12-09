module

public import LeanSphincs.Proof.SmallBudget.Closing
public import LeanSphincs.Proof.LargeBudget.HeavyRoute
public import LeanSphincs.Proof.Checkers.Levels

@[expose] public section

/-! The certificate of the large route with one heavy message: the heavy coin, the soundness of a heavy cover,
and of a chain of light covers, then heavy covers (`checkCoversHD_sound`). -/

open ENNReal NNReal

namespace leanSphincs.Security.H0

variable [Params]

open Concrete ForsPrice ForsPotential leanSphincs.Base.H0 leanSphincs.Base.Domination

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 512

/-! The checkers (`checkRateHD`, `checkCoverHD`, `checkCoversHD`, …) are defined in `Checkers/Levels.lean`. -/

/-! ### The heavy coin -/

/-- The identity mass of the group of a message, times `2^D`, with at most `q / 2` cached digests. -/
def denH (q : ℕ) : ℕ := 2 ^ digestBits - (q / 2 + (scanM - 1) * LmaxOf q)

/-- Coin probability of the scan signer with one heavy message at budget `q`. -/
noncomputable def wbarH (q : ℕ) : ℝ≥0∞ := ENNReal.ofReal ((2 * (scanM : ℝ) - 1) / (denH q : ℝ))

theorem fair_gen (C L : ℕ) (hq : C + (scanM - 1) * L + (2 * scanM - 1) ≤ 2 ^ digestBits) :
    FairS (ENNReal.ofReal ((2 * (scanM : ℝ) - 1) / ((2 ^ digestBits - (C + (scanM - 1) * L) : ℕ) : ℝ))) C L := by
  set den : ℕ := 2 ^ digestBits - (C + (scanM - 1) * L) with hdendef
  have hM : (1 : ℝ) ≤ (scanM : ℝ) := by exact_mod_cast scanM_pos
  have hD : den + (C + (scanM - 1) * L) = 2 ^ digestBits := by omega
  have hDge : 2 * scanM - 1 ≤ den := by omega
  have hDpos : (0 : ℝ) < (den : ℝ) := by
    have : 0 < den := by have := scanM_pos; omega
    exact_mod_cast this
  have hDr : (den : ℝ) = 2 ^ digestBits - ((C : ℝ) + ((scanM : ℝ) - 1) * (L : ℝ)) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) hD
    push_cast [Nat.cast_sub scanM_pos] at h
    linarith
  have hDger : 2 * (scanM : ℝ) - 1 ≤ (den : ℝ) := by
    have h : ((2 * scanM - 1 : ℕ) : ℝ) ≤ (den : ℝ) := by exact_mod_cast hDge
    have h2 : ((2 * scanM - 1 : ℕ) : ℝ) = 2 * (scanM : ℝ) - 1 := by
      rw [Nat.cast_sub (by have := scanM_pos; omega)]; push_cast; ring
    linarith
  refine ⟨?_, ?_⟩
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_one hDpos).2 hDger)
  · have hc : (Fintype.card Randomness : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 ^ digestBits) := by
      rw [GraphView.card_randomness, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      congr 1
      rw [← ENNReal.ofReal_natCast]
      congr 1
      norm_num
    have hl1 : (1 : ℝ≥0∞) - landing = ENNReal.ofReal (1 - 1 / (scanM : ℝ)) := by
      rw [landing_eq_M, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
    have hnat : ∀ n : ℕ, (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := fun n => (ENNReal.ofReal_natCast n).symm
    have h1M : (0 : ℝ) ≤ 1 - 1 / (scanM : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]; exact hM
    rw [hc, hl1, landing_eq_M, hnat C, hnat L]
    have hsub : (0 : ℝ) ≤ 1 / (scanM : ℝ) * ((C : ℝ) * (1 / 2 ^ digestBits)) +
        (L : ℝ) * (1 - 1 / (scanM : ℝ)) * (1 / 2 ^ digestBits) := by positivity
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add h1M (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_sub _ hsub, ← ENNReal.ofReal_mul (by
        apply div_nonneg _ hDpos.le; linarith)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hM0 : (scanM : ℝ) ≠ 0 := by linarith
    rw [hDr] at hDpos ⊢
    field_simp
    ring

theorem fair_ofH (q : ℕ) (h : q / 2 + (scanM - 1) * LmaxOf q + (2 * scanM - 1) ≤ 2 ^ digestBits) :
    FairS (wbarH q) (q / 2) (LmaxOf q) := fair_gen (q / 2) (LmaxOf q) h

theorem wbarH_le_one (q : ℕ) (h : q / 2 + (scanM - 1) * LmaxOf q + (2 * scanM - 1) ≤ 2 ^ digestBits) :
    wbarH q ≤ 1 := (fair_ofH q h).le_one

theorem landing_mul_wbarH (q : ℕ) :
    (landing * wbarH q).toReal = (2 - 1 / (scanM : ℝ)) / (denH q : ℝ) := by
  have hM : (1 : ℝ) ≤ (scanM : ℝ) := by exact_mod_cast scanM_pos
  have hD0 : (0 : ℝ) ≤ (denH q : ℝ) := Nat.cast_nonneg _
  unfold wbarH
  rw [landing_eq_M, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by
    apply mul_nonneg (by positivity); apply div_nonneg _ hD0; linarith)]
  have hM0 : (scanM : ℝ) ≠ 0 := by linarith
  by_cases hD : (denH q : ℝ) = 0
  · rw [hD]; simp
  · field_simp

theorem fair_cond_monoH {q q' : ℕ} (h : q ≤ q')
    (hq' : q' / 2 + (scanM - 1) * LmaxOf q' + (2 * scanM - 1) ≤ 2 ^ digestBits) :
    q / 2 + (scanM - 1) * LmaxOf q + (2 * scanM - 1) ≤ 2 ^ digestBits := by
  have := Nat.mul_le_mul_left (scanM - 1) (LmaxOf_mono h)
  omega

theorem denH_anti {q q' : ℕ} (h : q ≤ q') : denH q' ≤ denH q := by
  have := Nat.mul_le_mul_left (scanM - 1) (LmaxOf_mono h)
  unfold denH
  omega

/-! ### Soundness of the heavy cover -/

theorem denHBD_eq (H b : ℕ) (hH : totalHeight = H) (hb : subtreeHeight = b) (q : ℕ) :
    denHBD digestBits H b q = denH q := by
  unfold denHBD denH; rw [scanMb_eq H b hH hb, lmaxB_eq H b hH hb]

theorem fair_of_rateHD (H b N qtop : ℕ) (t : PoisT) (ht : checkRateHD digestBits H b N qtop t = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b)
    (q : ℕ) (hq : q ≤ qtop) : q / 2 + (scanM - 1) * LmaxOf q + (2 * scanM - 1) ≤ 2 ^ digestBits := by
  simp only [checkRateHD, Bool.and_eq_true, decide_eq_true_eq] at ht
  have h := ht.1
  rw [scanMb_eq H b hH hb, lmaxB_eq H b hH hb] at h
  exact fair_cond_monoH hq h

theorem rate_le_tableHD (H b N qtop : ℕ) (t : PoisT) (ht : checkRateHD digestBits H b N qtop t = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b)
    (hN : signatureLimit = N) (q : ℕ) (hq : q ≤ qtop) :
    ((signatureLimit + 1 : ℕ) : ℝ) / 2 ^ b + (q : ℝ) * (landing * wbarH q).toReal / 2 ^ b ≤ (t.mu : ℝ) := by
  have hft := fair_of_rateHD H b N qtop t ht hH hb qtop le_rfl
  simp only [checkRateHD, Bool.and_eq_true, decide_eq_true_eq] at ht
  have h2 := ht.2
  rw [scanMb_eq H b hH hb, denHBD_eq H b hH hb] at h2
  have h2' := (Rat.cast_le (K := ℝ)).mpr h2
  push_cast at h2'
  have hM : (1 : ℝ) ≤ (scanM : ℝ) := by exact_mod_cast scanM_pos
  have hDt : (0 : ℝ) < (denH qtop : ℝ) := by
    have : 0 < denH qtop := by unfold denH; have := scanM_pos; omega
    exact_mod_cast this
  have hDq : (denH qtop : ℝ) ≤ (denH q : ℝ) := by exact_mod_cast denH_anti hq
  have hcast : ((2 * scanM - 1 : ℕ) : ℝ) = 2 * (scanM : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := scanM_pos; omega)]; push_cast; ring
  rw [hcast] at h2'
  rw [landing_mul_wbarH q, hN]
  have hq' : (q : ℝ) ≤ (qtop : ℝ) := by exact_mod_cast hq
  have h2b : (0 : ℝ) < 2 ^ b := by positivity
  have hkey : (q : ℝ) * ((2 - 1 / (scanM : ℝ)) / (denH q : ℝ)) ≤
      (2 * (scanM : ℝ) - 1) * qtop / ((scanM : ℝ) * (denH qtop : ℝ)) := by
    have h1 : (2 - 1 / (scanM : ℝ)) / (denH q : ℝ) ≤ (2 - 1 / (scanM : ℝ)) / (denH qtop : ℝ) :=
      div_le_div_of_nonneg_left (by rw [sub_nonneg, div_le_iff₀ (by linarith)]; linarith) hDt hDq
    calc (q : ℝ) * ((2 - 1 / (scanM : ℝ)) / (denH q : ℝ)) ≤ (qtop : ℝ) * ((2 - 1 / (scanM : ℝ)) / (denH qtop : ℝ)) := by
          apply mul_le_mul hq' h1 _ (by positivity)
          apply div_nonneg _ (by linarith)
          rw [sub_nonneg, div_le_iff₀ (by linarith)]; linarith
      _ = _ := by
          have hM0 : (scanM : ℝ) ≠ 0 := by linarith
          field_simp
  have hNc : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  rw [hNc]
  calc ((N : ℝ) + 1) / 2 ^ b + (q : ℝ) * ((2 - 1 / (scanM : ℝ)) / (denH q : ℝ)) / 2 ^ b
      ≤ ((N : ℝ) + 1) / 2 ^ b + (2 * (scanM : ℝ) - 1) * qtop / ((scanM : ℝ) * (denH qtop : ℝ)) / 2 ^ b := by gcongr
    _ = ((N : ℝ) + 1) / 2 ^ b + (2 * (scanM : ℝ) - 1) * qtop / ((scanM : ℝ) * (denH qtop : ℝ) * 2 ^ b) := by
        rw [div_div]
    _ ≤ _ := h2'

theorem startExcessH_le_optD (H b k a N qtop : ℕ) (t : PoisT) (o : Opt)
    (hr : checkRateHD digestBits H b N qtop t = true) (ht : checkPT t = true)
    (ho : checkOptD digestBits H b k a t o = true) (hH : totalHeight = H) (hb : subtreeHeight = b)
    (hk : forsTrees = k) (ha : forsHeight = a) (hN : signatureLimit = N) (q : ℕ)
    (hq : q ≤ qtop) (β : ℝ≥0∞) (hβc : ENNReal.ofReal (o.cthr : ℝ) ≤ β) :
    ForsPotential.startExcessH (wbarH q) β q ≤ ENNReal.ofReal (o.B : ℝ) := by
  have h := hTermO_le_opt hH hb hk ha t o ht ho (wbarH q) landing
    (wbarH_le_one q (fair_of_rateHD H b N qtop t hr hH hb q hq))
    ForsPotential.landing_le_one
    (signatureLimit + 1) q (rate_le_tableHD H b N qtop t hr hH hb hN q hq) β hβc
  exact h

theorem fair_of_coverHD (H b k a K N qstart : ℕ) (cover : CoverW)
    (hcov : checkCoverHD digestBits H b k a K N qstart cover = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (q' : ℕ) (hq : q' ≤ cover.qtop) :
    q' / 2 + (scanM - 1) * LmaxOf q' + (2 * scanM - 1) ≤ 2 ^ digestBits := by
  simp only [checkCoverHD, Bool.and_eq_true, List.all_eq_true] at hcov
  exact fair_of_rateHD H b N cover.qtop cover.tab hcov.1.1.1 hH hb q' hq

end leanSphincs.Security.H0

namespace leanSphincs.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenReveal
  leanSphincs.Base.Domination
open HiddenBridge PotentialA

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

/-! ### A chain of light covers, then heavy covers -/

theorem checkCoversHeavyD_sound (D H b k a K N : ℕ) : ∀ (heavy : List H0.CoverW) (qstart : ℕ),
    checkCoversHeavyD D H b k a K N qstart heavy = true → ∀ q', qstart ≤ q' → q' + K < 2 ^ (D - 1) →
      ∃ c ∈ heavy, ∃ qs, H0.checkCoverHD D H b k a K N qs c = true ∧ qs ≤ q' ∧ q' ≤ c.qtop
  | [], qstart, h, q', h0, h1 => by
      simp only [checkCoversHeavyD, decide_eq_true_eq] at h
      omega
  | c :: rest, qstart, h, q', h0, h1 => by
      simp only [checkCoversHeavyD, Bool.and_eq_true] at h
      by_cases hq : q' ≤ c.qtop
      · exact ⟨c, List.mem_cons_self .., qstart, h.1, h0, hq⟩
      · obtain ⟨c', hc', hrest⟩ := checkCoversHeavyD_sound D H b k a K N rest (c.qtop + 1) h.2 q' (by omega) h1
        exact ⟨c', List.mem_cons_of_mem _ hc', hrest⟩

/-- Every level from `qstart` on with `q' + K < 2^(D - 1)` lies in a checked cover of the chain. -/
theorem checkCoversHD_sound (D H b k a K N : ℕ) (heavy : List H0.CoverW) :
    ∀ (light : List H0.CoverW) (qstart : ℕ),
    checkCoversHD D H b k a K N qstart light heavy = true → ∀ q', qstart ≤ q' →
      q' + K < 2 ^ (D - 1) →
      (∃ c ∈ light, ∃ qs, H0.checkCoverWD D H b k a K N qs c = true ∧ qs ≤ q' ∧ q' ≤ c.qtop) ∨
        (∃ c ∈ heavy, ∃ qs, H0.checkCoverHD D H b k a K N qs c = true ∧ qs ≤ q' ∧ q' ≤ c.qtop)
  | [], qstart, h, q', h0, h1 => Or.inr (checkCoversHeavyD_sound D H b k a K N heavy qstart h q' h0 h1)
  | c :: rest, qstart, h, q', h0, h1 => by
      simp only [checkCoversHD, Bool.and_eq_true] at h
      by_cases hq : q' ≤ c.qtop
      · exact Or.inl ⟨c, List.mem_cons_self .., qstart, h.1, h0, hq⟩
      · rcases checkCoversHD_sound D H b k a K N heavy rest (c.qtop + 1) h.2 q' (by omega) h1 with
          ⟨c', hc', hrest⟩ | hheavy
        · exact Or.inl ⟨c', List.mem_cons_of_mem _ hc', hrest⟩
        · exact Or.inr hheavy

end leanSphincs.Security.ForsPotential

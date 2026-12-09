module

public import LeanSphincs.Proof.CoverBound.HTermOptionJ
public import LeanSphincs.Proof.LargeBudget.Route

@[expose] public section

/-! Soundness of the parts of a cover of the large route at the weighted baseline `baselineW` (thresholds
`betaWQD`): the chain of entries, an entry, the fair coin and the table rate of the scan signer, and the option
of an entry. The checkers are those of `Proof/Checkers/` at `D = digestBits`; `Proof/Own/Covers.lean` bounds the
large-route term with them. -/

open ENNReal NNReal

namespace leanSphincs.Security.H0

variable [Params]

open Concrete ForsPrice leanSphincs.Base.H0 leanSphincs.Base.Domination

theorem chainFD_sound (D K N qtop : ℕ) (opts : List Opt) : ∀ (cover : List EntryF) (last : ℕ),
    chainFD D K N qtop opts last cover = true →
      ∀ q, last ≤ q → q ≤ qtop → ∃ e ∈ cover, e.1 ≤ q ∧ q ≤ e.2.1 ∧ checkEntryFD D K N opts e = true
  | [], last, h, q, hq, hq' => by
      simp only [chainFD, decide_eq_true_eq] at h
      omega
  | e :: rest, last, h, q, hq, hq' => by
      simp only [chainFD, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨he1, he2⟩, hrest⟩ := h
      by_cases hle : q ≤ e.2.1
      · exact ⟨e, List.mem_cons_self .., by omega, hle, he2⟩
      · obtain ⟨e', he', h1, h2, h3⟩ := chainFD_sound D K N qtop opts rest _ hrest q (by omega) hq'
        exact ⟨e', List.mem_cons_of_mem _ he', h1, h2, h3⟩

theorem checkEntryFD_sound {D K N : ℕ} {opts : List Opt} {e : EntryF} (h : checkEntryFD D K N opts e = true) :
    ∃ o ∈ opts, 2 * e.2.1 ≤ 2 ^ D ∧ o.cthr ≤ ForsPotential.betaWQD D e.2.1 ∧
      (e.2.1 : ℚ) * o.B + ((e.2.1 : ℚ) + K + N) / 2 ^ slackOf D ≤
        ((e.1 : ℚ) / 2 ^ D) ^ 2 + (K : ℚ) / 2 ^ (D - 1) := by
  unfold checkEntryFD at h
  rcases hget : opts[e.2.2]? with _ | o
  · rw [hget] at h; exact absurd h (by simp)
  · rw [hget] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨o, List.mem_of_getElem? hget, h.1.1, h.1.2, h.2⟩

theorem scanMb_eq (H b : ℕ) (hH : totalHeight = H) (hb : subtreeHeight = b) : scanMb H b = scanM := by
  unfold scanMb scanM; rw [hH, hb]

theorem lmaxB_eq (H b : ℕ) (hH : totalHeight = H) (hb : subtreeHeight = b) (q : ℕ) : lmaxB H b q = LmaxOf q := by
  unfold lmaxB LmaxOf; rw [scanMb_eq H b hH hb]

theorem denBD_eq (H b : ℕ) (hH : totalHeight = H) (hb : subtreeHeight = b) (q : ℕ) :
    denBD digestBits H b q = denOf q := by
  unfold denBD denOf; rw [scanMb_eq H b hH hb, lmaxB_eq H b hH hb]

theorem fair_of_rateD (H b N qtop : ℕ) (t : PoisT) (ht : checkRateD digestBits H b N qtop t = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b)
    (q : ℕ) (hq : q ≤ qtop) : q + 2 ^ 32 + (scanM - 1) * LmaxOf q + (2 * scanM - 1) ≤ 2 ^ digestBits := by
  simp only [checkRateD, Bool.and_eq_true, decide_eq_true_eq] at ht
  have h := ht.1
  rw [scanMb_eq H b hH hb, lmaxB_eq H b hH hb] at h
  exact fair_cond_mono hq h

theorem rate_le_tableFD (H b N qtop : ℕ) (t : PoisT) (ht : checkRateD digestBits H b N qtop t = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b)
    (hN : signatureLimit = N) (q : ℕ) (hq : q ≤ qtop) :
    (signatureLimit : ℝ) / 2 ^ b + (q : ℝ) * (landing * wbarOf q).toReal / 2 ^ b ≤ (t.mu : ℝ) := by
  have hfq := fair_of_rateD H b N qtop t ht hH hb q hq
  have hft := fair_of_rateD H b N qtop t ht hH hb qtop le_rfl
  simp only [checkRateD, Bool.and_eq_true, decide_eq_true_eq] at ht
  have h2 := ht.2
  rw [scanMb_eq H b hH hb, denBD_eq H b hH hb] at h2
  have h2' := (Rat.cast_le (K := ℝ)).mpr h2
  push_cast at h2'
  have hM : (1 : ℝ) ≤ (scanM : ℝ) := by exact_mod_cast scanM_pos
  have hDt : (0 : ℝ) < (denOf qtop : ℝ) := by
    have : 0 < denOf qtop := by unfold denOf; have := scanM_pos; omega
    exact_mod_cast this
  have hDq : (denOf qtop : ℝ) ≤ (denOf q : ℝ) := by exact_mod_cast denOf_anti hq
  have hcast : ((2 * scanM - 1 : ℕ) : ℝ) = 2 * (scanM : ℝ) - 1 := by
    rw [Nat.cast_sub (by have := scanM_pos; omega)]; push_cast; ring
  rw [hcast] at h2'
  rw [landing_mul_wbar q hfq, hN]
  have hq' : (q : ℝ) ≤ (qtop : ℝ) := by exact_mod_cast hq
  have h2b : (0 : ℝ) < 2 ^ b := by positivity
  have hkey : (q : ℝ) * ((2 - 1 / (scanM : ℝ)) / (denOf q : ℝ)) ≤
      (2 * (scanM : ℝ) - 1) * qtop / ((scanM : ℝ) * (denOf qtop : ℝ)) := by
    have h1 : (2 - 1 / (scanM : ℝ)) / (denOf q : ℝ) ≤ (2 - 1 / (scanM : ℝ)) / (denOf qtop : ℝ) :=
      div_le_div_of_nonneg_left (by rw [sub_nonneg, div_le_iff₀ (by linarith)]; linarith) hDt hDq
    calc (q : ℝ) * ((2 - 1 / (scanM : ℝ)) / (denOf q : ℝ)) ≤ (qtop : ℝ) * ((2 - 1 / (scanM : ℝ)) / (denOf qtop : ℝ)) := by
          apply mul_le_mul hq' h1 _ (by positivity)
          apply div_nonneg _ (by linarith)
          rw [sub_nonneg, div_le_iff₀ (by linarith)]; linarith
      _ = _ := by
          have hM0 : (scanM : ℝ) ≠ 0 := by linarith
          field_simp
  calc (N : ℝ) / 2 ^ b + (q : ℝ) * ((2 - 1 / (scanM : ℝ)) / (denOf q : ℝ)) / 2 ^ b
      ≤ (N : ℝ) / 2 ^ b + (2 * (scanM : ℝ) - 1) * qtop / ((scanM : ℝ) * (denOf qtop : ℝ)) / 2 ^ b := by gcongr
    _ = (N : ℝ) / 2 ^ b + (2 * (scanM : ℝ) - 1) * qtop / ((scanM : ℝ) * (denOf qtop : ℝ) * 2 ^ b) := by
        rw [div_div]
    _ ≤ _ := h2'

theorem startExcessO_le_optD (H b k a N qtop : ℕ) (t : PoisT) (o : Opt)
    (hr : checkRateD digestBits H b N qtop t = true) (ht : checkPT t = true)
    (ho : checkOptD digestBits H b k a t o = true) (hH : totalHeight = H) (hb : subtreeHeight = b)
    (hk : forsTrees = k) (ha : forsHeight = a) (hN : signatureLimit = N) (q : ℕ)
    (hq : q ≤ qtop) (β : ℝ≥0∞) (hβc : ENNReal.ofReal (o.cthr : ℝ) ≤ β) :
    ForsPotential.startExcessO (wbarOf q) β q ≤ ENNReal.ofReal (o.B : ℝ) := by
  have h := hTermO_le_opt hH hb hk ha t o ht ho (wbarOf q) landing
    (wbar_le_one q (fair_of_rateD H b N qtop t hr hH hb q hq)) ForsPotential.landing_le_one
    signatureLimit q (rate_le_tableFD H b N qtop t hr hH hb hN q hq) β hβc
  exact h

theorem one_sub_budget_eq (q : ℕ) : 1 - HiddenDebt.budget 0 q =
    ENNReal.ofReal (1 - (((2 : ℝ) ^ digestBits - 0 - q) / ((2 : ℝ) ^ digestBits - 0)) ^ 2) := by
  unfold HiddenDebt.budget HiddenDebt.spaceReal
  rw [Nat.cast_zero, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sq_nonneg _)]

theorem fair_of_coverD (H b k a K N qstart : ℕ) (cover : CoverW)
    (hcov : checkCoverWD digestBits H b k a K N qstart cover = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (q' : ℕ) (hq : q' ≤ cover.qtop) :
    q' + 2 ^ 32 + (scanM - 1) * LmaxOf q' + (2 * scanM - 1) ≤ 2 ^ digestBits := by
  simp only [checkCoverWD, Bool.and_eq_true, List.all_eq_true] at hcov
  exact fair_of_rateD H b N cover.qtop cover.tab hcov.1.1.1 hH hb q' hq

end leanSphincs.Security.H0

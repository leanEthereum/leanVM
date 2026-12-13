module

public import LeanSphincs.Proof.Certificates.Closing

@[expose] public section

/-! Soundness of the covers, for the cushion `K` of the checkers: a successful cover check bounds the
large-route term, with the slack `(x + K + N) / 2^(slackOf D)`, by `(x + K) / 2^(D - 1)` at every level `x` it
covers. The parts are in `LargeBudget/Covers.lean` and `Certificates/Closing.lean`. -/

open ENNReal NNReal

namespace leanSphincs.Security.H0

variable [Params]

open Concrete ForsPrice ForsPotential leanSphincs.Base.H0 leanSphincs.Base.Domination

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 512

theorem bound_of_entryX (K N : ℕ) (opts : List Opt) (hB : ∀ o ∈ opts, 0 ≤ o.B)
    (hN : signatureLimit = N) (e : EntryF)
    (he : checkEntryFD digestBits K N opts e = true) (q : ℕ) (hqa : e.1 ≤ q) (hqb : q ≤ e.2.1) (X : ℝ≥0∞)
    (hX : ∀ o ∈ opts, ENNReal.ofReal (o.cthr : ℝ) ≤ HiddenDebt.baselineW q → X ≤ ENNReal.ofReal (o.B : ℝ)) :
    (1 - HiddenDebt.budget 0 q) + (q : ℝ≥0∞) * X +
        ((q + K + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ slackOf digestBits ≤
      ((q + K : ℕ) : ℝ≥0∞) / 2 ^ (digestBits - 1) := by
  obtain ⟨o, ho, hqb2, hcthr, hmain⟩ := checkEntryFD_sound he
  obtain ⟨qa, qb, j⟩ := e
  dsimp only at hqa hqb hqb2 hcthr hmain
  set G := slackOf digestBits with hG
  have h2D := two_pow_digestBits
  have h2Dr := two_pow_digestBits_real
  have hq127 : q ≤ 2 ^ (digestBits - 1) := by omega
  have hB0 : (0 : ℝ) ≤ (o.B : ℝ) := by exact_mod_cast hB o ho
  have hβc : ENNReal.ofReal (o.cthr : ℝ) ≤ HiddenDebt.baselineW q :=
    le_trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hcthr)) (ForsPotential.baselineW_geD q qb hqb)
  have hH : X ≤ ENNReal.ofReal (o.B : ℝ) := hX o ho hβc
  have hmainR : (qb : ℝ) * (o.B : ℝ) * ((1 / 2 : ℝ) / (1 - 1 / 2)) + ((qb : ℝ) + (K : ℝ) + N) / 2 ^ G ≤
      ((qa : ℝ) / 2 ^ digestBits) ^ 2 + (K : ℝ) / 2 ^ (digestBits - 1) := by
    have := (Rat.cast_le (K := ℝ)).mpr hmain
    push_cast at this
    norm_num
    linarith
  have hfinal := final_real G (q : ℝ) (qa : ℝ) (qb : ℝ) (K : ℝ) (N : ℝ) (o.B : ℝ) (1 / 2) 1
    (by exact_mod_cast hqa) (by exact_mod_cast hqb) (Nat.cast_nonneg _) hB0 (by norm_num) (by norm_num)
    (by norm_num) hmainR
  rw [mul_one] at hfinal
  rw [hN]
  have hslackE : ((q + K + N : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ G =
      ENNReal.ofReal (((q : ℝ) + K + N) / 2 ^ G) := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ← inv_pow, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    congr 1
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hrhs : ((q + K : ℕ) : ℝ≥0∞) / 2 ^ (digestBits - 1) = ENNReal.ofReal (((q : ℝ) + K) / 2 ^ (digestBits - 1)) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    congr 1
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hqE : (q : ℝ≥0∞) * ENNReal.ofReal (o.B : ℝ) = ENNReal.ofReal ((q : ℝ) * (o.B : ℝ)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hbud0 : 0 ≤ 1 - (((2 : ℝ) ^ digestBits - 0 - q) / ((2 : ℝ) ^ digestBits - 0)) ^ 2 := by
    have hq' : (q : ℝ) ≤ 2 ^ (digestBits - 1) := by exact_mod_cast hq127
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
    have hpos : (0 : ℝ) < 2 ^ (digestBits - 1) := by positivity
    have h0 : 0 ≤ ((2 : ℝ) ^ digestBits - 0 - q) / ((2 : ℝ) ^ digestBits - 0) := by
      apply div_nonneg <;> linarith
    have h1 : ((2 : ℝ) ^ digestBits - 0 - q) / ((2 : ℝ) ^ digestBits - 0) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    nlinarith
  calc 1 - HiddenDebt.budget 0 q + (q : ℝ≥0∞) * X +
        ((q + K + N : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ G
      ≤ ENNReal.ofReal (1 - (((2 : ℝ) ^ digestBits - 0 - q) / ((2 : ℝ) ^ digestBits - 0)) ^ 2) +
          ENNReal.ofReal ((q : ℝ) * (o.B : ℝ)) +
          ENNReal.ofReal (((q : ℝ) + K + N) / 2 ^ G) := by
        rw [one_sub_budget_eq, hslackE, ← hqE]
        gcongr
    _ = ENNReal.ofReal ((1 - (((2 : ℝ) ^ digestBits - 0 - q) / ((2 : ℝ) ^ digestBits - 0)) ^ 2) +
          (q : ℝ) * (o.B : ℝ) + ((q : ℝ) + K + N) / 2 ^ G) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hbud0 (by positivity)]
    _ ≤ ENNReal.ofReal (((q : ℝ) + K) / 2 ^ (digestBits - 1)) := ENNReal.ofReal_le_ofReal hfinal
    _ = _ := hrhs.symm

theorem bound_of_entryFD (H b k a K N qtop : ℕ) (t : PoisT) (opts : List Opt)
    (hr : checkRateD digestBits H b N qtop t = true) (ht : checkPT t = true)
    (hopts : ∀ o ∈ opts, checkOptD digestBits H b k a t o = true) (hH : totalHeight = H)
    (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a)
    (hN : signatureLimit = N) (e : EntryF) (he : checkEntryFD digestBits K N opts e = true) (q : ℕ)
    (hqa : e.1 ≤ q) (hqb : q ≤ e.2.1) (hqt : q ≤ qtop) :
    (1 - HiddenDebt.budget 0 q) + (q : ℝ≥0∞) * ForsPotential.startExcessO (wbarOf q) (HiddenDebt.baselineW q) q +
        ((q + K + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ slackOf digestBits ≤
      ((q + K : ℕ) : ℝ≥0∞) / 2 ^ (digestBits - 1) :=
  bound_of_entryX K N opts (fun o ho => opt_B_nonneg (hopts o ho)) hN e he q hqa hqb _ fun o ho hβc =>
    startExcessO_le_optD H b k a N qtop t o hr ht (hopts o ho) hH hb hk ha hN q hqt _ hβc

/-- The one-coin FORS H-term bound at the weighted baseline from a cover certificate, for every
budget `qstart ≤ q' ≤ qtop`. -/
theorem h0W_bound_of_coverD (H b k a K N qstart : ℕ) (cover : CoverW)
    (hcov : checkCoverWD digestBits H b k a K N qstart cover = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a)
    (hN : signatureLimit = N) (q' : ℕ) (hq0 : qstart ≤ q')
    (hq : q' ≤ cover.qtop) :
    (1 - HiddenDebt.budget 0 q') +
        (q' : ℝ≥0∞) * ForsPotential.startExcessO (wbarOf q') (HiddenDebt.baselineW q') q' +
        ((q' + K + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ slackOf digestBits ≤
      ((q' + K : ℕ) : ℝ≥0∞) / 2 ^ (digestBits - 1) := by
  simp only [checkCoverWD, Bool.and_eq_true, List.all_eq_true] at hcov
  obtain ⟨⟨⟨hr, ht⟩, hopts⟩, hchain⟩ := hcov
  obtain ⟨e, -, h1, h2, h3⟩ :=
    chainFD_sound digestBits K N cover.qtop cover.opts cover.entries qstart hchain q' hq0 hq
  exact bound_of_entryFD H b k a K N cover.qtop cover.tab cover.opts hr ht hopts hH hb hk ha hN e h3 q'
    h1 h2 hq

theorem bound_of_entryHD (H b k a K N qtop : ℕ) (t : PoisT) (opts : List Opt)
    (hr : checkRateHD digestBits H b N qtop t = true) (ht : checkPT t = true)
    (hopts : ∀ o ∈ opts, checkOptD digestBits H b k a t o = true) (hH : totalHeight = H)
    (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a)
    (hN : signatureLimit = N) (e : EntryF) (he : checkEntryFD digestBits K N opts e = true) (q : ℕ) (hqa : e.1 ≤ q)
    (hqb : q ≤ e.2.1) (hqt : q ≤ qtop) :
    (1 - HiddenDebt.budget 0 q) + (q : ℝ≥0∞) * ForsPotential.startExcessH (wbarH q) (HiddenDebt.baselineW q) q +
        ((q + K + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ slackOf digestBits ≤
      ((q + K : ℕ) : ℝ≥0∞) / 2 ^ (digestBits - 1) :=
  bound_of_entryX K N opts (fun o ho => opt_B_nonneg (hopts o ho)) hN e he q hqa hqb _ fun o ho hβc =>
    startExcessH_le_optD H b k a N qtop t o hr ht (hopts o ho) hH hb hk ha hN q hqt _ hβc

/-- The FORS H-term bound with the spare slot at the weighted baseline from a heavy cover
certificate, for every budget `qstart ≤ q' ≤ qtop`. -/
theorem h0H_bound_of_coverD (H b k a K N qstart : ℕ) (cover : CoverW)
    (hcov : checkCoverHD digestBits H b k a K N qstart cover = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a)
    (hN : signatureLimit = N) (q' : ℕ) (hq0 : qstart ≤ q')
    (hq : q' ≤ cover.qtop) :
    (1 - HiddenDebt.budget 0 q') +
        (q' : ℝ≥0∞) * ForsPotential.startExcessH (wbarH q') (HiddenDebt.baselineW q') q' +
        ((q' + K + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ slackOf digestBits ≤
      ((q' + K : ℕ) : ℝ≥0∞) / 2 ^ (digestBits - 1) := by
  simp only [checkCoverHD, Bool.and_eq_true, List.all_eq_true] at hcov
  obtain ⟨⟨⟨hr, ht⟩, hopts⟩, hchain⟩ := hcov
  obtain ⟨e, -, h1, h2, h3⟩ :=
    chainFD_sound digestBits K N cover.qtop cover.opts cover.entries qstart hchain q' hq0 hq
  exact bound_of_entryHD H b k a K N cover.qtop cover.tab cover.opts hr ht hopts hH hb hk ha hN e h3 q'
    h1 h2 hq

end leanSphincs.Security.H0

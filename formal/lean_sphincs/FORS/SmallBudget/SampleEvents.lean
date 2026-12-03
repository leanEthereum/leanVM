module

public import FORS.CoverPotential.GenericWitness
public import FORS.LazyRun.PreparedRun
public import FORS.ScanSigner.Scan
public import FORS.CoverBound.HTermOptionJ
public import FORS.SmallBudget.Linear.Step
public import FORS.SmallBudget.Contact.RevealRate
public import FORS.SmallBudget.Linear.ForsSteps
public import FORS.SmallBudget.Linear.HonestSignerFrom
public import FORS.Scheme.RandomOracle

-- FORS/LargeBudget/Route.lean
section

@[expose] public section

/-! The large-budget route with the weighted baseline. The saturation pays each digest query the
baseline times the current survival weight, and the one-coin FORS potential is weighted by the
same survival weight, so the baseline is the plain budget decrement `(2 (N - q) + 1) / N^2`
instead of `(2 (N - q) + 1) (N - 2q) / (N (N - q)^2)`. A hit or a FORS cover then has probability
at most `E[(1 - w_end) + w_end 1[cover]]`, which both sides pay. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenReveal FORS.Base.Domination

attribute [local instance] Classical.propDecidable

/-! ### The weighted baseline as a rational threshold -/

/-- Rational form of the weighted baseline at budget `qb`: `(2 (2^128 - qb) + 1) / 2^256`. -/
def betaWQ (qb : ℕ) : ℚ := (2 * ((2 : ℚ) ^ 128 - qb) + 1) / 2 ^ 256

theorem baselineW_eq_betaWQ (q : ℕ) : HiddenDebt.baselineW q = ENNReal.ofReal (betaWQ q : ℝ) := by
  unfold HiddenDebt.baselineW HiddenDebt.spaceReal betaWQ
  congr 1
  push_cast
  ring

/-- The weighted baseline at budget `q` is at least the rational threshold at any `qb ≥ q`. -/
theorem baselineW_ge (q qb : ℕ) (hq : q ≤ qb) :
    ENNReal.ofReal (betaWQ qb : ℝ) ≤ HiddenDebt.baselineW q := by
  rw [baselineW_eq_betaWQ]
  apply ENNReal.ofReal_le_ofReal
  unfold betaWQ
  push_cast
  have h : (q : ℝ) ≤ qb := by exact_mod_cast hq
  have h2 : (0 : ℝ) < 2 ^ 256 := by positivity
  rw [div_le_div_iff_of_pos_right h2]
  linarith

/-! ### The rest of the game, weighted -/

section RestW

variable (parameter : PublicParameter) (data : PublicData) (wbar : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- A hit or a FORS cover of one interpreted outcome has probability at most the missing survival
weight plus the weighted final value. -/
theorem hit_or_cover_le (out : Run HashInput Coordinate HiddenBridge.Outcome × State) :
    Pr{let r ← (fun table => (table, out)) <$> completion out.2.known}[Hit tg initial r.1 r.2.2 ∨ CoverOf parameter data r.2] ≤
      (1 - weight tg initial out.2) + weight tg initial out.2 * finalValue parameter data tg initial [] out := by
  rw [prEvent_map]
  by_cases hc : CoverOf parameter data out ∧ ¬Realized tg initial out.2
  · obtain ⟨⟨outcome, hres, hfc⟩, hreal⟩ := hc
    have h1 : finalValue parameter data tg initial [] out = 1 := by
      unfold finalValue
      rw [hres]
      simp only [Option.elim, List.nil_append]
      rw [ite_eq_left ⟨hfc, hreal⟩]
    rw [h1, mul_one, tsub_add_cancel_of_le (weight_le_one tg initial out.2)]
    exact (prEvent_le_one _)
  · refine le_trans ?_ le_self_add
    have hsub : Pr{let x ← completion out.2.known}[((fun r : (Coordinate → Digest) × Run HashInput Coordinate HiddenBridge.Outcome × State =>
          Hit tg initial r.1 r.2.2 ∨ CoverOf parameter data r.2) ∘ (fun table => (table, out))) x] ≤ Pr{let table ← completion out.2.known}[Hit tg initial table out.2] := by
      refine prEvent_mono_of_support _ _ _ fun table _ hp => ?_
      rcases hp with hh | hcov
      · exact hh
      · exact Or.inl (not_not.1 fun hr => hc ⟨hcov, hr⟩)
    refine le_trans hsub ?_
    have hsplit : Pr{let table ← completion out.2.known}[Hit tg initial table out.2]
        + Pr{let table ← completion out.2.known}[¬Hit tg initial table out.2] = 1 := by
      rw [OracleComp.prEvent_not_eq_one_sub]
      exact add_tsub_cancel_of_le (prEvent_le_one _)
    have hle := weight_le_noHit tg initial out.2
    calc Pr{let table ← completion out.2.known}[Hit tg initial table out.2]
        = 1 - Pr{let table ← completion out.2.known}[¬Hit tg initial table out.2] :=
          ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (prEvent_le_one _)) hsplit
      _ ≤ _ := tsub_le_tsub_left hle _

end RestW

section ChainW

open HiddenBridge Completeness SeedModel _root_.FORS.Security.Graph Assembly Reduce Internalize

/-- The targeting facts at every prepared sample of a parameter set. -/
def TargetingAll : Prop :=
  ∀ parameterOutput fixed highs remaining prepared,
    prepared ∈ support (preparation parameterOutput fixed highs remaining) →
    TargetingFor parameterOutput fixed highs remaining prepared

/-- Every prepared sample has a targeting, given a top layer of positive kept height, which a full
key (`Params.full`) always has. -/
theorem targetingAll (hb : 0 < keptHeight topLayer) : TargetingAll := by
  intro parameterOutput fixed highs remaining prepared hprepared
  obtain ⟨tg, htrunc, hcompat, hmsg, hhit⟩ :=
    exists_targeting hb parameterOutput fixed highs remaining prepared hprepared
  exact ⟨tg, hcompat, uniformTruncation_of_trunc tg htrunc, hmsg, hhit⟩

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

end ChainW

end FORS.Security.ForsPotential
end

end

-- FORS/LargeBudget/Covers.lean
section

@[expose] public section

/-! FORS split-bound covers at the survival-weighted baseline `baselineW` (thresholds `betaWQ`): a
successful cover check bounds the large-route term at every budget it covers, and a chain of covers
(`checkCovers`) reaches every budget below `2^127`. -/

open ENNReal NNReal

namespace FORS.Security.H0

variable [Params]

open Concrete ForsPrice FORS.Base.H0 FORS.Base.Domination

/-- A cover entry: budgets `[qa, qb]` and the index of its option. -/
abbrev EntryF := ℕ × ℕ × ℕ

/-- A cover certificate: a Poisson table, options, entries. -/
structure CoverW where
  qtop : ℕ
  tab : PoisT
  opts : List Opt
  entries : List EntryF

/-- The inverse landing probability at total height `H` and kept height `b`. -/
def scanMb (H b : ℕ) : ℕ := 2 ^ (H - b)

/-- The cap on the landed pairs at heights `H`, `b` and budget `q`. -/
def lmaxB (H b q : ℕ) : ℕ := 65 * ((q + 64 * scanMb H b - 1) / (64 * scanMb H b)) + 2 ^ 15

/-- The identity mass of a group, times `2^128`, at heights `H`, `b` and budget `q`. -/
def denB (H b q : ℕ) : ℕ := 2 ^ 128 - (q + 2 ^ 32 + (scanMb H b - 1) * lmaxB H b q)

/-- The scan coin is fair up to the budget `qtop`, and the table rate covers the signatures and the
creations of the scan signer (`(2 − landing) q / denB` per unit) at every budget `q ≤ qtop`. -/
def checkRate (H b N qtop : ℕ) (t : PoisT) : Bool :=
  decide (qtop + 2 ^ 32 + (scanMb H b - 1) * lmaxB H b qtop + (2 * scanMb H b - 1) ≤ 2 ^ 128) &&
    decide ((N : ℚ) / 2 ^ b + ((2 * scanMb H b - 1 : ℕ) : ℚ) * qtop / (scanMb H b * denB H b qtop * 2 ^ b) ≤ t.mu)

/-- The check of one entry, with the keygen credit `K`. -/
def checkEntryF (K N : ℕ) (opts : List Opt) (e : EntryF) : Bool :=
  match opts[e.2.2]? with
  | none => false
  | some o =>
      decide (2 * e.2.1 ≤ 2 ^ 128) && decide (o.cthr ≤ ForsPotential.betaWQ e.2.1) &&
        decide ((e.2.1 : ℚ) * o.B + ((e.2.1 : ℚ) + K + N) / 2 ^ 200 ≤
          ((e.1 : ℚ) / 2 ^ 128) ^ 2 + (K : ℚ) / 2 ^ 127)

/-- Consecutive entries cover `[last, 2^127]`. -/
def chainF (K N qtop : ℕ) (opts : List Opt) : ℕ → List EntryF → Bool
  | last, [] => decide (qtop < last)
  | last, e :: rest => decide (e.1 ≤ last) && checkEntryF K N opts e && chainF K N qtop opts (e.2.1 + 1) rest

/-- A cover of every budget `qstart ≤ q ≤ qtop`. -/
def checkCoverW (H b k a K N qstart : ℕ) (c : CoverW) : Bool :=
  checkRate H b N c.qtop c.tab && checkPT c.tab && c.opts.all (checkOpt H b k a c.tab) &&
    chainF K N c.qtop c.opts qstart c.entries

theorem chainF_sound (K N qtop : ℕ) (opts : List Opt) : ∀ (cover : List EntryF) (last : ℕ),
    chainF K N qtop opts last cover = true →
      ∀ q, last ≤ q → q ≤ qtop → ∃ e ∈ cover, e.1 ≤ q ∧ q ≤ e.2.1 ∧ checkEntryF K N opts e = true
  | [], last, h, q, hq, hq' => by
      simp only [chainF, decide_eq_true_eq] at h
      omega
  | e :: rest, last, h, q, hq, hq' => by
      simp only [chainF, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨he1, he2⟩, hrest⟩ := h
      by_cases hle : q ≤ e.2.1
      · exact ⟨e, List.mem_cons_self .., by omega, hle, he2⟩
      · obtain ⟨e', he', h1, h2, h3⟩ := chainF_sound K N qtop opts rest _ hrest q (by omega) hq'
        exact ⟨e', List.mem_cons_of_mem _ he', h1, h2, h3⟩

theorem checkEntryF_sound {K N : ℕ} {opts : List Opt} {e : EntryF} (h : checkEntryF K N opts e = true) :
    ∃ o ∈ opts, 2 * e.2.1 ≤ 2 ^ 128 ∧ o.cthr ≤ ForsPotential.betaWQ e.2.1 ∧
      (e.2.1 : ℚ) * o.B + ((e.2.1 : ℚ) + K + N) / 2 ^ 200 ≤
        ((e.1 : ℚ) / 2 ^ 128) ^ 2 + (K : ℚ) / 2 ^ 127 := by
  unfold checkEntryF at h
  rcases hget : opts[e.2.2]? with _ | o
  · rw [hget] at h; exact absurd h (by simp)
  · rw [hget] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨o, List.mem_of_getElem? hget, h.1.1, h.1.2, h.2⟩

theorem scanMb_eq (H b : ℕ) (hH : totalHeight = H) (hb : subtreeHeight = b) : scanMb H b = scanM := by
  unfold scanMb scanM; rw [hH, hb]

theorem lmaxB_eq (H b : ℕ) (hH : totalHeight = H) (hb : subtreeHeight = b) (q : ℕ) : lmaxB H b q = LmaxOf q := by
  unfold lmaxB LmaxOf; rw [scanMb_eq H b hH hb]

theorem denB_eq (H b : ℕ) (hH : totalHeight = H) (hb : subtreeHeight = b) (q : ℕ) : denB H b q = denOf q := by
  unfold denB denOf; rw [scanMb_eq H b hH hb, lmaxB_eq H b hH hb]

/-- The fair-rate condition of the scan coin at every budget of a checked table. -/
theorem fair_of_rate (H b N qtop : ℕ) (t : PoisT) (ht : checkRate H b N qtop t = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b)
    (q : ℕ) (hq : q ≤ qtop) : q + 2 ^ 32 + (scanM - 1) * LmaxOf q + (2 * scanM - 1) ≤ 2 ^ 128 := by
  simp only [checkRate, Bool.and_eq_true, decide_eq_true_eq] at ht
  have h := ht.1
  rw [scanMb_eq H b hH hb, lmaxB_eq H b hH hb] at h
  exact fair_cond_mono hq h

/-- The creation rate of the scan signer is below the table rate for every budget `q ≤ qtop`. -/
theorem rate_le_tableF (H b N qtop : ℕ) (t : PoisT) (ht : checkRate H b N qtop t = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b)
    (hN : signatureLimit = N) (q : ℕ) (hq : q ≤ qtop) :
    (signatureLimit : ℝ) / 2 ^ b + (q : ℝ) * (landing * wbarOf q).toReal / 2 ^ b ≤ (t.mu : ℝ) := by
  have hfq := fair_of_rate H b N qtop t ht hH hb q hq
  have hft := fair_of_rate H b N qtop t ht hH hb qtop le_rfl
  simp only [checkRate, Bool.and_eq_true, decide_eq_true_eq] at ht
  have h2 := ht.2
  rw [scanMb_eq H b hH hb, denB_eq H b hH hb] at h2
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

/-- **A checked table and option bound the one-coin FORS H-term** at every budget `q ≤ qtop` and
every base `β ≥ cthr`. -/
theorem startExcessO_le_opt (H b k a N qtop : ℕ) (t : PoisT) (o : Opt) (hr : checkRate H b N qtop t = true)
    (ht : checkPT t = true)
    (ho : checkOpt H b k a t o = true) (hH : totalHeight = H) (hb : subtreeHeight = b)
    (hk : forsTrees = k) (ha : forsHeight = a) (hN : signatureLimit = N) (q : ℕ)
    (hq : q ≤ qtop) (β : ℝ≥0∞) (hβc : ENNReal.ofReal (o.cthr : ℝ) ≤ β) :
    ForsPotential.startExcessO (wbarOf q) β q ≤ ENNReal.ofReal (o.B : ℝ) := by
  have h := hTermO_le_opt hH hb hk ha t o ht ho (wbarOf q) landing
    (wbar_le_one q (fair_of_rate H b N qtop t hr hH hb q hq)) ForsPotential.landing_le_one
    signatureLimit q (rate_le_tableF H b N qtop t hr hH hb hN q hq) β hβc
  exact h


/-- The bound for one checked entry. -/
theorem bound_of_entryF (H b k a K N qtop : ℕ) (t : PoisT) (opts : List Opt) (hr : checkRate H b N qtop t = true)
    (ht : checkPT t = true) (hopts : ∀ o ∈ opts, checkOpt H b k a t o = true) (hH : totalHeight = H)
    (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a) (hK : Prefix.keygenHashCost = K)
    (hN : signatureLimit = N) (e : EntryF) (he : checkEntryF K N opts e = true) (q : ℕ) (hqa : e.1 ≤ q)
    (hqb : q ≤ e.2.1) (hqt : q ≤ qtop) :
    (1 - HiddenDebt.budget 0 q) + (q : ℝ≥0∞) * ForsPotential.startExcessO (wbarOf q) (HiddenDebt.baselineW q) q +
        ((q + Prefix.keygenHashCost + signatureLimit : ℕ) : ℝ≥0∞) *
          (2 : ℝ≥0∞)⁻¹ ^ 200 ≤
      ((q + Prefix.keygenHashCost : ℕ) : ℝ≥0∞) / 2 ^ 127 := by
  obtain ⟨o, ho, hqb2, hcthr, hmain⟩ := checkEntryF_sound he
  obtain ⟨qa, qb, j⟩ := e
  dsimp only at hqa hqb hqb2 hcthr hmain
  have hoc := hopts o ho
  have hq127 : q ≤ 2 ^ 127 := by
    have : (2 : ℕ) ^ 128 = 2 * 2 ^ 127 := by norm_num
    omega
  have hq2 : 2 * q ≤ 2 ^ 128 := by omega
  have hB0 : (0 : ℝ) ≤ (o.B : ℝ) := by exact_mod_cast opt_B_nonneg hoc
  have hβc : ENNReal.ofReal (o.cthr : ℝ) ≤ HiddenDebt.baselineW q :=
    le_trans (ENNReal.ofReal_le_ofReal (by exact_mod_cast hcthr)) (ForsPotential.baselineW_ge q qb hqb)
  have hH : ForsPotential.startExcessO (wbarOf q) (HiddenDebt.baselineW q) q ≤ ENNReal.ofReal (o.B : ℝ) :=
    startExcessO_le_opt H b k a N qtop t o hr ht hoc hH hb hk ha hN q hqt _ hβc
  have hmainR : (qb : ℝ) * (o.B : ℝ) * ((1 / 2 : ℝ) / (1 - 1 / 2)) + ((qb : ℝ) + (K : ℝ) + N) / 2 ^ 200 ≤
      ((qa : ℝ) / 2 ^ 128) ^ 2 + (K : ℝ) / 2 ^ 127 := by
    have := (Rat.cast_le (K := ℝ)).mpr hmain
    push_cast at this
    norm_num
    linarith
  have hfinal := final_real (q : ℝ) (qa : ℝ) (qb : ℝ) (K : ℝ) (N : ℝ) (o.B : ℝ) (1 / 2) 1
    (by exact_mod_cast hqa) (by exact_mod_cast hqb) (Nat.cast_nonneg _) hB0 (by norm_num) (by norm_num)
    (by norm_num) hmainR
  rw [mul_one] at hfinal
  rw [hK, hN]
  have hbud : 1 - HiddenDebt.budget 0 q =
      ENNReal.ofReal (1 - (((2 : ℝ) ^ 128 - 0 - q) / ((2 : ℝ) ^ 128 - 0)) ^ 2) := by
    unfold HiddenDebt.budget HiddenDebt.spaceReal
    rw [Nat.cast_zero, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sq_nonneg _)]
  have hslackE : ((q + K + N : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 200 =
      ENNReal.ofReal (((q : ℝ) + K + N) / 2 ^ 200) := by
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ← inv_pow, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    congr 1
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hrhs : ((q + K : ℕ) : ℝ≥0∞) / 2 ^ 127 = ENNReal.ofReal (((q : ℝ) + K) / 2 ^ 127) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
    congr 1
    rw [← ENNReal.ofReal_natCast]
    push_cast
    rfl
  have hqE : (q : ℝ≥0∞) * ENNReal.ofReal (o.B : ℝ) = ENNReal.ofReal ((q : ℝ) * (o.B : ℝ)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hbud0 : 0 ≤ 1 - (((2 : ℝ) ^ 128 - 0 - q) / ((2 : ℝ) ^ 128 - 0)) ^ 2 := by
    have hq' : (q : ℝ) ≤ 2 ^ 127 := by exact_mod_cast hq127
    have h0 : 0 ≤ ((2 : ℝ) ^ 128 - 0 - q) / ((2 : ℝ) ^ 128 - 0) := by
      apply div_nonneg <;> linarith [show (2 : ℝ) ^ 128 = 2 * 2 ^ 127 by norm_num, show (0 : ℝ) ≤ q from Nat.cast_nonneg _]
    have h1 : ((2 : ℝ) ^ 128 - 0 - q) / ((2 : ℝ) ^ 128 - 0) ≤ 1 := by
      rw [div_le_one (by norm_num)]; linarith [show (0 : ℝ) ≤ q from Nat.cast_nonneg _]
    exact sub_nonneg.2 (pow_le_one₀ h0 h1)
  calc 1 - HiddenDebt.budget 0 q + (q : ℝ≥0∞) * ForsPotential.startExcessO (wbarOf q) (HiddenDebt.baselineW q) q +
        ((q + K + N : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 200
      ≤ ENNReal.ofReal (1 - (((2 : ℝ) ^ 128 - 0 - q) / ((2 : ℝ) ^ 128 - 0)) ^ 2) +
          ENNReal.ofReal ((q : ℝ) * (o.B : ℝ)) +
          ENNReal.ofReal (((q : ℝ) + K + N) / 2 ^ 200) := by
        rw [hbud, hslackE, ← hqE]
        gcongr
    _ = ENNReal.ofReal ((1 - (((2 : ℝ) ^ 128 - 0 - q) / ((2 : ℝ) ^ 128 - 0)) ^ 2) +
          (q : ℝ) * (o.B : ℝ) + ((q : ℝ) + K + N) / 2 ^ 200) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add hbud0 (by positivity)]
    _ ≤ ENNReal.ofReal (((q : ℝ) + K) / 2 ^ 127) := ENNReal.ofReal_le_ofReal hfinal
    _ = _ := hrhs.symm

/-- **The one-coin FORS H-term bound at the weighted baseline from a cover certificate**, for every
budget `qstart ≤ q' ≤ qtop`. -/
theorem h0W_bound_of_cover (H b k a K N qstart : ℕ) (cover : CoverW)
    (hcov : checkCoverW H b k a K N qstart cover = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (hk : forsTrees = k) (ha : forsHeight = a)
    (hK : Prefix.keygenHashCost = K) (hN : signatureLimit = N) (q' : ℕ) (hq0 : qstart ≤ q')
    (hq : q' ≤ cover.qtop) :
    (1 - HiddenDebt.budget 0 q') +
        (q' : ℝ≥0∞) * ForsPotential.startExcessO (wbarOf q') (HiddenDebt.baselineW q') q' +
        ((q' + Prefix.keygenHashCost + signatureLimit : ℕ) : ℝ≥0∞) *
          (2 : ℝ≥0∞)⁻¹ ^ 200 ≤
      ((q' + Prefix.keygenHashCost : ℕ) : ℝ≥0∞) / 2 ^ 127 := by
  simp only [checkCoverW, Bool.and_eq_true, List.all_eq_true] at hcov
  obtain ⟨⟨⟨hr, ht⟩, hopts⟩, hchain⟩ := hcov
  obtain ⟨e, -, h1, h2, h3⟩ := chainF_sound K N cover.qtop cover.opts cover.entries qstart hchain q' hq0 hq
  exact bound_of_entryF H b k a K N cover.qtop cover.tab cover.opts hr ht hopts hH hb hk ha hK hN e h3 q'
    h1 h2 hq

/-- The fair-rate condition of the scan coin at every budget of a cover. -/
theorem fair_of_cover (H b k a K N qstart : ℕ) (cover : CoverW)
    (hcov : checkCoverW H b k a K N qstart cover = true)
    (hH : totalHeight = H) (hb : subtreeHeight = b) (q' : ℕ) (hq : q' ≤ cover.qtop) :
    q' + 2 ^ 32 + (scanM - 1) * LmaxOf q' + (2 * scanM - 1) ≤ 2 ^ 128 := by
  simp only [checkCoverW, Bool.and_eq_true, List.all_eq_true] at hcov
  exact fair_of_rate H b N cover.qtop cover.tab hcov.1.1.1 hH hb q' hq

/-- A chain of covers of the large budgets, ending once every budget `q'` with
`q' + keygenCost < 2^127` is covered. -/
def checkCovers (H b k a K N : ℕ) : ℕ → List CoverW → Bool
  | qstart, [] => decide (2 ^ 127 ≤ qstart + K)
  | qstart, c :: covers => checkCoverW H b k a K N qstart c && checkCovers H b k a K N (c.qtop + 1) covers

/-- Every budget from `qstart` on with `q' + keygenCost < 2^127` lies in a checked cover of the
chain. -/
theorem checkCovers_sound (H b k a K N : ℕ) : ∀ (covers : List CoverW) (qstart : ℕ),
    checkCovers H b k a K N qstart covers = true → ∀ q', qstart ≤ q' → q' + K < 2 ^ 127 →
      ∃ c ∈ covers, ∃ qs, checkCoverW H b k a K N qs c = true ∧ qs ≤ q' ∧ q' ≤ c.qtop
  | [], qstart, h, q', h0, h1 => by
      simp only [checkCovers, decide_eq_true_eq] at h
      omega
  | c :: rest, qstart, h, q', h0, h1 => by
      simp only [checkCovers, Bool.and_eq_true] at h
      by_cases hq : q' ≤ c.qtop
      · exact ⟨c, List.mem_cons_self .., qstart, h.1, h0, hq⟩
      · obtain ⟨c', hc', hrest⟩ := checkCovers_sound H b k a K N rest (c.qtop + 1) h.2 q' (by omega) h1
        exact ⟨c', List.mem_cons_of_mem _ hc', hrest⟩

end FORS.Security.H0
end

end

-- FORS/CoverBound/NearOption.lean
section

@[expose] public section

/-! **The near H-term certificate.** The per-index near value is dominated by a convex increasing
table `n̄` (extended linearly beyond `n1`) above `k κ Ψ1(n)^(k-1)` and the cap `k κ`; the near
H-term at every budget is then at most `2^b E_μ[n̄]`. -/

open ENNReal NNReal

namespace FORS.Security.H0

variable [Params]

open Concrete ForsPrice FORS.Base.H0 FORS.Base.Domination H0Avg ForsPotential

/-- The near bound at `n` from the moment table: the free tree contributes a factor one. -/
def nBound (H k a n : ℕ) : ℚ := k * κQ H * (P1tab a).getD n 0 ^ (k - 1)

/-- A near certificate: the table, its extension slope, and its Poisson mean. -/
structure OptN where
  nt : List ℚ
  Jn : ℚ
  En : ℚ

/-- The check of a near certificate against a Poisson table. -/
def checkOptN (H k a : ℕ) (t : PoisT) (o : OptN) : Bool :=
  decide (t.n1 ≤ 150) && decide (o.nt.length = t.n1 + 1) && checkLeaf o.nt o.Jn &&
    decide (∀ n < t.n1 + 1, nBound H k a n ≤ o.nt.getD n 0) &&
    decide ((k : ℚ) * κQ H ≤ o.nt.getD t.n1 0 + o.Jn) &&
    decide ((((List.range (t.n1 + 1)).map fun n => t.pb n * o.nt.getD n 0).sum +
      t.pb (t.n1 + 1) * (o.nt.getD t.n1 0 / (1 - t.r) + o.Jn / (1 - t.r) ^ 2)) ≤ o.En)

theorem checkOptN_parts {H k a : ℕ} {t : PoisT} {o : OptN} (h : checkOptN H k a t o = true) :
    t.n1 ≤ 150 ∧ o.nt.length = t.n1 + 1 ∧ checkLeaf o.nt o.Jn = true ∧
      (∀ n < t.n1 + 1, nBound H k a n ≤ o.nt.getD n 0) ∧ (k : ℚ) * κQ H ≤ o.nt.getD t.n1 0 + o.Jn ∧
      (((List.range (t.n1 + 1)).map fun n => t.pb n * o.nt.getD n 0).sum +
        t.pb (t.n1 + 1) * (o.nt.getD t.n1 0 / (1 - t.r) + o.Jn / (1 - t.r) ^ 2)) ≤ o.En := by
  simp only [checkOptN, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem SepGood.one : SepGood (fun _ : ℕ => (1 : ℝ≥0∞)) where
  mono := fun _ _ _ => le_rfl
  convex := fun _ => le_rfl
  growth := ⟨1, fun n => by
    simp only [ENNReal.coe_one, one_mul]
    exact one_le_pow₀ (by norm_num)⟩

/-- **The near value is dominated by the table.** -/
theorem avgN_near_le {H b k a : ℕ} (hH : totalHeight = H) (hb : subtreeHeight = b)
    (hk : forsTrees = k) (ha : forsHeight = a) {t : PoisT} {o : OptN}
    (ho : checkOptN H k a t o) (n : ℕ) :
    avgN (fun Ms => κE * yN Ms) n 0 ≤ ENNReal.ofReal (leafQ o.nt o.Jn n : ℝ) := by
  subst hk
  subst ha
  obtain ⟨h150, hl, hleaf, hnb, hend, -⟩ := checkOptN_parts ho
  have hκ := κE_toReal H b hH hb
  have hκ0 : (0 : ℝ) ≤ (κQ H : ℝ) := by unfold κQ; positivity
  have hκE : κE = ENNReal.ofReal (κQ H : ℝ) := by
    rw [← hκ, ENNReal.ofReal_toReal κE_ne_top]
  have hcard : ∀ c : ℝ≥0∞, ∑ _κ : FTree, c = (forsTrees : ℝ≥0∞) * c := fun c => by
    simp only [Finset.sum_const, Finset.card_univ, card_ftree, nsmul_eq_mul]
  by_cases hn : n < t.n1 + 1
  · rw [leafQ_of_lt (by omega), avgN_const_mul, avgN_yN, hcard]
    have hP1 := Ψ1R_le_tab n (by omega)
    have hΨ1 : 0 ≤ Ψ1R n := avgNR_nonneg coverAvg_nonneg n 0
    have hterm : ENNReal.ofReal (Ψ1R n) ^ (forsTrees - 1) ≤
        ENNReal.ofReal ((((P1tab forsHeight).getD n 0 ^ (forsTrees - 1) : ℚ)) : ℝ) := by
      rw [← ENNReal.ofReal_pow hΨ1]
      apply ENNReal.ofReal_le_ofReal
      push_cast
      exact pow_le_pow_left₀ hΨ1 hP1 (forsTrees - 1)
    calc κE * ((forsTrees : ℝ≥0∞) * ENNReal.ofReal (Ψ1R n) ^ (forsTrees - 1))
        ≤ κE * ((forsTrees : ℝ≥0∞) *
            ENNReal.ofReal ((((P1tab forsHeight).getD n 0 ^ (forsTrees - 1) : ℚ)) : ℝ)) :=
          mul_le_mul_right (mul_le_mul_right hterm _) _
      _ = ENNReal.ofReal ((nBound H forsTrees forsHeight n : ℚ) : ℝ) := by
          rw [hκE, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hκ0]
          congr 1
          unfold nBound
          push_cast
          ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by exact_mod_cast hnb n hn)
  · have hcap : avgN (fun Ms => κE * yN Ms) n 0 ≤
        ENNReal.ofReal (((forsTrees : ℚ) * κQ H : ℚ) : ℝ) := by
      calc avgN (fun Ms => κE * yN Ms) n 0 ≤ avgN (fun _ => κE * (forsTrees : ℝ≥0∞)) n 0 :=
            avgN_mono (fun Ms => mul_le_mul_right (yN_le Ms) _) n 0
        _ = κE * (forsTrees : ℝ≥0∞) := avgN_const _ n 0
        _ = _ := by
            rw [hκE, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hκ0]
            congr 1
            push_cast
            ring
    refine le_trans hcap (ENNReal.ofReal_le_ofReal ?_)
    have h := leafQ_ge_end hleaf (n := n) (by omega)
    rw [hl, show t.n1 + 1 - 1 = t.n1 by omega] at h
    exact_mod_cast le_trans hend h

/-- **The near H-term** through a separable majorant. -/
theorem hTermO_near_le (w lam : ℝ≥0∞) (hw : w ≤ 1) (hlam : lam ≤ 1) (N q : ℕ) (gbar : ℕ → ℝ≥0∞)
    (hgG : SepGood gbar) (hg : ∀ n, avgN (fun Ms => κE * yN Ms) n 0 ≤ gbar n)
    (α γ : ℝ≥0) (hα : (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞) * α = 1)
    (hγ : (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞) * γ = lam * w) (μ : ℝ≥0)
    (hμ : (N : ℝ≥0) * α + (q : ℝ≥0) * γ ≤ μ) :
    hTermO (Finset.univ : Finset View) w lam N q (priceW witnessNear) ≤
      (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞) * poisMean μ gbar := by
  have hdom : Dominated (priceW witnessNear) (fun e : Multiset (Fin (2 ^ subtreeHeight)) =>
      ∑ l, gbar (e.count l) + 0 * ∏ l, (fun _ : ℕ => (1 : ℝ≥0∞)) (e.count l)) :=
    dominated_of_split (fun Ms => κE * yN Ms) (fun _ => 1) 0
      (fun d => by rw [priceNear_decomp, zero_mul, add_zero]) gbar (fun _ => 1) hg
      (fun n => le_of_eq (avgN_const 1 n 0))
  refine le_trans (hTermO_le_of_dominated w lam N q hdom) ?_
  have hcnt : (fun e : Multiset (Fin (2 ^ subtreeHeight)) =>
      ∑ l, gbar (e.count l) + 0 * ∏ l, (fun _ : ℕ => (1 : ℝ≥0∞)) (e.count l)) =
      fun e => (fun k : Fin (2 ^ subtreeHeight) → ℕ => ∑ l, gbar (k l) + 0 * ∏ l, (fun _ : ℕ => (1 : ℝ≥0∞)) (k l))
        (cnt id e) := by
    funext e
    simp only [cnt_id]
  rw [hcnt]
  refine le_trans (hTermO_le_poisIID_of_le id Finset.univ uniformIndex_id
    (sep_countGood hgG SepGood.one 0 ENNReal.zero_ne_top) w lam hw hlam α γ hα hγ N q μ hμ) (le_of_eq ?_)
  rw [poisIID_sep μ gbar (fun _ => 1) 0, zero_mul, add_zero]

/-- The near H-term at budget `q`: the start value of the near potential's new-pair forecast. -/
noncomputable def hNearOf (q : ℕ) : ℝ≥0∞ :=
  creations Finset.univ landing (fun I => virtualOnce Finset.univ (wbarOf q)
    (excessW witnessNear 0) signatureLimit I 0) q []

theorem hNearOf_eq (q : ℕ) :
    hNearOf q = hTermO (Finset.univ : Finset View) (wbarOf q) landing signatureLimit q (priceW witnessNear) := by
  unfold hNearOf hTermO excessW
  simp only [tsub_zero]

/-- **The near H-term for every budget `q ≤ qtop`, from a checked table and certificate.** -/
theorem hNearOf_le (H b k a N qtop : ℕ) (hH : totalHeight = H) (hb : subtreeHeight = b)
    (hk : forsTrees = k) (ha : forsHeight = a) (hN : signatureLimit = N)
    (t : PoisT) (o : OptN) (hr : checkRate H b N qtop t = true) (ht : checkPT t = true)
    (ho : checkOptN H k a t o = true) (q : ℕ)
    (hq : q ≤ qtop) : hNearOf q ≤ ENNReal.ofReal ((2 ^ b * o.En : ℚ) : ℝ) := by
  obtain ⟨-, hl, hleaf, -, -, hEn⟩ := checkOptN_parts ho
  set w := wbarOf q with hwdef
  have hw1 : w ≤ 1 := wbar_le_one q (fair_of_rate H b N qtop t hr hH hb q hq)
  have hlw : landing * w ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mul_le_one' ForsPrice.landing_le_one hw1)
  have hcard : Fintype.card (Fin (2 ^ subtreeHeight)) = 2 ^ b := by rw [Fintype.card_fin, hb]
  set α : ℝ≥0 := ((2 : ℝ≥0) ^ b)⁻¹ with hαdef
  set γ : ℝ≥0 := (landing * w).toNNReal / (2 : ℝ≥0) ^ b with hγdef
  set μ : ℝ≥0 := ⟨(t.mu : ℝ), by exact_mod_cast t.mu_nonneg⟩ with hμdef
  have h2b0 : ((2 : ℝ≥0) ^ b) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hL : (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ b := by rw [hcard]; push_cast; rfl
  have hα : (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞) * α = 1 := by
    rw [hL, hαdef, ENNReal.coe_inv h2b0]
    push_cast
    exact ENNReal.mul_inv_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  have hγ : (Fintype.card (Fin (2 ^ subtreeHeight)) : ℝ≥0∞) * γ = landing * w := by
    rw [hL, hγdef, ENNReal.coe_div h2b0, ENNReal.coe_toNNReal hlw]
    push_cast
    exact ENNReal.mul_div_cancel (pow_ne_zero _ two_ne_zero) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
  have hμ : (signatureLimit : ℝ≥0) * α + (q : ℝ≥0) * γ ≤ μ := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [hμdef, hγdef, hαdef]
    push_cast
    calc (signatureLimit : ℝ) * ((2 : ℝ) ^ b)⁻¹ + (q : ℝ) * ((landing * w).toReal / 2 ^ b)
        = (signatureLimit : ℝ) / 2 ^ b + (q : ℝ) * (landing * w).toReal / 2 ^ b := by ring
      _ ≤ _ := rate_le_tableF H b N qtop t hr hH hb hN q hq
  rw [hNearOf_eq]
  refine le_trans (hTermO_near_le w landing hw1 ForsPrice.landing_le_one signatureLimit q
    (fun n => ENNReal.ofReal (leafQ o.nt o.Jn n : ℝ)) (leaf_sepGood hleaf)
    (avgN_near_le hH hb hk ha ho) α γ hα hγ μ hμ) ?_
  have hpm := poisMean_leaf_le ht hleaf hl
  rw [← hμdef] at hpm
  have hpm' : poisMean μ (fun n => ENNReal.ofReal (leafQ o.nt o.Jn n : ℝ)) ≤ ENNReal.ofReal (o.En : ℝ) :=
    le_trans hpm (ENNReal.ofReal_le_ofReal (Rat.cast_le.2 hEn))
  rw [hL]
  calc (2 : ℝ≥0∞) ^ b * poisMean μ (fun n => ENNReal.ofReal (leafQ o.nt o.Jn n : ℝ))
      ≤ (2 : ℝ≥0∞) ^ b * ENNReal.ofReal (o.En : ℝ) := mul_le_mul_right hpm' _
    _ = ENNReal.ofReal ((2 ^ b * o.En : ℚ) : ℝ) := by
        by_cases hE : (0 : ℝ) ≤ (o.En : ℝ)
        · rw [show ((2 ^ b * o.En : ℚ) : ℝ) = (2 : ℝ) ^ b * (o.En : ℝ) by push_cast; ring,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
        · push Not at hE
          rw [ENNReal.ofReal_of_nonpos hE.le, mul_zero, ENNReal.ofReal_of_nonpos]
          push_cast
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hE.le

end FORS.Security.H0
end

end

-- FORS/SmallBudget/Contact/RunFacts.lean
section

@[expose] public section

/-! Facts about interpreted runs used by the FORS contact potential: recorded guesses come from
cached parsed queries; a run that never queries a row writing a coordinate exposes it only by a
reveal; and the signing loop queries no FORS leaf input. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsPotential

variable [Params]

open FORS.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView ForsSigner HiddenBridge

attribute [local instance] Classical.propDecidable

/-! ### One ordinary step -/

section Step

variable {A : Type} {model : HiddenRows.Model HashInput HashOutput A Coordinate}

/-- The support of one ordinary step: an outside read, a recorded guess, or an exposure of the
written coordinate of a canonical row query. -/
theorem ordinaryStep_shape (bytes : HashInput) (s : State) (r : HashOutput × State)
    (hr : r ∈ support (ordinaryStep model bytes s.known s)) :
    ((∀ a v, model.parse bytes = some (a, v) → s.known (model.incoming a) ≠ none) ∧
      (r.2 = s ∨ (s.cache bytes = none ∧ r.2 = s.store bytes r.1))) ∨
    (∃ a v, model.parse bytes = some (a, v) ∧ s.known (model.incoming a) = none ∧
      ((s.cache bytes ≠ none ∧ r.2 = s.record (model.incoming a, v)) ∨
        (s.cache bytes = none ∧ r.2 = (s.record (model.incoming a, v)).store bytes r.1))) ∨
    (∃ a v val, model.parse bytes = some (a, v) ∧ r.2 = s.expose (model.outgoing a) val) := by
  cases hp : model.parse bytes with
  | none =>
      simp only [ordinaryStep, hp] at hr
      left
      exact ⟨fun a v h => (by cases h), readOutside_support bytes s r hr⟩
  | some query =>
      obtain ⟨a, v⟩ := query
      cases hk : s.known (model.incoming a) with
      | none =>
          simp only [ordinaryStep, hp, hk] at hr
          right; left
          refine ⟨a, v, rfl, hk, ?_⟩
          cases hc : s.cache bytes with
          | some out =>
              have hc' : (s.record (model.incoming a, v)).cache bytes = some out := hc
              rw [readOutside_cached bytes _ out hc', support_pure, Set.mem_singleton_iff] at hr
              left
              exact ⟨by simp, by rw [hr]⟩
          | none =>
              have hc' : (s.record (model.incoming a, v)).cache bytes = none := hc
              rw [readOutside_fresh bytes _ hc', support_map] at hr
              obtain ⟨u, _, rfl⟩ := hr
              right
              exact ⟨rfl, rfl⟩
      | some canonical =>
          by_cases heq : v = canonical
          · simp only [ordinaryStep, hp, hk, ite_eq_left heq] at hr
            right; right
            rw [support_map] at hr
            obtain ⟨res, hres, rfl⟩ := hr
            exact ⟨a, v, _, rfl, sampleCoordinate_expose _ s res hres⟩
          · simp only [ordinaryStep, hp, hk, ite_eq_right heq] at hr
            left
            refine ⟨fun a' v' h => ?_, readOutside_support bytes s r hr⟩
            cases h
            rw [hk]
            exact Option.some_ne_none _

theorem cache_ne_of_extends {s s' : State} (hext : Extends s s') {x : HashInput} (h : s.cache x ≠ none) :
    s'.cache x ≠ none := by
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 h
  rw [hext.1 x u hu]
  exact Option.some_ne_none _

theorem known_expose_ne (s : State) {c y : Coordinate} (val : Digest) (hy : y ≠ c) :
    (s.expose c val).known y = s.known y := by
  simp only [DebtState.expose]
  convert QueryCache.cacheQuery_of_ne (cache := s.known) val hy

end Step

/-! ### Recorded guesses come from cached parsed queries -/

section Guess

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- Every recorded guess is the read coordinate and payload of a cached parsed query. -/
def GuessCached (s : State) : Prop :=
  ∀ g ∈ s.guesses, ∃ x a v, model.parse x = some (a, v) ∧ g = (model.incoming a, v) ∧ s.cache x ≠ none

theorem guessCached_start (known : HiddenReveal.Knowledge Coordinate) :
    GuessCached model (DebtState.start initial known) := by
  intro g hg
  cases hg

theorem guessCached_ordinary (bytes : HashInput) (s : State) (h : GuessCached model s) :
    ∀ r ∈ support (ordinaryStep model bytes s.known s), GuessCached model r.2 := by
  intro r hr g hg
  have hext := ordinaryStep_extends model bytes s r hr
  have hold : g ∈ s.guesses → ∃ x a v, model.parse x = some (a, v) ∧ g = (model.incoming a, v) ∧
      r.2.cache x ≠ none := fun hg => by
    obtain ⟨x, a, v, hp, hgq, hc⟩ := h g hg
    exact ⟨x, a, v, hp, hgq, cache_ne_of_extends hext hc⟩
  rcases ordinaryStep_shape bytes s r hr with ⟨_, h1 | ⟨_, h1⟩⟩ | ⟨a, v, hp, _, ⟨hc, h1⟩ | ⟨hc, h1⟩⟩ |
      ⟨a, v, val, _, h1⟩
  · rw [h1] at hg
    exact hold hg
  · rw [h1] at hg
    exact hold hg
  · rw [h1] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · exact ⟨bytes, a, v, hp, rfl, by rw [h1]; exact hc⟩
    · exact hold hg
  · rw [h1] at hg
    rcases List.mem_cons.1 hg with rfl | hg
    · refine ⟨bytes, a, v, hp, rfl, ?_⟩
      rw [h1]
      simp [DebtState.store, QueryCache.cacheQuery_self]
    · exact hold hg
  · rw [h1] at hg
    exact hold hg

theorem guessCached_costStep {H : Type} [HonestInputs H HashInput]
    (input : (SourceCostSpec HashInput HashOutput Coordinate H).Domain) (s : State)
    (h : GuessCached model s) : ∀ r ∈ support (costStep model input s), GuessCached model r.2 := by
  intro r hr
  rcases input with (draw | (bytes | coordinate)) | (amount | honest)
  · change r ∈ support ((fun v => (v, s)) <$> (liftM (unifSpec.query draw) : ProbComp _)) at hr
    rw [support_map] at hr
    obtain ⟨v, _, rfl⟩ := hr
    exact h
  · rw [costStep_ordinary] at hr
    exact guessCached_ordinary model bytes s h r hr
  · change r ∈ support (sampleCoordinate coordinate s) at hr
    rw [sampleCoordinate_expose _ s r hr]
    exact h
  · change r ∈ support (pure ((), s) : ProbComp _) at hr
    rw [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact h
  · rw [costStep_honest, costStep_ordinary] at hr
    exact guessCached_ordinary model _ s h r hr

/-- **Guesses stay backed by cached queries** along any run, honest reads included. -/
theorem interp_guessCachedH {H : Type} [HonestInputs H HashInput] {α : Type}
    (computation : OracleComp (SourceCostSpec HashInput HashOutput Coordinate H) α) :
    ∀ budget (s : State), GuessCached model s →
      ∀ out ∈ support (interp tg initial model computation budget s), GuessCached model out.2 := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget s h out hout
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact h
  | query_bind input next ih =>
      intro budget s h out hout
      rw [interp_query_bind] at hout
      split_ifs at hout with hcost
      · rw [support_bind] at hout
        simp only [Set.mem_iUnion, support_map, Set.mem_image] at hout
        obtain ⟨result, hresult, inner, hinner, rfl⟩ := hout
        exact ih result.1 _ result.2 (guessCached_costStep model input s h result hresult) inner hinner
      · rw [support_pure, Set.mem_singleton_iff] at hout
        subst hout
        exact h

/-- **Guesses stay backed by cached queries** along any run. -/
theorem interp_guessCached {α : Type} (computation : OracleComp CostSpec α) :
    ∀ budget (s : State), GuessCached model s →
      ∀ out ∈ support (interp tg initial model computation budget s), GuessCached model out.2 :=
  interp_guessCachedH tg initial model computation

end Guess

/-! ### Exposures by reveals only -/

section Known

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- The inputs whose canonical continuation writes a coordinate. -/
def Writes (c : Coordinate) (x : HashInput) : Prop := ∃ a v, model.parse x = some (a, v) ∧ model.outgoing a = c

/-- A computation over the cost interface with honest reads whose ordinary queries avoid a class
(`HiddenDebt.Avoids` with honest reads; nothing is asked of the honest reads). -/
def AvoidsH {H : Type} (avoid : HashInput → Prop) {α : Type}
    (computation : OracleComp (SourceCostSpec HashInput HashOutput Coordinate H) α) : Prop :=
  OracleComp.construct (fun _ => True)
    (fun input _ next => (∀ bytes, input = .inl (.inr (.inl bytes)) → ¬avoid bytes) ∧ ∀ value, next value)
    computation

theorem avoidsH_query_bind {H : Type} (avoid : HashInput → Prop) {α : Type}
    (input : (SourceCostSpec HashInput HashOutput Coordinate H).Domain)
    (next : (SourceCostSpec HashInput HashOutput Coordinate H).Range input →
      OracleComp (SourceCostSpec HashInput HashOutput Coordinate H) α) :
    AvoidsH avoid (liftM ((SourceCostSpec HashInput HashOutput Coordinate H).query input) >>= next) ↔
      (∀ bytes, input = .inl (.inr (.inl bytes)) → ¬avoid bytes) ∧ ∀ value, AvoidsH avoid (next value) :=
  Iff.rfl

/-- Without honest reads, `AvoidsH` is `Avoids`. -/
theorem avoidsH_of_avoids (avoid : HashInput → Prop) {α : Type} (computation : OracleComp CostSpec α)
    (h : Avoids avoid computation) : AvoidsH avoid computation := h

theorem costStep_known_new {H : Type} [HonestInputs H HashInput]
    (input : (SourceCostSpec HashInput HashOutput Coordinate H).Domain) (s : State)
    (c : Coordinate) (hin : ∀ bytes, input = .inl (.inr (.inl bytes)) → ¬Writes model c bytes)
    (hhonest : ∀ honest, input = .inr (.inr honest) → ¬Writes model c (HonestInputs.toInput honest)) :
    ∀ r ∈ support (costStep model input s), r.2.known c ≠ none →
      s.known c ≠ none ∨ c ∈ HiddenBridge.revealed input := by
  have hord : ∀ bytes, ¬Writes model c bytes → ∀ r ∈ support (ordinaryStep model bytes s.known s),
      r.2.known c ≠ none → s.known c ≠ none := by
    intro bytes hw r hr hk
    rcases ordinaryStep_shape bytes s r hr with ⟨_, h1 | ⟨_, h1⟩⟩ | ⟨a, v, hp, _, ⟨hc, h1⟩ | ⟨hc, h1⟩⟩ |
        ⟨a, v, val, hp, h1⟩
    · rwa [h1] at hk
    · rwa [h1] at hk
    · rwa [h1] at hk
    · rwa [h1] at hk
    · rw [h1] at hk
      have hne : c ≠ model.outgoing a := fun h => hw ⟨a, v, hp, h.symm⟩
      rwa [known_expose_ne s val hne] at hk
  intro r hr hk
  rcases input with (draw | (bytes | coordinate)) | (amount | honest)
  · change r ∈ support ((fun v => (v, s)) <$> (liftM (unifSpec.query draw) : ProbComp _)) at hr
    rw [support_map] at hr
    obtain ⟨v, _, rfl⟩ := hr
    exact Or.inl hk
  · rw [costStep_ordinary] at hr
    exact Or.inl (hord bytes (hin bytes rfl) r hr hk)
  · change r ∈ support (sampleCoordinate coordinate s) at hr
    rw [sampleCoordinate_expose _ s r hr] at hk
    by_cases hcc : c = coordinate
    · right
      subst hcc
      exact List.mem_singleton_self _
    · left
      rwa [known_expose_ne s _ hcc] at hk
  · change r ∈ support (pure ((), s) : ProbComp _) at hr
    rw [support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact Or.inl hk
  · rw [costStep_honest, costStep_ordinary] at hr
    exact Or.inl (hord _ (hhonest honest rfl) r hr hk)

/-- **A run that never asks a row writing `c` exposes `c` only by revealing it**, honest reads of
unparsed inputs included (an unparsed input writes nothing). -/
theorem interp_known_newH {H : Type} [HonestInputs H HashInput] {α : Type}
    (computation : OracleComp (SourceCostSpec HashInput HashOutput Coordinate H) α) (c : Coordinate)
    (h : AvoidsH (Writes model c) computation)
    (hhonest : HonestWith (R := HashOutput) (ι := Coordinate) (fun x => model.parse x = none) computation) :
    ∀ budget (s : State), ∀ out ∈ support (interp tg initial model computation budget s),
      out.2.known c ≠ none → s.known c ≠ none ∨ c ∈ out.1.2.1 := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget s out hout hk
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      exact Or.inl hk
  | query_bind input next ih =>
      intro budget s out hout hk
      obtain ⟨hin, hnext⟩ := (avoidsH_query_bind (Writes model c) input next).1 h
      obtain ⟨hhin, hhnext⟩ := (honestWith_query_bind _ input next).1 hhonest
      rw [interp_query_bind] at hout
      split_ifs at hout with hcost
      · rw [support_bind] at hout
        simp only [Set.mem_iUnion, support_map, Set.mem_image] at hout
        obtain ⟨result, hresult, inner, hinner, rfl⟩ := hout
        change inner.2.known c ≠ none at hk
        change s.known c ≠ none ∨ c ∈ HiddenBridge.revealed input ++ inner.1.2.1
        rcases ih result.1 (hnext result.1) (hhnext result.1) _ result.2 inner hinner hk with h1 | h1
        · rcases costStep_known_new model input s c hin
            (fun honest he hw => by
              obtain ⟨a, v, hp, -⟩ := hw
              rw [hhin honest he] at hp
              cases hp) result hresult h1 with h2 | h2
          · exact Or.inl h2
          · exact Or.inr (List.mem_append_left _ h2)
        · exact Or.inr (List.mem_append_right _ h1)
      · rw [support_pure, Set.mem_singleton_iff] at hout
        subst hout
        exact Or.inl hk

/-- **A run that never asks a row writing `c` exposes `c` only by revealing it.** -/
theorem interp_known_new {α : Type} (computation : OracleComp CostSpec α) (c : Coordinate)
    (h : Avoids (Writes model c) computation) :
    ∀ budget (s : State), ∀ out ∈ support (interp tg initial model computation budget s),
      out.2.known c ≠ none → s.known c ≠ none ∨ c ∈ out.1.2.1 :=
  interp_known_newH tg initial model computation c (avoidsH_of_avoids _ computation h)
    (honestWith_empty _ computation)

end Known

/-- A FORS coordinate: the secret or the value of a FORS leaf. -/
def IsFc (x : Coordinate) : Prop := ∃ index κ leaf q, x = Coordinate.fors index κ leaf q

/-! ### The signer queries no FORS leaf input -/

section Avoid

theorem avoids_finishRest_fleaf (p : PublicParameter) (parameter : PublicParameter) (data : PublicData)
    (message : Message) (randomness : Randomness) (digest : MessageDigest) :
    Avoids (D := HashInput) (R := HashOutput) (ι := Coordinate) (IsFleafIn p)
      (finishRest parameter data message randomness digest) := by
  unfold finishRest
  refine avoids_bind _ (avoids_tick _ _) fun _ => ?_
  refine avoids_bind _ (avoids_sequenceDep _ fun lay => ?_) fun found => ?_
  · unfold layerCostSearch layerSearch
    refine avoids_bind _ (avoids_liftHash _ _ (noQ_search _ _ _ _ _ (fun payload => ?_) _ _)) fun found => ?_
    · rintro ⟨f, hf⟩
      have hd := (PotentialA.domain_eq_of_input hf trivial trivial).1
      cases hd
    rcases found with _ | pair
    · exact avoids_pure _ _
    · exact avoids_bind _ (avoids_tick _ _) fun _ => avoids_pure _ _
  rcases found with _ | found
  · exact avoids_pure _ _
  · refine avoids_bind _ (avoids_sequenceFin _ _ fun _ => avoids_sequenceFin _ _ fun _ => avoids_reveal _ _)
      fun _ => ?_
    refine avoids_bind _ (avoids_sequenceFin _ _ fun _ => avoids_treeCostSource _ _ _ _ _) fun _ => ?_
    exact avoids_pure _ _

/-- **The signing loop queries no FORS leaf input.** -/
theorem avoids_loop_fleaf (p : PublicParameter) (parameter : PublicParameter) (data : PublicData)
    (message : Message) : ∀ attempts ρ, Avoids (D := HashInput) (R := HashOutput) (ι := Coordinate) (IsFleafIn p)
      (signCostSourceLoop parameter data message (data.step message) attempts ρ) := by
  intro attempts
  induction attempts with
  | zero => intro ρ; exact avoids_pure _ _
  | succ attempts ih =>
      intro ρ
      rw [signCostSourceLoop_succ]
      refine (avoids_query_bind _ _ _).2 ⟨fun bytes hb hx => ?_, fun first => ?_⟩
      · cases hb
        obtain ⟨f, hf⟩ := hx
        exact PotentialA.msg_ne_fleaf (msgInput_digestInput parameter data.root message ρ firstCall) hf
      · split_ifs
        · rw [finishCostSource_eq]
          refine avoids_bind _ (avoids_sequenceFin _ _ fun call => avoids_read _ _ fun hx => ?_)
            fun outputs => avoids_finishRest_fleaf p parameter data message ρ _
          obtain ⟨f, hf⟩ := hx
          exact PotentialA.msg_ne_fleaf (msgInput_digestInput parameter data.root message ρ call) hf
        · exact ih _

end Avoid

end FORS.Security.ForsPotential
end

end

-- FORS/SmallBudget/Contact/Weights.lean
section

@[expose] public section

/-! **Recorded contact weights with coefficients.** The sum `Σ_f [recorded] g(f) cw(f)` over FORS
leaf queries, for any coefficients `g`, keeps its mean through an exposure and through every
ordinary query, except that a fresh FORS leaf query at an unexposed read coordinate adds at most
`2^-128` times its coefficient. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge

attribute [local instance] Classical.propDecidable

namespace Ctx

variable (K : Ctx)

/-- **Recorded contact weights with coefficients.** -/
noncomputable def wsum (g : FIn → ℝ≥0∞) (s : St) : ℝ≥0∞ := ∑ f, if Recd s f then g f * K.cw s f else 0

theorem wsum_expose_mean (g : FIn → ℝ≥0∞) (s : St) (c : Coordinate) (hc : s.known c = none) :
    ∑ v : Digest, ν * K.wsum g (s.expose c v) = K.wsum g s := by
  unfold wsum
  have hR : ∀ v f, Recd (s.expose c v) f ↔ Recd s f := fun _ _ => Iff.rfl
  simp only [hR, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hr : Recd s f
  · simp only [ite_eq_left hr]
    calc ∑ v, ν * (g f * K.cw (s.expose c v) f) = g f * ∑ v, ν * K.cw (s.expose c v) f := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ = g f * K.cw s f := by rw [K.mean_cw s c hc f]
  · simp only [ite_eq_right hr, mul_zero, Finset.sum_const_zero]

theorem wsum_sample_le (g : FIn → ℝ≥0∞) (s : St) (c : Coordinate) :
    ∑' r, Pr{let x ← sampleCoordinate c s}[x = r] * K.wsum g r.2 ≤ K.wsum g s := by
  cases hc : s.known c with
  | some v =>
      rw [sampleCoordinate_known c s v hc, OracleComp.tsum_prEvent_pure_mul]
  | none =>
      rw [sampleCoordinate_unknown c s hc, OracleComp.tsum_prEvent_map_mul]
      simp only [probOutput_digest]
      rw [tsum_fintype, K.wsum_expose_mean g s c hc]

theorem cw_store_new {s : St} {x : HashInput} (u : HashOutput) (hx : s.cache x = none) (hi : K.initial x = none)
    {f : FIn} (hxf : x = f.input K.p) : K.cw (s.store x u) f = cwNew s f (truncateHash u) := by
  have hnfe : ¬K.FE s f := fun ⟨w, hw⟩ => by
    have h1 := hw.1
    rw [← hxf, hx] at h1
    cases h1
  have hnfc : ¬K.FC s f := fun ⟨w, _, hw, _⟩ => hnfe ⟨w, hw⟩
  have hnlat : ¬K.Lat s f := fun hl => hnfe hl.1
  have hFC : K.FC (s.store x u) f ↔ ∃ w, s.known f.outC = some w ∧ truncateHash u = w := by
    rw [K.fc_store u hx hi f]
    simp only [hnfc, false_or]
    exact ⟨fun h => h.2, fun h => ⟨hxf, h⟩⟩
  have hLat : K.Lat (s.store x u) f ↔ s.known f.outC = none := by
    rw [K.lat_store u hx hi f]
    simp only [hnlat, false_or]
    exact ⟨fun h => h.2, fun h => ⟨hxf, h⟩⟩
  unfold cw cwNew
  cases hk : s.known f.outC with
  | none =>
      have h1 : ¬K.FC (s.store x u) f := fun h => by
        obtain ⟨w, hw, _⟩ := hFC.1 h
        rw [hk] at hw
        cases hw
      rw [ite_eq_right h1, ite_eq_left (hLat.2 hk), ite_eq_left rfl]
  | some w =>
      have h2 : ¬K.Lat (s.store x u) f := fun h => by
        have := hLat.1 h
        rw [hk] at this
        cases this
      simp only [reduceCtorEq, ite_false, Option.some.injEq]
      by_cases ht : w = truncateHash u
      · rw [ite_eq_left (hFC.2 ⟨w, hk, ht.symm⟩), ite_eq_left ht]
      · rw [ite_eq_right (fun h => by
          obtain ⟨w', hw', ht'⟩ := hFC.1 h
          rw [hk] at hw'
          cases hw'
          exact ht ht'.symm), ite_eq_right h2, ite_eq_right ht]

theorem cw_store_other {s : St} {x : HashInput} (u : HashOutput) (hx : s.cache x = none) (hi : K.initial x = none)
    {f : FIn} (hxf : x ≠ f.input K.p) : K.cw (s.store x u) f = K.cw s f := by
  refine K.cw_congr1 f (fun w => ?_) rfl
  rw [K.fr_store u hx hi]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h
    · exact absurd h.symm hxf
  · exact Or.inl

theorem wsum_store_other (g : FIn → ℝ≥0∞) {s : St} {x : HashInput} (u : HashOutput) (hx : s.cache x = none)
    (hi : K.initial x = none) (hF : ∀ f : FIn, x ≠ f.input K.p) : K.wsum g (s.store x u) = K.wsum g s := by
  unfold wsum
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [K.cw_store_other u hx hi (hF f)]
  rfl

/-- **A family of fresh stores outside the FORS leaf inputs** keeps the recorded contact
weights: the digest blocks of a new pair (`storeAll`). -/
theorem wsum_storeAll_other (g : FIn → ℝ≥0∞) : ∀ {n : ℕ} (x : Fin n → HashInput) (u : Fin n → HashOutput)
    (s : St), Function.Injective x → (∀ i, s.cache (x i) = none) → (∀ i, K.initial (x i) = none) →
      (∀ i (f : FIn), x i ≠ f.input K.p) → K.wsum g (storeAll x u s) = K.wsum g s
  | 0, _, _, _, _, _, _, _ => rfl
  | _ + 1, x, u, s, hx, hc, hi, hF => by
      rw [storeAll_succ, wsum_storeAll_other g (Fin.tail x) (Fin.tail u) _
        (fun a b e => Fin.succ_injective _ (hx e))
        (fun i => by
          show (s.store (x 0) (u 0)).cache (x i.succ) = none
          rw [store_cache_ne s (x 0) _ fun e => Fin.succ_ne_zero i (hx e)]
          exact hc i.succ)
        (fun i => hi i.succ) (fun i => hF i.succ),
        K.wsum_store_other g (u 0) (hc 0) (hi 0) (hF 0)]

theorem wsum_store_new (g : FIn → ℝ≥0∞) {s : St} {x : HashInput} (u : HashOutput) (hx : s.cache x = none)
    (hi : K.initial x = none) {f0 : FIn} (hxf : x = f0.input K.p) :
    K.wsum g (s.store x u) = K.wsum g s + (if Recd s f0 then g f0 * cwNew s f0 (truncateHash u) else 0) := by
  unfold wsum
  have h := sum_single (fun f => if Recd s f then g f * K.cw s f else 0)
    (fun f => if Recd (s.store x u) f then g f * K.cw (s.store x u) f else 0) f0 (fun f hf => by
      have hne : x ≠ f.input K.p := fun h => hf (fleaf_inj (hxf.symm.trans h)).symm
      rw [K.cw_store_other u hx hi hne]
      rfl) (by
      have hnfe : ¬K.FE s f0 := fun ⟨w, hw⟩ => by
        have h1 := hw.1
        rw [← hxf, hx] at h1
        cases h1
      simp only [K.cw_of_not_fe hnfe, mul_zero, ite_self])
  rw [h, K.cw_store_new u hx hi hxf]
  rfl

theorem mean_new (g : FIn → ℝ≥0∞) (s : St) (f0 : FIn) :
    ∑' u, Pr{let x ← ($ᵗ HashOutput : ProbComp HashOutput)}[x = u] *
        (if Recd s f0 then g f0 * cwNew s f0 (truncateHash u) else 0) = if Recd s f0 then ν * g f0 else 0 := by
  by_cases hr : Recd s f0
  · simp only [ite_eq_left hr]
    rw [mean_trunc (fun t => g f0 * cwNew s f0 t)]
    have := meanD_cwNew s f0 (g f0)
    simp only [mul_comm (g f0)] at this ⊢
    exact this
  · simp only [ite_eq_right hr, mul_zero, tsum_zero]

theorem wsum_record (g : FIn → ℝ≥0∞) (s : St) (g0 : Coordinate × Digest)
    (h : ∀ f : FIn, (f.inC, f.v) = g0 → K.cw s f ≠ 0 → g0 ∈ s.guesses) :
    K.wsum g (s.record g0) = K.wsum g s := by
  unfold wsum
  refine Finset.sum_congr rfl fun f _ => ?_
  have hcw : K.cw (s.record g0) f = K.cw s f := K.cw_congr1 f (fun _ => Iff.rfl) rfl
  rw [hcw]
  by_cases hf : (f.inC, f.v) = g0
  · by_cases hc : K.cw s f = 0
    · simp [hc]
    · have hmem := h f hf hc
      have h1 : Recd (s.record g0) f := List.mem_cons.2 (Or.inl hf)
      have h2 : Recd s f := by unfold Recd; rw [hf]; exact hmem
      rw [ite_eq_left h1, ite_eq_left h2]
  · have hiff : Recd (s.record g0) f ↔ Recd s f := by
      unfold Recd
      simp only [DebtState.record, List.mem_cons]
      constructor
      · rintro (h | h)
        · exact absurd h hf
        · exact h
      · exact Or.inr
    simp only [hiff]

/-! ### One ordinary query -/

section Model

variable (M : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (hMp : M.parse = HiddenGraph.parse K.p (candidateActive K.p))
  (hMi : M.incoming = Address.inputCoordinate)

include hMp hMi in
/-- A parsed query reading the secret of a FORS leaf with its payload is that leaf query's input. -/
theorem input_of_guess {x : HashInput} {a : Address} {v : Digest} (hp : M.parse x = some (a, v)) {f : FIn}
    (hf : (M.incoming a, v) = (f.inC, f.v)) : x = f.input K.p := by
  rw [hMp] at hp
  obtain ⟨hx, -⟩ := (parse_some_iff _ _ x (a, v)).1 hp
  rw [hMi] at hf
  cases a with
  | chain lay tree leaf chainIdx step =>
      simp only [Address.inputCoordinate, FIn.inC, Prod.mk.injEq] at hf
      cases hf.1
  | fleaf index κ leaf =>
      rw [fin_eq_of_inC hf, hx]
      rfl

include hMp hMi in
/-- A fresh FORS leaf input carries no guess record. -/
theorem not_recd_of_fresh {s : St} (hgc : ForsPotential.GuessCached M s) {f : FIn}
    (hx : s.cache (f.input K.p) = none) : ¬Recd s f := by
  intro hr
  obtain ⟨x', a, v, hp, hg, hc⟩ := hgc _ hr
  have := K.input_of_guess M hMp hMi hp hg.symm
  rw [this, hx] at hc
  exact hc rfl

include hMp hMi in
/-- **One ordinary query.** The recorded contact weights keep their mean, except that a fresh FORS
leaf query at an unexposed read coordinate adds `2^-128` times its coefficient. -/
theorem wsum_ordinary {s : St} (hinv : K.Inv s) (hgc : ForsPotential.GuessCached M s) (x : HashInput)
    (g : FIn → ℝ≥0∞) (C : ℝ≥0∞) (hC : ∀ f : FIn, x = f.input K.p → s.known f.inC = none → g f ≤ C) :
    ∑' r, Pr{let y ← ordinaryStep M x s.known s}[y = r] * K.wsum g r.2 ≤
      K.wsum g s + ν * C * (if IsFleafIn K.p x then 1 else 0) := by
  -- a fresh read without a new record keeps the mean
  have hread : ∀ s1 : St, s1.cache = s.cache → s1.known = s.known → s1.guesses = s.guesses →
      ∑' r, Pr{let y ← readOutside x s1}[y = r] * K.wsum g r.2 ≤ K.wsum g s := by
    intro s1 hcache hknown hguess
    have hs1 : s1 = s := by
      cases s1; cases s
      simp only at hcache hknown hguess
      rw [hcache, hknown, hguess]
    subst hs1
    cases hc : s1.cache x with
    | some u =>
        rw [readOutside_cached x s1 u hc, OracleComp.tsum_prEvent_pure_mul]
    | none =>
        rw [readOutside_fresh x s1 hc, OracleComp.tsum_prEvent_map_mul]
        have hi := initial_none_of_fresh K.initial s1 hinv.prepared x hc
        by_cases hF : ∃ f0 : FIn, x = f0.input K.p
        · obtain ⟨f0, hxf⟩ := hF
          have hnr : ¬Recd s1 f0 := K.not_recd_of_fresh M hMp hMi hgc (by rw [← hxf]; exact hc)
          simp only [K.wsum_store_new g _ hc hi hxf, ite_eq_right hnr, add_zero]
          rw [ENNReal.tsum_mul_right]
          exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)
        · push Not at hF
          simp only [K.wsum_store_other g _ hc hi hF]
          rw [ENNReal.tsum_mul_right]
          exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)
  cases hp : M.parse x with
  | none =>
      simp only [ordinaryStep, hp]
      exact le_trans (hread s rfl rfl rfl) le_self_add
  | some q =>
      obtain ⟨a, v⟩ := q
      cases hk : s.known (M.incoming a) with
      | none =>
          simp only [ordinaryStep, hp, hk]
          set g0 : Coordinate × Digest := (M.incoming a, v) with hg0
          have hrec : ∀ f : FIn, (f.inC, f.v) = g0 → x = f.input K.p := fun f hf =>
            K.input_of_guess M hMp hMi hp hf.symm
          cases hc : s.cache x with
          | some u =>
              have hc' : (s.record g0).cache x = some u := hc
              rw [readOutside_cached x _ u hc', OracleComp.tsum_prEvent_pure_mul]
              refine le_trans (le_of_eq (K.wsum_record g s g0 fun f hf hcw => ?_)) le_self_add
              have hfe : K.FE s f := by
                by_contra hn
                exact hcw (K.cw_of_not_fe hn)
              obtain ⟨w, hw⟩ := hfe
              have hxf := hrec f hf
              rw [← hxf] at hw
              have hq : HiddenGraph.parse K.p (candidateActive K.p) x = some (a, v) := by rw [← hMp, hp]
              have hk' : s.known (a, v).1.inputCoordinate = none := by rw [← hMi]; exact hk
              have := hinv.guessed x w (a, v) hw hq hk'
              rw [hg0, hMi]
              exact this
          | none =>
              have hc' : (s.record g0).cache x = none := hc
              rw [readOutside_fresh x _ hc', OracleComp.tsum_prEvent_map_mul]
              have hi := initial_none_of_fresh K.initial s hinv.prepared x hc
              have hrec0 : K.wsum g (s.record g0) = K.wsum g s := K.wsum_record g s g0 fun f hf hcw => by
                exfalso
                have hnfe : ¬K.FE s f := fun ⟨w, hw⟩ => by
                  have h1 := hw.1
                  rw [← hrec f hf, hc] at h1
                  cases h1
                exact hcw (K.cw_of_not_fe hnfe)
              by_cases hF : ∃ f0 : FIn, x = f0.input K.p
              · obtain ⟨f0, hxf⟩ := hF
                simp only [K.wsum_store_new g _ hc' hi hxf, hrec0, mul_add]
                rw [tsum_add, ENNReal.tsum_mul_right, Ctx.mean_new g (s.record g0) f0]
                have hIs : IsFleafIn K.p x := ⟨f0, hxf⟩
                rw [ite_eq_left hIs, mul_one]
                refine add_le_add (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)) ?_
                split_ifs
                · refine mul_le_mul_right (hC f0 hxf ?_) _
                  -- the read coordinate of the new query is the guessed one
                  have hp' : M.parse (f0.input K.p) = some (a, v) := by rw [← hxf]; exact hp
                  rw [hMp] at hp'
                  obtain ⟨hxe, -⟩ := (parse_some_iff _ _ _ (a, v)).1 hp'
                  have hfe : f0.input K.p = HiddenGraph.input K.p
                      (Address.fleaf f0.index f0.κ f0.leaf, f0.v) := rfl
                  have hav := input_injective K.p (hxe.symm.trans hfe)
                  rw [hMi] at hk
                  rw [Prod.mk.injEq] at hav
                  rw [hav.1] at hk
                  exact hk
                · exact bot_le
              · push Not at hF
                simp only [K.wsum_store_other g _ hc' hi hF, hrec0]
                rw [ENNReal.tsum_mul_right]
                exact le_trans (mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)) le_self_add
      | some canonical =>
          by_cases heq : v = canonical
          · simp only [ordinaryStep, hp, hk, ite_eq_left heq]
            rw [OracleComp.tsum_prEvent_map_mul]
            exact le_trans (K.wsum_sample_le g s _) le_self_add
          · simp only [ordinaryStep, hp, hk, ite_eq_right heq]
            exact le_trans (hread s rfl rfl rfl) le_self_add

end Model

end Ctx

end FORS.Security.PotentialA
end

end

-- FORS/SmallBudget/Linear/Payoff.lean
section

@[expose] public section

/-! The refined events of a final state against the payoff of the linear potential. The
prepared cache holds structural inputs and the encoding search queries only, and no search
answer decodes to a unit neighbour of the prepared word. So, for any table extending the
exposed coordinates, a first-order hit or a correct guess is a hit of the first-order targeting,
the WOTS events are WOTS events of the state, two FORS contacts are a pair of the payoff, and a
FORS contact is a contact without guess record or a recorded contact (both against the table). -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.PotentialA

variable [Params]

open Concrete Completeness _root_.FORS.Security.Graph HiddenGraph HiddenDebt HiddenBridge HiddenCost HiddenReveal EncodingCode
  TargetAssignment

set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.propDecidable
attribute [local irreducible] ReferenceChoice.selection encodingAttemptLimit

section Prepared

variable (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
  (hprepared : prepared ∈ support (preparation parameterOutput fixed highs remaining))

include hprepared in
/-- **Origin of a prepared entry.** A structural input, or an encoding search query whose answer
decodes to nothing or to the prepared word. -/
theorem prepared_origin (input : HashInput) (answer : HashOutput) (hcache : prepared.2 input = some answer) :
    (∃ position : Position, ¬IsRowPosition position ∧
      ∃ payload, input = tweakableHashInput (truncateHash parameterOutput) position.domain payload) ∨
    ∃ (key : OtsKey) (counter : Counter), input = Wots.encodingInput (truncateHash parameterOutput) key.1 key.2.1
        key.2.2 (keyMessages (sampleData parameterOutput fixed highs remaining) key) counter ∧
      (TargetSum.decodeDigest (truncateHash answer) = none ∨
        TargetSum.decodeDigest (truncateHash answer) = some (preparedWord prepared.1 key)) := by
  obtain ⟨f, hf⟩ := QueryCache.exists_agreesWithFn prepared.2
  have hsearch := (preparation_support _ _ _ prepared hprepared f hf).2
  rcases Graph.hash_cache_origin _ _ prepared.1 prepared.2 hprepared f hf input answer hcache with
    hstruct | hquery
  · left
    obtain ⟨position, hmem, rfl⟩ : ∃ position ∈ graphOrder (structActive (truncateHash parameterOutput)),
        input = canonicalGraphInput (truncateHash parameterOutput)
          (GraphCorrectness.materialOts (splitMaterial parameterOutput highs remaining fixed))
          (GraphCorrectness.materialFts (splitMaterial parameterOutput highs remaining fixed)) position
          (Assembly.labelsOf (splitMaterial parameterOutput highs remaining fixed)
            (splitAnswers highs remaining fixed)) := by
      by_contra hno
      push Not at hno
      have hnone := programGraphCache_empty_none (truncateHash parameterOutput)
        (GraphCorrectness.materialOts (splitMaterial parameterOutput highs remaining fixed))
        (GraphCorrectness.materialFts (splitMaterial parameterOutput highs remaining fixed))
        (Assembly.labelsOf (splitMaterial parameterOutput highs remaining fixed) (splitAnswers highs remaining fixed))
        _ input hno
      unfold structCache at hstruct
      rw [splitMaterial_parameter, hnone] at hstruct
      cases hstruct
    exact ⟨position, ((mem_graphOrder _ _).mp hmem).2, _, rfl⟩
  · right
    have hquery' : input ∈ queriedInputs f (Concrete.sequenceFin fun lay : Layer =>
        Concrete.sequenceFin fun tree : TreeIndex => Concrete.sequenceFin fun leaf : LeafIndex =>
          ReferenceChoice.search (truncateHash parameterOutput) lay tree leaf
            (keyMessages (sampleData parameterOutput fixed highs remaining) (lay, tree, leaf))
            encodingAttemptLimit 0) := by
      unfold searchAll at hquery
      rw [queriedInputs_bind, queriedInputs_pure, List.append_nil] at hquery
      exact hquery
    obtain ⟨lay, h1⟩ := queriedInputs_sequenceFin_mem f _ hquery'
    obtain ⟨tree, h2⟩ := queriedInputs_sequenceFin_mem f _ h1
    obtain ⟨leaf, hleaf⟩ := queriedInputs_sequenceFin_mem f _ h2
    obtain ⟨counter, rfl, hcase⟩ := ReferenceChoice.search_query_classification f _ lay tree leaf _
      encodingAttemptLimit 0 _ hleaf
    refine ⟨(lay, tree, leaf), counter, rfl, ?_⟩
    have hanswer : f (Wots.encodingInput (truncateHash parameterOutput) lay tree leaf
        (keyMessages (sampleData parameterOutput fixed highs remaining) (lay, tree, leaf)) counter) = answer :=
      hf hcache
    rcases hcase with hnone | hsome
    · left
      rw [← hanswer]
      simpa only [encode, evalWithAnswerFn_bind, eval_tweakableHash, evalWithAnswerFn_pure, Wots.encodingInput]
        using hnone
    · right
      cases hfe : Prefix.firstEncoding f (truncateHash parameterOutput) lay tree leaf
          (keyMessages (sampleData parameterOutput fixed highs remaining) (lay, tree, leaf)) encodingAttemptLimit 0 with
      | none =>
          rw [hfe] at hsome
          cases hsome
      | some pair =>
          rw [hfe, Option.map_some, Option.some.injEq] at hsome
          have hctr := (Wots.encodingInput_injective _ _ _ _ hsome).2
          have hsound := ReferenceChoice.firstEncoding_sound f _ lay tree leaf _ encodingAttemptLimit 0
            pair.1 pair.2 hfe
          have hdec := Wots.decode_of_encode f _ lay tree leaf _ pair.1 pair.2 hsound
          rw [hctr, hanswer] at hdec
          have hw : preparedWord prepared.1 (lay, tree, leaf) = pair.2 := by
            unfold preparedWord
            rw [← hsearch (lay, tree, leaf), hfe]
            rfl
          rw [hw]
          exact hdec

theorem position_domain_chain {position : Position} {lay : Layer} {tree : TreeIndex} {leaf : LeafIndex}
    {chain : ChainIndex} {step : ChainStep} (h : position.domain = .chain lay tree leaf chain step) :
    IsRowPosition position := by
  cases position <;> simp [Position.domain] at h
  trivial

theorem position_domain_fleaf {position : Position} {index : Index} {κ : FTree} {leaf : FLeaf}
    (h : position.domain = .forsLeaf index κ leaf) : IsRowPosition position := by
  cases position <;> simp [Position.domain] at h
  trivial

theorem position_domain_enc {position : Position} {lay : Layer} {tree : TreeIndex} {leaf : LeafIndex}
    (h : position.domain = .encoding lay tree leaf) : False := by
  cases position <;> simp [Position.domain] at h

include hprepared in
/-- The prepared cache holds no chain input. -/
theorem prepared_not_chain {l : OtsKey} {i : ChainIndex} {st : ChainStep} {v : Digest} {a : HashOutput}
    (h : prepared.2 (chainInput (truncateHash parameterOutput) l i st v) = some a) : False := by
  rcases prepared_origin parameterOutput fixed highs remaining prepared hprepared _ a h with
    ⟨position, hrow, payload, heq⟩ | ⟨leaf, counter, heq, -⟩
  · exact hrow (position_domain_chain (domain_eq_of_input heq trivial (Position.domain_inRange _)).1.symm)
  · exact chainInput_ne_enc heq

include hprepared in
/-- The prepared cache holds no FORS leaf query. -/
theorem prepared_not_fleaf {f : FIn} {a : HashOutput}
    (h : prepared.2 (f.input (truncateHash parameterOutput)) = some a) : False := by
  rcases prepared_origin parameterOutput fixed highs remaining prepared hprepared _ a h with
    ⟨position, hrow, payload, heq⟩ | ⟨leaf', counter, heq, -⟩
  · exact hrow (position_domain_fleaf (domain_eq_of_input heq trivial (Position.domain_inRange _)).1.symm)
  · exact enc_ne_fleaf heq.symm

set_option maxRecDepth 2000 in
include hprepared in
/-- No prepared encoding answer decodes to a unit neighbour of the prepared word. -/
theorem prepared_no_marker {l : OtsKey} {msg : HashInput} {ctr : Counter} {a : HashOutput} {i : ChainIndex}
    (h : prepared.2 (Wots.encodingInput (truncateHash parameterOutput) l.1 l.2.1 l.2.2 msg ctr) = some a)
    (hm : truncateHash a ∈ decodingDigests (unitNeighbors (preparedWord prepared.1 l) i)) : False := by
  obtain ⟨word, hword, hdec⟩ := mem_decodingDigests.1 hm
  have hne := (mem_unitNeighbors.1 hword).ne
  rcases prepared_origin parameterOutput fixed highs remaining prepared hprepared _ a h with
    ⟨position, -, payload, heq⟩ | ⟨leaf, counter, heq, hcase⟩
  · exact position_domain_enc (domain_eq_of_input heq trivial (Position.domain_inRange _)).1.symm
  · obtain ⟨rfl, -, -⟩ := enc_inj heq
    rcases hcase with hnone | hsome
    · rw [hdec] at hnone
      cases hnone
    · rw [hdec, Option.some.injEq] at hsome
      exact hne hsome

end Prepared

/-! ### The refined events of a final state -/

section Events

variable (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
  (remaining : RemainingOutputs) (prepared : (OtsKey → Option (Counter × Encoding)) × QueryCache HashSpec)
  (hprepared : prepared ∈ support (preparation parameterOutput fixed highs remaining))
  (known : Knowledge Coordinate) (ρ : ℝ) (s : St)
  (hinv : (ctxA parameterOutput fixed highs remaining prepared known ρ).Inv s)
  (T : Coordinate → Digest) (hT : tableExtending s.known T = T)

/-- A FORS contact carrying its guess record, at a given leaf. -/
def RecordedContactAt (K : Ctx) (index : Index) (κ : FTree) (leaf : FLeaf) : Prop :=
  ∃ v, K.FCT T s ⟨index, κ, leaf, v⟩ ∧ Ctx.Recd s ⟨index, κ, leaf, v⟩

include hinv hT in
theorem anchor_value {c : Coordinate}
    (hc : (ctxA parameterOutput fixed highs remaining prepared known ρ).Anchor c) :
    T c = (ctxA parameterOutput fixed highs remaining prepared known ρ).F c := by
  have hag := (ForsPotential.agrees_iff_extending _ T).2 hT
  exact hag c _ (hinv.anchored c hc)

theorem initial_none_of_not {x : HashInput} (h : ∀ a, prepared.2 x = some a → False) : prepared.2 x = none := by
  cases hx : prepared.2 x with
  | none => rfl
  | some a => exact (h a hx).elim

include hprepared hinv hT in
/-- **First-order hits.** A cached hit of the first-order targets of any table extending the
exposed coordinates is a hit of the targeting. -/
theorem hit_of_bad
    (hfix : tableExtending (knownOf (truncateHash parameterOutput) fixed) T = T)
    (hbad : CacheMatch.Bad (targetsA (truncateHash parameterOutput) prepared.1
      (compTable parameterOutput fixed highs remaining T prepared.1)) s.cache) :
    Hit (ctxA parameterOutput fixed highs remaining prepared known ρ).tg prepared.2 T s := by
  obtain ⟨input, answer, hcache, hmem⟩ := hbad
  have hmsg : ¬ForsSigner.IsMsgInput input := fun hd => by simp [targetsA, hd] at hmem
  have hsec : ¬SecondOrderInput (truncateHash parameterOutput) prepared.1 input := fun h => by
    simp [targetsA, h] at hmem
  replace hmem : truncateHash answer ∈ TargetAssignment.targets (truncateHash parameterOutput)
      (compTable parameterOutput fixed highs remaining T prepared.1) input := by
    simpa [targetsA, hsec, hmsg] using hmem
  have hag := (ForsPotential.agrees_iff_extending _ T).2 hT
  cases hinit : prepared.2 input with
  | some old =>
      exfalso
      have hsame := hinv.prepared input old hinit
      rw [hcache, Option.some.injEq] at hsame
      subst hsame
      exact prepared_clean parameterOutput fixed highs remaining prepared hprepared T input answer hinit hmem
  | none =>
      have hkind : (ctxA parameterOutput fixed highs remaining prepared known ρ).tg.kind input =
          (sampleTargeting parameterOutput fixed highs remaining prepared.1).kind input := ite_eq_right hsec
      rcases target_kind parameterOutput fixed highs remaining T hfix prepared.1 input _ hmsg hmem with
        hfixed | ⟨coordinate, hhidden, hvalue⟩
      · exact Or.inl (Or.inl ⟨input, answer, _, hcache, hinit, hkind.trans hfixed, rfl⟩)
      · exact hit_of_debt hag coordinate (Or.inr ⟨input, answer, hcache, hinit, hkind.trans hhidden, hvalue⟩)

include hT in
/-- **Correct guesses** are hits of the targeting. -/
theorem hit_of_correctGuess (h : CorrectGuess T s) :
    Hit (ctxA parameterOutput fixed highs remaining prepared known ρ).tg prepared.2 T s := by
  have hag := (ForsPotential.agrees_iff_extending _ T).2 hT
  obtain ⟨guess, hguess, hcorrect⟩ := h
  refine hit_of_debt hag guess.1 (Or.inl ?_)
  change (guess.1, T guess.1) ∈ s.guesses
  rw [hcorrect]
  exact hguess

include hprepared hinv hT in
set_option maxRecDepth 2000 in
/-- **WOTS events.** -/
theorem wotsBad_of_event (h : WotsEvent (truncateHash parameterOutput) prepared.1 T s.cache) :
    (ctxA parameterOutput fixed highs remaining prepared known ρ).WotsBad s := by
  set K := ctxA parameterOutput fixed highs remaining prepared known ρ with hK
  obtain ⟨leaf, hl, hev⟩ := h
  have hfront : ∀ chain, frontierValue prepared.1 T leaf chain = K.front leaf chain := fun chain =>
    anchor_value parameterOutput fixed highs remaining prepared known ρ s hinv T hT ⟨hl, le_rfl⟩
  have hchain : ∀ (chain : ChainIndex) (st : ChainStep) (v : Digest) (a : HashOutput),
      s.cache (chainInput (truncateHash parameterOutput) leaf chain st v) = some a →
      K.Fr s (chainInput K.p leaf chain st v) a := fun chain st v a hc =>
    ⟨hc, initial_none_of_not prepared (fun a' h => prepared_not_chain parameterOutput fixed highs remaining
      prepared hprepared h)⟩
  have hcontact : ∀ chain, ContactAt (truncateHash parameterOutput) prepared.1 T s.cache leaf chain →
      (K.ContactB s leaf chain).Nonempty := by
    rintro chain ⟨step, payload, answer, hstep, -, hc, hv⟩
    exact ⟨payload, _, answer, ⟨step, hstep, rfl⟩, hchain chain step payload answer hc, hv.trans (hfront chain)⟩
  have hmarker : ∀ chain, MarkerAt (truncateHash parameterOutput) prepared.1 s.cache leaf chain →
      K.Marker s leaf chain := by
    rintro chain ⟨message, counter, answer, candidate, hlen, hc, hdec, hnb⟩
    have hm : truncateHash answer ∈ K.markSet leaf chain :=
      mem_decodingDigests.2 ⟨candidate, mem_unitNeighbors.2 hnb, hdec⟩
    refine ⟨message, counter, answer, hlen, ⟨hc, initial_none_of_not prepared fun a' h' => ?_⟩, hm⟩
    have hsame := hinv.prepared _ a' h'
    have hc' : s.cache (Wots.encodingInput K.p leaf.1 leaf.2.1 leaf.2.2 message counter) = some answer := hc
    rw [hc', Option.some.injEq] at hsame
    subst hsame
    exact prepared_no_marker parameterOutput fixed highs remaining prepared hprepared h' hm
  refine ⟨leaf, hl, ?_⟩
  rcases hev with ⟨chain, first, second, payload, answer, answer', hfs, hsw, hc1, hc2, hv⟩ |
    ⟨chain, hc, hm⟩ | ⟨chain, chain', hne, hc, hc'⟩
  · refine Or.inl ⟨chain, truncateHash answer, ?_, ?_⟩
    · exact ⟨_, answer', ⟨second, hsw, rfl⟩, hchain chain second _ answer' hc2, hv.trans (hfront chain)⟩
    · have hw : (K.w leaf chain).val = (preparedWord prepared.1 leaf chain).val := rfl
      exact ⟨_, answer, ⟨first, payload, by omega, rfl⟩, hchain chain first payload answer hc1, rfl⟩
  · exact Or.inr (Or.inl ⟨chain, hcontact chain hc, hmarker chain hm⟩)
  · exact Or.inr (Or.inr ⟨chain, chain', hne, hcontact chain hc, hcontact chain' hc'⟩)

include hprepared in
theorem fContact_of_at {index : Index} {κ : FTree} {leaf : FLeaf}
    (h : FContactAt (truncateHash parameterOutput) T s.cache index κ leaf) :
    ∃ v, (ctxA parameterOutput fixed highs remaining prepared known ρ).FCT T s ⟨index, κ, leaf, v⟩ := by
  obtain ⟨payload, answer, -, hc, hv⟩ := h
  exact ⟨payload, answer, ⟨hc, initial_none_of_not prepared fun a' h' =>
    prepared_not_fleaf parameterOutput fixed highs remaining prepared hprepared (f := ⟨_, _, _, _⟩) h'⟩, hv⟩

include hprepared in
/-- **Two FORS contacts** at different leaves of one index are a pair of the payoff. -/
theorem twoFors_of_contacts (h : TwoForsContacts (truncateHash parameterOutput) T s.cache) :
    ∃ f g, f.Rel g ∧ (ctxA parameterOutput fixed highs remaining prepared known ρ).FCT T s f ∧
      (ctxA parameterOutput fixed highs remaining prepared known ρ).FCT T s g := by
  obtain ⟨index, κ, leaf, κ', leaf', hne, hc, hc'⟩ := h
  obtain ⟨v, hf⟩ := fContact_of_at parameterOutput fixed highs remaining prepared hprepared known ρ s T hc
  obtain ⟨v', hf'⟩ := fContact_of_at parameterOutput fixed highs remaining prepared hprepared known ρ s T hc'
  exact ⟨⟨index, κ, leaf, v⟩, ⟨index, κ', leaf', v'⟩, ⟨rfl, hne⟩, hf, hf'⟩

include hprepared in
/-- **A FORS contact** is a contact without guess record or a recorded contact. -/
theorem fContactAt_split {index : Index} {κ : FTree} {leaf : FLeaf}
    (h : FContactAt (truncateHash parameterOutput) T s.cache index κ leaf) :
    (∃ f, (ctxA parameterOutput fixed highs remaining prepared known ρ).FCT T s f ∧ ¬Ctx.Recd s f) ∨
      RecordedContactAt s T (ctxA parameterOutput fixed highs remaining prepared known ρ) index κ leaf := by
  obtain ⟨v, hf⟩ := fContact_of_at parameterOutput fixed highs remaining prepared hprepared known ρ s T h
  by_cases hg : Ctx.Recd s ⟨index, κ, leaf, v⟩
  · exact Or.inr ⟨v, hf, hg⟩
  · exact Or.inl ⟨_, hf, hg⟩

include hprepared in
/-- **FORS contacts at revealed secrets.** Without a guess record they are a payoff event; what
remains is a recorded contact whose secret is revealed. -/
theorem revealedContact_split (reveals : List Coordinate)
    (h : RevealedContact (truncateHash parameterOutput) T s.cache reveals) :
    (∃ f, (ctxA parameterOutput fixed highs remaining prepared known ρ).FCT T s f ∧ ¬Ctx.Recd s f) ∨
      ∃ index κ leaf, Coordinate.fors index κ leaf 0 ∈ reveals ∧
        RecordedContactAt s T (ctxA parameterOutput fixed highs remaining prepared known ρ) index κ leaf := by
  obtain ⟨index, κ, leaf, hrev, hc⟩ := h
  rcases fContactAt_split parameterOutput fixed highs remaining prepared hprepared known ρ s T hc with hng | hrec
  · exact Or.inl hng
  · exact Or.inr ⟨index, κ, leaf, hrev, hrec⟩

/-- A near cover whose contact carries its guess record. -/
def ForsNearRecorded (K : Ctx) (root : Digest) (outcome : Outcome) (reveals : List Coordinate) : Prop :=
  SigningTranscript.Valid outcome.2.1 ∧
  ∃ digest, cachedDigest s.cache K.p root outcome.1.message outcome.1.signature.randomness = some digest ∧
    Landed K.p (digestIndex digest) ∧
    (∀ entry ∈ outcome.2.1, ∀ signature, entry.2 = some signature →
      ¬(entry.1 = outcome.1.message ∧ signature.randomness = outcome.1.signature.randomness)) ∧
    ∃ κ, RecordedContactAt s T K (digestIndex digest) κ (digestLeaves digest κ) ∧
      ∀ κ' ≠ κ, TreeCov (revealedSet reveals) (fullDigestView digest) κ'

include hprepared in
/-- **Near covers.** Without a guess record the contact is a payoff event; what remains is a near
cover with a recorded contact. -/
theorem forsNear_split (root : Digest) (outcome : Outcome) (reveals : List Coordinate)
    (h : ForsNear (truncateHash parameterOutput) T s.cache root outcome reveals) :
    (∃ f, (ctxA parameterOutput fixed highs remaining prepared known ρ).FCT T s f ∧ ¬Ctx.Recd s f) ∨
      ForsNearRecorded s T (ctxA parameterOutput fixed highs remaining prepared known ρ) root outcome reveals := by
  obtain ⟨hvalid, digest, hdigest, hland, hunsigned, κ, hc, hcov⟩ := h
  rcases fContactAt_split parameterOutput fixed highs remaining prepared hprepared known ρ s T hc with hng | hrec
  · exact Or.inl hng
  · exact Or.inr ⟨hvalid, digest, hdigest, hland, hunsigned, κ, hrec, hcov⟩

include hprepared hinv hT in
/-- **The refined bad event.** Every component of `badA` of a final state is a payoff event, a
recorded FORS contact at a revealed secret, a near cover with a recorded contact, or a cover. -/
theorem badA_split (hfix : tableExtending (knownOf (truncateHash parameterOutput) fixed) T = T)
    (res : Option Outcome) (reveals : List Coordinate) (entries : List (Entry HashInput))
    (h : badA parameterOutput fixed highs remaining prepared.1 T (((res, reveals), entries), s.cache)) :
    payoffA parameterOutput fixed highs remaining prepared known ρ T s = 1 ∨
      (∃ index κ leaf, Coordinate.fors index κ leaf 0 ∈ reveals ∧
        RecordedContactAt s T (ctxA parameterOutput fixed highs remaining prepared known ρ) index κ leaf) ∨
      ∃ outcome, res = some outcome ∧
        (ForsNearRecorded s T (ctxA parameterOutput fixed highs remaining prepared known ρ)
            (sampleData parameterOutput fixed highs remaining).root outcome reveals ∨
          ForsCover (truncateHash parameterOutput) (sampleData parameterOutput fixed highs remaining).root
            outcome reveals s.cache) := by
  set K := ctxA parameterOutput fixed highs remaining prepared known ρ with hK
  have hpay : ∀ P : Prop, (P → Hit K.tg prepared.2 T s ∨ K.WotsBad s ∨ (∃ f, K.FCT T s f ∧ ¬Ctx.Recd s f) ∨
      (∃ f g, f.Rel g ∧ K.FCT T s f ∧ K.FCT T s g)) → P →
      payoffA parameterOutput fixed highs remaining prepared known ρ T s = 1 := by
    intro P hP hp
    unfold payoffA Ctx.payoff
    exact ite_eq_left (hP hp)
  rcases h with hhit | hw | hrev | htwo | ⟨outcome, hres, hnear | hcov⟩
  · exact Or.inl (hpay _ (fun h => Or.inl (hit_of_bad parameterOutput fixed highs remaining prepared hprepared
      known ρ s hinv T hT hfix h)) hhit)
  · exact Or.inl (hpay _ (fun h => Or.inr (Or.inl (wotsBad_of_event parameterOutput fixed highs remaining
      prepared hprepared known ρ s hinv T hT h))) hw)
  · rcases revealedContact_split parameterOutput fixed highs remaining prepared hprepared known ρ s T
      reveals hrev with hng | hrec
    · exact Or.inl (hpay _ (fun h => Or.inr (Or.inr (Or.inl h))) hng)
    · exact Or.inr (Or.inl hrec)
  · exact Or.inl (hpay _ (fun h => Or.inr (Or.inr (Or.inr (twoFors_of_contacts parameterOutput fixed highs
      remaining prepared hprepared known ρ s T h)))) htwo)
  · rcases forsNear_split parameterOutput fixed highs remaining prepared hprepared known ρ s T _ outcome
      reveals hnear with hng | hrec
    · exact Or.inl (hpay _ (fun h => Or.inr (Or.inr (Or.inl h))) hng)
    · exact Or.inr (Or.inr ⟨outcome, hres, Or.inl hrec⟩)
  · exact Or.inr (Or.inr ⟨outcome, hres, Or.inr hcov⟩)

end Events

/-! ### Final states of interpreted runs -/

/-- The invariant holds at every final state of an interpreted run. -/
theorem inv_interp (K : Ctx) (M : HiddenRows.Model HashInput HashOutput Address Coordinate)
    (hMp : M.parse = HiddenGraph.parse K.p (candidateActive K.p)) (hMi : M.incoming = Address.inputCoordinate)
    (tg' : Targeting HashInput HashOutput Coordinate) (initial' : QueryCache HashSpec) {α : Type}
    (comp : OracleComp (SourceCostSpec HashInput HashOutput Coordinate) α) :
    ∀ budget (s : St), K.Inv s → ∀ out ∈ support (interp tg' initial' M comp budget s), K.Inv out.2 := by
  induction comp using OracleComp.inductionOn with
  | pure value =>
      intro budget s hs out hout
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      rw [hout]
      exact hs
  | query_bind input next ih =>
      intro budget s hs out hout
      rw [interp_query_bind] at hout
      split_ifs at hout with hcost
      · rw [support_bind] at hout
        simp only [Set.mem_iUnion, support_map, Set.mem_image] at hout
        obtain ⟨result, hresult, inner, hinner, rfl⟩ := hout
        exact ih result.1 _ result.2 (K.inv_step M hMp hMi input s hs result hresult) inner hinner
      · rw [support_pure, Set.mem_singleton_iff] at hout
        rw [hout]
        exact hs

end FORS.Security.PotentialA
end

end

-- FORS/SmallBudget/Contact/PaidPotential.lean
section

@[expose] public section

/-! **Paid potentials of the lazy run.** A potential of the state, the cached landed pairs, the
signing log, the disclosed views, the reveals and the remaining budget pays a final value of the
run if a new pair, any other ordinary query (up to a payment per query of a class), a signing call
on a fresh message and the end of the game are paid. A query of one digest call of a new pair
presamples the other calls. The invariants carried along: the invariant of the linear potential,
the pair and count invariants, guesses backed by cached queries, and exposed reveals. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsPotential

variable [Params]

open FORS.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenBridge
open PotentialA

attribute [local instance] Classical.propDecidable

/-! ### Reveals are exposed -/

/-- Revealed coordinates are exposed at the end of a run. -/
theorem interp_reveals_known {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
    (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)
    {H : Type} [HonestInputs H HashInput]
    {α : Type} (computation : OracleComp (SourceCostSpec HashInput HashOutput Coordinate H) α) :
    ∀ budget (s : State), ∀ out ∈ support (interp tg initial model computation budget s),
      ∀ c ∈ out.1.2.1, out.2.known c ≠ none := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget s out hout c hc
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      cases hc
  | query_bind input next ih =>
      intro budget s out hout c hc
      rw [interp_query_bind] at hout
      split_ifs at hout with hcost
      · rw [support_bind] at hout
        simp only [Set.mem_iUnion, support_map, Set.mem_image] at hout
        obtain ⟨result, hresult, inner, hinner, rfl⟩ := hout
        show inner.2.known c ≠ none
        change c ∈ HiddenBridge.revealed input ++ inner.1.2.1 at hc
        rcases List.mem_append.1 hc with hc | hc
        · rcases input with (draw | (bytes | coordinate)) | (amount | honest)
          · cases hc
          · cases hc
          · simp only [HiddenBridge.revealed, List.mem_singleton] at hc
            subst hc
            change result ∈ support (sampleCoordinate _ s) at hresult
            have hexp := sampleCoordinate_expose _ s result hresult
            have hext := interp_extends tg initial model (next result.1) _ result.2 inner hinner
            have hres : result.2.known c = some result.1 := by
              rw [hexp]
              simp [DebtState.expose, QueryCache.cacheQuery_self]
            rw [hext.2.1 _ _ hres]
            exact Option.some_ne_none _
          · cases hc
          · cases hc
        · exact ih result.1 _ result.2 inner hinner c hc
      · rw [support_pure, Set.mem_singleton_iff] at hout
        subst hout
        cases hc

/-! ### The invariants -/

section Defs

variable (K : Ctx) (data : PublicData) (Qtot : ℕ) (model : HiddenRows.Model HashInput HashOutput Address Coordinate)

/-- **The invariants of the lazy run.** -/
structure BInvF (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View) (R : List Coordinate)
    (budget : ℕ) : Prop where
  inv : K.Inv s
  pinv : PInv K.p data s P
  minv : MInv K.p data s Ms
  dinv : DInv R d
  count : CountInv K.p data Qtot s budget
  gc : GuessCached model s
  rinv : ∀ c ∈ R, s.known c ≠ none

/-- A potential of the lazy run. -/
abbrev PotF := State → List Pair → List Message → QueryLog SigningSpec → Multiset View → List Coordinate → ℕ → ℝ≥0∞

/-- A final value: of the result, of all reveals and of the final state. -/
abbrev FinalF := Option HiddenBridge.Outcome → List Coordinate → State → ℝ≥0∞

/-- The expected number of queries of the class in the trace of an interpreted run. -/
noncomputable def expCount (IsF : HashInput → Prop) {H : Type} [HonestInputs H HashInput] {α : Type}
    (prog : OracleComp (SourceCostSpec HashInput HashOutput Coordinate H) α) (budget : ℕ)
    (s : State) : ℝ≥0∞ :=
  ∑' out, Pr{let x ← interp K.tg K.initial model prog budget s}[x = out] * (fleafCount IsF out.1.2.2.1 : ℝ≥0∞)

end Defs

/-! ### The invariants along the run -/

section Inv

variable {K : Ctx} {data : PublicData} {Qtot : ℕ} {model : HiddenRows.Model HashInput HashOutput Address Coordinate}

/-- The invariant survives the fresh stores of a family of inputs the model does not parse. -/
theorem inv_storeAll (hMp : model.parse = HiddenGraph.parse K.p (candidateActive K.p)) :
    ∀ {n : ℕ} (x : Fin n → HashInput) (u : Fin n → HashOutput) (s : State), K.Inv s →
      Function.Injective x → (∀ i, s.cache (x i) = none) → (∀ i, model.parse (x i) = none) →
        K.Inv (storeAll x u s)
  | 0, _, _, _, h, _, _, _ => h
  | _ + 1, x, u, s, h, hx, hc, hp => by
      have hstep : K.Inv (s.store (x 0) (u 0)) := h.store (x 0) (u 0) (hc 0) fun q hq _ => by
        rw [← hMp, hp 0] at hq
        cases hq
      rw [storeAll_succ]
      exact inv_storeAll hMp (Fin.tail x) (Fin.tail u) _ hstep
        (fun a b e => Fin.succ_injective _ (hx e))
        (fun i => by
          show (s.store (x 0) (u 0)).cache (x i.succ) = none
          rw [store_cache_ne s (x 0) _ fun e => Fin.succ_ne_zero i (hx e)]
          exact hc i.succ)
        (fun i => hp i.succ)

/-- After a signing call. -/
theorem binvF_sign (hMp : model.parse = HiddenGraph.parse K.p (candidateActive K.p))
    (hMi : model.incoming = Address.inputCoordinate)
    (hparse : ∀ p call, model.parse (pblk K.p data p call) = none) (m : Message)
    (budget : ℕ) {s : State} {P : List Pair} {Ms : List Message} {d : Multiset View} {R : List Coordinate}
    (hB : BInvF K data Qtot model s P Ms d R budget)
    (o1 : Run HashInput Coordinate (Option Signature) × State)
    (ho1 : o1 ∈ support (interp K.tg K.initial model (signCostSource K.p data m) budget s))
    (r : Option Signature) (hr : o1.1.1 = some r) :
    BInvF K data Qtot model o1.2 (newPairs K.p data m s o1.2 ++ P) (addMsg Ms m)
      (discAfter K.p data m s d o1) (R ++ o1.1.2.1) (budget - traceCost o1.1.2.2.1) := by
  obtain ⟨_, hP', hM', hD', hC', _⟩ := sign_paramsS K.tg K.initial model Finset.univ Qtot hparse
    (fun _ _ _ _ _ _ _ _ => Finset.mem_univ _) budget s P Ms d R hB.inv.prepared hB.pinv hB.minv hB.dinv hB.count
    o1 ho1 r hr
  have hext := interp_extends K.tg K.initial model _ budget s o1 ho1
  refine ⟨inv_interp K model hMp hMi K.tg K.initial _ budget s hB.inv o1 ho1, hP', hM', hD', hC',
    interp_guessCached K.tg K.initial model _ budget s hB.gc o1 ho1, fun c hc => ?_⟩
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hB.rinv c hc)
    rw [hext.2.1 c v hv]
    exact Option.some_ne_none _
  · exact interp_reveals_known K.tg K.initial model _ budget s o1 ho1 c hc

end Inv

/-! ### The steps -/

section Steps

variable (K : Ctx) (data : PublicData) (Qtot : ℕ) (model : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (IsF : HashInput → Prop) (pay : ℝ≥0∞) {Φ : PotF} {G : FinalF}

theorem tsum_bound_payF {α : Type} (mx : ProbComp α) (X : ℝ≥0∞) (Y : α → ℝ≥0∞) :
    ∑' a, Pr{let x ← mx}[x = a] * (X + pay * Y a) ≤ X + pay * ∑' a, Pr{let x ← mx}[x = a] * Y a := by
  calc ∑' a, Pr{let x ← mx}[x = a] * (X + pay * Y a)
      = (∑' a, Pr{let x ← mx}[x = a]) * X + pay * ∑' a, Pr{let x ← mx}[x = a] * Y a := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right]
        rw [← ENNReal.tsum_mul_left]
        congr 1
        exact tsum_congr fun a => by ring
    _ ≤ 1 * X + pay * ∑' a, Pr{let x ← mx}[x = a] * Y a := add_le_add (mul_le_mul' (OracleComp.tsum_prEvent_le_one _) le_rfl) le_rfl
    _ = _ := by rw [one_mul]

end Steps

end FORS.Security.ForsPotential
end

end

-- FORS/SmallBudget/Contact/Bound.lean
section

@[expose] public section

/-! **The end of the game for the contact potential, and the bound.** At the end, a recorded contact
at a revealed secret, or a near cover with a recorded contact, against a
completed table, has probability at most the weighted recorded contacts with their coefficients: a
contact has the chance of its weight, settled contacts pay one, and a near cover makes the capped
near potential one. Through the whole game the event is paid by the start potential and
`2^-128 (N rate) + payB` per FORS leaf query. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsPotential

variable [Params]

open FORS.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenBridge
open HiddenReveal PotentialA

attribute [local instance] Classical.propDecidable

/-! ### The event -/

/-- **The event of A4** against a completed table: a recorded contact at a revealed secret, or a
near cover with a recorded contact. -/
def A4ev (K : Ctx) (root : Digest) (T : Coordinate → Digest) (s : State) (outcome : Outcome)
    (R : List Coordinate) : Prop :=
  (∃ index κ leaf, Coordinate.fors index κ leaf 0 ∈ R ∧ RecordedContactAt s T K index κ leaf) ∨
  ForsNearRecorded s T K root outcome R

/-- The final value of A4: the chance of a valid transcript and the event over the completion. -/
noncomputable def finalA4 (K : Ctx) (root : Digest) : FinalF := fun o R s =>
  o.elim 0 fun outcome =>
    Pr{let T ← completion s.known}[SigningTranscript.Valid outcome.2.1 ∧ A4ev K root T s outcome R]

/-- The final value of A4 is at most one. -/
theorem finalA4_le_one (K : Ctx) (root : Digest) (o : Option HiddenBridge.Outcome) (R : List Coordinate)
    (s : State) : finalA4 K root o R s ≤ 1 := by
  unfold finalA4
  cases o with
  | none => exact zero_le_one
  | some outcome =>
      rw [Option.elim_some]
      exact prEvent_le_one _

/-! ### The event is monotone in the cache -/

/-- A cached digest stays cached when the run caches more. -/
theorem cachedDigest_mono {s s' : State} (hext : Extends s s') {parameter : PublicParameter}
    {root : Digest} {message : Message} {randomness : Randomness} {digest : MessageDigest}
    (h : cachedDigest s.cache parameter root message randomness = some digest) :
    cachedDigest s'.cache parameter root message randomness = some digest := by
  unfold cachedDigest at h ⊢
  obtain ⟨w, h0, -⟩ := Option.map_eq_some_iff.mp h
  rwa [allSome_of_eq _ w fun call => hext.1 _ _ (allSome_some h0 call), ← h0]

/-- **A fresh cache entry keeps the event of A4**: every part of it is monotone in the cache and in
the guesses. -/
theorem a4ev_store (K : Ctx) (root : Digest) (T : Coordinate → Digest) (s : State) (outcome : Outcome)
    (R : List Coordinate) (x : HashInput) (u : HashOutput) (hx : s.cache x = none)
    (h : A4ev K root T s outcome R) : A4ev K root T (s.store x u) outcome R := by
  have hext := extends_store s x u hx
  have hrec : ∀ index κ leaf, RecordedContactAt s T K index κ leaf →
      RecordedContactAt (s.store x u) T K index κ leaf := by
    rintro index κ leaf ⟨v, ⟨w, ⟨hc, hi⟩, ht⟩, hr⟩
    exact ⟨v, ⟨w, ⟨hext.1 _ _ hc, hi⟩, ht⟩, hext.2.2 _ hr⟩
  rcases h with ⟨index, κ, leaf, hmem, hc⟩ | ⟨hvalid, digest, hdig, hland, hunsigned, κ, hc, hcov⟩
  · exact Or.inl ⟨index, κ, leaf, hmem, hrec _ _ _ hc⟩
  · exact Or.inr ⟨hvalid, digest, cachedDigest_mono hext hdig, hland, hunsigned, κ, hrec _ _ _ hc, hcov⟩

/-- The final value of A4 grows with a fresh cache entry. -/
theorem finalA4_store (K : Ctx) (root : Digest) (o : Option HiddenBridge.Outcome) (R : List Coordinate)
    (s : State) (x : HashInput) (u : HashOutput) (hx : s.cache x = none) :
    finalA4 K root o R s ≤ finalA4 K root o R (s.store x u) := by
  unfold finalA4
  cases o with
  | none => exact le_rfl
  | some outcome =>
      simp only [Option.elim]
      exact prEvent_mono_of_support _ _ _ fun T _ h => ⟨h.1, a4ev_store K root T s outcome R x u hx h.2⟩

/-! ### The end of the game -/

/-! ### The bound -/

end FORS.Security.ForsPotential
end

end

-- FORS/SmallBudget/Contact/PaidPotentialH.lean
section

@[expose] public section

/-! **Paid potentials of the lazy run with the honest signer** (`advProgH`): the definitions and
steps of `PaidPotential` for the cost interface with honest reads. The signer reads honestly, so a
signing call costs no budget and the signed message's cached digest entries may grow for free: the
count invariant is kept for the live (unsigned) messages only, which is all the potentials use. The
invariants through a signing call are a hypothesis here (`SignInvH`), discharged by the signer's
facts. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsPotential

variable [Params]

open FORS.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenBridge
open PotentialA

attribute [local instance] Classical.propDecidable

section ThenH

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate) (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)

theorem interpThen_some {α β : Type} (next : α → OracleComp CostSpecH β) (budget : ℕ)
    (o1 : Run HashInput Coordinate α × State) (v : α) (hv : o1.1.1 = some v) :
    interpThen tg initial model next budget o1 =
      (fun o2 => ((o2.1.1, o1.1.2.1 ++ o2.1.2.1, o1.1.2.2.1 ++ o2.1.2.2.1, o1.1.2.2.2 ++ o2.1.2.2.2), o2.2)) <$>
        interp tg initial model (next v) (budget - traceCost o1.1.2.2.1) o1.2 := by
  unfold interpThen
  rw [hv]

theorem interpThen_none {α β : Type} (next : α → OracleComp CostSpecH β) (budget : ℕ)
    (o1 : Run HashInput Coordinate α × State) (hv : o1.1.1 = none) :
    interpThen tg initial model next budget o1 = pure ((none, o1.1.2.1, o1.1.2.2.1, o1.1.2.2.2), o1.2) := by
  unfold interpThen
  rw [hv]

end ThenH

/-! ### The invariants, with honest reads -/

section Defs

variable (K : Ctx) (data : PublicData) (Qtot : ℕ) (model : HiddenRows.Model HashInput HashOutput Address Coordinate)

/-- **The invariants of the lazy run.** -/
structure BInvFH (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View) (R : List Coordinate)
    (budget : ℕ) : Prop where
  inv : K.Inv s
  pinv : PInv K.p data s P
  minv : MInv K.p data s Ms
  dinv : DInv R d
  count : ∀ m, MsgLive L m → cachedCount K.p data m s + budget ≤ Qtot
  gc : GuessCached model s
  rinv : ∀ c ∈ R, s.known c ≠ none

/-- A query reading a new pair is paid, unless the potential is already at least one (final values
are at most one). -/
def NewPairPaysF (Φ : PotF) : Prop :=
  ∀ budget (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View)
    (R : List Coordinate),
    1 ≤ budget → BInvFH K data Qtot model s P Ms L d R budget →
      ∀ p : Pair, s.cache (pblk K.p data p firstCall) = none →
        1 ≤ Φ s P Ms L d R budget ∨
        pairE (fun u => Φ (withPair K.p data s p u) (addPair K.p P p u) (addMsg Ms p.1) L d R (budget - 1)) ≤
          Φ s P Ms L d R budget

/-- A signing call on a fresh message is paid. -/
def SignPaysF (Φ : PotF) : Prop :=
  ∀ budget (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View)
    (R : List Coordinate),
    BInvFH K data Qtot model s P Ms L d R budget → ∀ m : Message, (∀ entry ∈ L, entry.1 ≠ m) →
      ∑' o1, Pr{let x ← interp K.tg K.initial model (signCostSourceH K.p data m) budget s}[x = o1] *
          o1.1.1.elim 0 (fun r => Φ o1.2 (newPairs K.p data m s o1.2 ++ P) (addMsg Ms m) (L ++ [⟨m, r⟩])
            (discAfter K.p data m s d o1) (R ++ o1.1.2.1) (budget - traceCost o1.1.2.2.1)) ≤
        Φ s P Ms L d R budget

/-- **The invariants through an honest signing call** on a fresh message: the signed message is no
longer live, so its cached digest entries may grow at no budget (the signer's reads are honest). -/
def SignInvH : Prop :=
  ∀ budget (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View)
    (R : List Coordinate), BInvFH K data Qtot model s P Ms L d R budget → ∀ m : Message, (∀ entry ∈ L, entry.1 ≠ m) →
      ∀ o1 ∈ support (interp K.tg K.initial model (signCostSourceH K.p data m) budget s), ∀ r, o1.1.1 = some r →
        BInvFH K data Qtot model o1.2 (newPairs K.p data m s o1.2 ++ P) (addMsg Ms m) (L ++ [⟨m, r⟩])
          (discAfter K.p data m s d o1) (R ++ o1.1.2.1) (budget - traceCost o1.1.2.2.1)

/-- The end of the game is paid. -/
def FinalPaysF (Φ : PotF) (G : FinalF) : Prop :=
  ∀ budget (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View)
    (R : List Coordinate),
    BInvFH K data Qtot model s P Ms L d R budget → ∀ (forgery : Forgery) (verified : Bool),
      G (some (forgery, L, verified)) R s ≤ Φ s P Ms L d R budget

/-- Any other ordinary query is paid, up to `pay` for a query of the class. -/
def OrdinaryPaysF (IsF : HashInput → Prop) (pay : ℝ≥0∞) (Φ : PotF) : Prop :=
  ∀ budget (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View)
    (R : List Coordinate),
    1 ≤ budget → BInvFH K data Qtot model s P Ms L d R budget → ∀ x : HashInput,
      ¬(∃ p call, x = pblk K.p data p call ∧ s.cache (pblk K.p data p firstCall) = none) →
        ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] * Φ r.2 P Ms L d R (budget - 1) ≤
          Φ s P Ms L d R budget + pay * (if IsF x then 1 else 0)

/-- A program whose final value is paid by the potential and `pay` per query of the class. -/
def GoodXF (IsF : HashInput → Prop) (pay : ℝ≥0∞) (Φ : PotF) (G : FinalF) (L : QueryLog SigningSpec)
    (prog : OracleComp CostSpecH HiddenBridge.Outcome) : Prop :=
  ∀ budget (s : State) (P : List Pair) (Ms : List Message) (d : Multiset View) (R : List Coordinate),
    BInvFH K data Qtot model s P Ms L d R budget →
      ∑' out, Pr{let x ← interp K.tg K.initial model prog budget s}[x = out] * G out.1.1 (R ++ out.1.2.1) out.2 ≤
        Φ s P Ms L d R budget + pay * expCount K model IsF prog budget s

end Defs

/-! ### The invariants along the run -/

section Inv

variable {K : Ctx} {data : PublicData} {Qtot : ℕ} {model : HiddenRows.Model HashInput HashOutput Address Coordinate}

/-- After a new pair: every digest call of the pair is stored at once. -/
theorem binvFH_withPair (hMp : model.parse = HiddenGraph.parse K.p (candidateActive K.p))
    (hparse : ∀ p call, model.parse (pblk K.p data p call) = none)
    {budget : ℕ} (hb : 1 ≤ budget) {s : State} {P : List Pair} {Ms : List Message} {L : QueryLog SigningSpec}
    {d : Multiset View} {R : List Coordinate}
    (hB : BInvFH K data Qtot model s P Ms L d R budget) {p : Pair}
    (hp0 : s.cache (pblk K.p data p firstCall) = none) (u : DigestCall → HashOutput) :
    BInvFH K data Qtot model (withPair K.p data s p u) (addPair K.p P p u) (addMsg Ms p.1) L d R (budget - 1) := by
  have hext := extends_withPair hB.pinv hp0 u
  have hknown := withPair_known (parameter := K.p) (data := data) s p u
  refine ⟨?_, pinv_withPair hB.pinv hp0 u, minv_withPair hB.minv p u, hB.dinv, fun m hm => ?_, ?_,
    fun c hc => by rw [hknown.1]; exact hB.rinv c hc⟩
  · exact inv_storeAll hMp (pblk K.p data p) u s hB.inv (pblk_call_injective K.p data p)
      (hB.pinv.first p hp0) (hparse p)
  · have h1 := count_withPair (parameter := K.p) (data := data) m s p u
    have h2 := hB.count m hm
    omega
  · intro g hg
    rw [hknown.2] at hg
    obtain ⟨x, a, v, hp, hgq, hc⟩ := hB.gc g hg
    exact ⟨x, a, v, hp, hgq, cache_ne_of_extends hext hc⟩

/-- After an ordinary query touching no new pair. -/
theorem binvFH_ordinary (hMp : model.parse = HiddenGraph.parse K.p (candidateActive K.p))
    (hMi : model.incoming = Address.inputCoordinate)
    {budget : ℕ} (hb : 1 ≤ budget) {s : State} {P : List Pair} {Ms : List Message} {L : QueryLog SigningSpec}
    {d : Multiset View} {R : List Coordinate} (hB : BInvFH K data Qtot model s P Ms L d R budget)
    (x : HashInput) (hnew : ¬∃ p call, x = pblk K.p data p call ∧ s.cache (pblk K.p data p firstCall) = none)
    (r : HashOutput × State) (hr : r ∈ support (ordinaryStep model x s.known s)) :
    BInvFH K data Qtot model r.2 P Ms L d R (budget - 1) := by
  have hext := ordinaryStep_extends model x s r hr
  obtain ⟨hP', _⟩ := same_items K.p data hext (ordinaryStep_cache_ne model x s r hr) hnew hB.pinv
  refine ⟨K.inv_step model hMp hMi (.inl (.inr (.inl x))) s hB.inv r (by rw [costStep_ordinary]; exact hr),
    hP', minv_blocks (same_blocks hext (ordinaryStep_cache_ne model x s r hr) hnew) hB.minv, hB.dinv,
    fun m hm => ?_, guessCached_ordinary model x s hB.gc r hr, fun c hc => ?_⟩
  · have h1 : cachedCount K.p data m r.2 ≤ cachedCount K.p data m s + 1 := by
      rw [cachedCount_eq, cachedCount_eq]
      exact costStep_card_le model _ (.inl (.inr (.inl x))) s r (by rw [costStep_ordinary]; exact hr)
    have h2 := hB.count m hm
    omega
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hB.rinv c hc)
    rw [hext.2.1 c v hv]
    exact Option.some_ne_none _

/-- At the start of the run. -/
theorem binvFH_start (hclean : ∀ p call, K.initial (pblk K.p data p call) = none) (known : HiddenReveal.Knowledge Coordinate)
    (hinv : K.Inv (DebtState.start K.initial known)) (total : ℕ) :
    BInvFH K data total model (DebtState.start K.initial known) [] [] [] 0 [] total :=
  ⟨hinv, start_pinv K.p data K.initial hclean known, ⟨List.nodup_nil, fun m ρ h => absurd (hclean (m, ρ) firstCall) h⟩,
    (fun i κ l q h => by cases h),
    fun m _ => start_count K.p data K.initial hclean known total m, guessCached_start K.initial model known,
    (fun c h => by cases h)⟩

end Inv

/-! ### The steps -/

section Steps

variable (K : Ctx) (data : PublicData) (Qtot : ℕ) (model : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (IsF : HashInput → Prop) (pay : ℝ≥0∞) {Φ : PotF} {G : FinalF}

theorem goodXFH_draw (L : QueryLog SigningSpec) (draw : ℕ)
    (next : Fin (draw + 1) → OracleComp CostSpecH HiddenBridge.Outcome)
    (h : ∀ v, GoodXF K data Qtot model IsF pay Φ G L (next v)) :
    GoodXF K data Qtot model IsF pay Φ G L (liftM (CostSpecH.query (.inl (.inl draw))) >>= next) := by
  intro budget s P Ms d R hB
  unfold expCount
  rw [interp_draw, OracleComp.tsum_prEvent_bind_mul, OracleComp.tsum_prEvent_bind_mul]
  calc _ ≤ ∑' v, Pr{let x ← (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1)))}[x = v] *
        (Φ s P Ms L d R budget + pay * expCount K model IsF (next v) budget s) :=
        tsum_le_tsum fun v => mul_le_mul_right (h v budget s P Ms d R hB) _
    _ ≤ _ := tsum_bound_payF pay _ _ _

/-- **One ordinary query**, with the payment. -/
theorem goodXFH_ordinary (hMp : model.parse = HiddenGraph.parse K.p (candidateActive K.p))
    (hMi : model.incoming = Address.inputCoordinate)
    (hparse : ∀ p call, model.parse (pblk K.p data p call) = none) (hFp : ∀ p call, ¬IsF (pblk K.p data p call))
    (hmsg : ∀ x, IsMsgInput x → K.tg.kind x = .none)
    (hG0 : ∀ R s, G none R s = 0) (hG1 : ∀ o R s, G o R s ≤ 1)
    (hGstore : ∀ o R (s : State) x u, s.cache x = none → G o R s ≤ G o R (s.store x u))
    (hnewp : NewPairPaysF K data Qtot model Φ) (hord : OrdinaryPaysF K data Qtot model IsF pay Φ)
    (L : QueryLog SigningSpec) (x : HashInput) (next : HashOutput → OracleComp CostSpecH HiddenBridge.Outcome)
    (h : ∀ v, GoodXF K data Qtot model IsF pay Φ G L (next v)) :
    GoodXF K data Qtot model IsF pay Φ G L (liftM (CostSpecH.query (.inl (.inr (.inl x)))) >>= next) := by
  intro budget s P Ms d R hB
  by_cases hb : 1 ≤ budget
  swap
  · rw [interp_ordinary, ite_eq_right hb, OracleComp.tsum_prEvent_pure_mul]
    simp only [hG0, zero_le]
  have hexp : expCount K model IsF (liftM (CostSpecH.query (.inl (.inr (.inl x)))) >>= next) budget s =
      ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] *
        ((if IsF x then 1 else 0) + expCount K model IsF (next r.1) (budget - 1) r.2) := by
    unfold expCount
    rw [interp_ordinary, ite_eq_left hb, OracleComp.tsum_prEvent_bind_mul]
    refine tsum_congr fun r => ?_
    rw [OracleComp.tsum_prEvent_map_mul]
    congr 1
    simp only [fleafCount_cons_inl, mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, HiddenDebt.interp_mass, one_mul]
  by_cases hnew : ∃ p call, x = pblk K.p data p call ∧ s.cache (pblk K.p data p firstCall) = none
  · obtain ⟨p, c, rfl, hp0⟩ := hnew
    rcases hnewp budget s P Ms L d R hb hB p hp0 with hone | hnewp'
    · -- the potential is at least one: final values are at most one
      calc _ ≤ ∑' out, Pr{let x ← (interp K.tg K.initial model
              (liftM (CostSpecH.query (.inl (.inr (.inl (pblk K.p data p c))))) >>= next) budget s)}[x = out] * 1 :=
            tsum_le_tsum fun out => mul_le_mul_right (hG1 _ _ _) _
        _ ≤ 1 := by simp only [mul_one]; exact (OracleComp.tsum_prEvent_le_one _)
        _ ≤ _ := le_trans hone le_self_add
    -- every call of the pair is fresh and untargeted
    have hfresh : ∀ call, s.cache (pblk K.p data p call) = none := hB.pinv.first p hp0
    have hkind : ∀ call, K.tg.kind (pblk K.p data p call) = .none := fun call =>
      hmsg _ (msgInput_digestInput K.p data.root p.1 p.2 call)
    -- the expected number of queries of the class is unchanged by the presampling
    have hcount : pairE (fun u => expCount K model IsF (next (u c)) (budget - 1)
          (withPair K.p data s p u)) =
        ∑' v, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = v] *
          expCount K model IsF (next v) (budget - 1) (s.store (pblk K.p data p c) v) := by
      rw [pairE_eq_sum]
      unfold expCount
      exact (interp_presample_new_eq K.tg K.initial model (pblk K.p data p)
        (pblk_call_injective K.p data p) hkind c next (budget - 1) s hfresh
        fun run => (fleafCount IsF run.2.2.1 : ℝ≥0∞)).symm
    rw [hexp, interp_ordinary, ite_eq_left hb, OracleComp.tsum_prEvent_bind_mul]
    simp only [OracleComp.tsum_prEvent_map_mul]
    simp only [ite_eq_right (hFp p c), zero_add]
    rw [ordinaryStep, hparse p c]
    simp only
    rw [readOutside_fresh _ s (hfresh c), OracleComp.tsum_prEvent_map_mul, OracleComp.tsum_prEvent_map_mul]
    calc ∑' v, Pr{let z ← ($ᵗ HashOutput : ProbComp HashOutput)}[z = v] *
          ∑' out, Pr{let z ← (interp K.tg K.initial model (next v) (budget - 1)
            (s.store (pblk K.p data p c) v))}[z = out] * G out.1.1 (R ++ out.1.2.1) out.2
        ≤ pairE (fun u => ∑' out, Pr{let z ← (interp K.tg K.initial model (next (u c)) (budget - 1)
            (withPair K.p data s p u))}[z = out] * G out.1.1 (R ++ out.1.2.1) out.2) := by
          rw [pairE_eq_sum]
          exact interp_presample_new K.tg K.initial model (pblk K.p data p)
            (pblk_call_injective K.p data p) hkind c next (budget - 1) s hfresh
            (fun out => G out.1.1 (R ++ out.1.2.1) out.2) fun out y v hy => hGstore _ _ _ _ _ hy
      _ ≤ pairE (fun u => Φ (withPair K.p data s p u) (addPair K.p P p u) (addMsg Ms p.1) L d R (budget - 1) +
            pay * expCount K model IsF (next (u c)) (budget - 1) (withPair K.p data s p u)) :=
          pairE_mono fun u => h (u c) (budget - 1) _ _ _ d R (binvFH_withPair hMp hparse hb hB hp0 u)
      _ = pairE (fun u => Φ (withPair K.p data s p u) (addPair K.p P p u) (addMsg Ms p.1) L d R (budget - 1)) +
            pay * pairE (fun u => expCount K model IsF (next (u c)) (budget - 1)
              (withPair K.p data s p u)) := by
          rw [pairE_add, pairE_const_mul]
      _ ≤ _ := by
          rw [hcount]
          exact add_le_add hnewp' le_rfl
  · rw [hexp, interp_ordinary, ite_eq_left hb, OracleComp.tsum_prEvent_bind_mul]
    simp only [OracleComp.tsum_prEvent_map_mul]
    calc _ ≤ ∑' r, Pr{let z ← ordinaryStep model x s.known s}[z = r] *
          (Φ r.2 P Ms L d R (budget - 1) + pay * expCount K model IsF (next r.1) (budget - 1) r.2) := by
          refine tsum_le_tsum fun r => ?_
          by_cases hr : r ∈ support (ordinaryStep model x s.known s)
          · exact mul_le_mul_right (h r.1 (budget - 1) r.2 P Ms d R
              (binvFH_ordinary hMp hMi hb hB x hnew r hr)) _
          · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul, zero_mul]
      _ = ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] * Φ r.2 P Ms L d R (budget - 1) +
          pay * ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] *
            expCount K model IsF (next r.1) (budget - 1) r.2 := by
          simp only [mul_add, tsum_add]
          rw [← ENNReal.tsum_mul_left]
          congr 1
          exact tsum_congr fun a => by ring
      _ ≤ (Φ s P Ms L d R budget + pay * (if IsF x then 1 else 0)) +
          pay * ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] *
            expCount K model IsF (next r.1) (budget - 1) r.2 :=
          add_le_add (hord budget s P Ms L d R hb hB x hnew) le_rfl
      _ = Φ s P Ms L d R budget + pay * ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] *
            ((if IsF x then 1 else 0) + expCount K model IsF (next r.1) (budget - 1) r.2) := by
          have hmass : ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] = 1 := by simp
          simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, hmass, one_mul]
          ring

theorem goodXFH_pure (hfin : FinalPaysF K data Qtot model Φ G) (L : QueryLog SigningSpec)
    (forgery : Forgery) (verified : Bool) :
    GoodXF K data Qtot model IsF pay Φ G L (pure (forgery, L, verified)) := by
  intro budget s P Ms d R hB
  rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
  simp only [List.append_nil]
  exact le_trans (hfin budget s P Ms L d R hB forgery verified) le_self_add

theorem goodXFH_liftHash (hMp : model.parse = HiddenGraph.parse K.p (candidateActive K.p))
    (hMi : model.incoming = Address.inputCoordinate)
    (hparse : ∀ p call, model.parse (pblk K.p data p call) = none) (hFp : ∀ p call, ¬IsF (pblk K.p data p call))
    (hmsg : ∀ x, IsMsgInput x → K.tg.kind x = .none)
    (hG0 : ∀ R s, G none R s = 0) (hG1 : ∀ o R s, G o R s ≤ 1)
    (hGstore : ∀ o R (s : State) x u, s.cache x = none → G o R s ≤ G o R (s.store x u))
    (hnewp : NewPairPaysF K data Qtot model Φ) (hord : OrdinaryPaysF K data Qtot model IsF pay Φ)
    (L : QueryLog SigningSpec) {α : Type} (computation : OracleComp HashSpec α)
    (next : α → OracleComp CostSpecH HiddenBridge.Outcome)
    (h : ∀ a, GoodXF K data Qtot model IsF pay Φ G L (next a)) :
    GoodXF K data Qtot model IsF pay Φ G L (liftRawH computation >>= next) := by
  induction computation using OracleComp.inductionOn with
  | pure value => simpa only [liftRawH_pure, pure_bind] using h value
  | query_bind query rest ih =>
      rw [liftRawH_query_bind, bind_assoc]
      exact goodXFH_ordinary K data Qtot model IsF pay hMp hMi hparse hFp hmsg hG0 hG1 hGstore hnewp hord
        L query _ ih

/-- **One signing call** on a message that was never signed before, with the payments. -/
theorem goodXFH_sign (hG0 : ∀ R s, G none R s = 0) (hsign : SignPaysF K data Qtot model Φ) (hsinv : SignInvH K data Qtot model)
    (L : QueryLog SigningSpec) (m : Message) (hm : ∀ entry ∈ L, entry.1 ≠ m)
    (next : Option Signature → OracleComp CostSpecH HiddenBridge.Outcome)
    (h : ∀ r, GoodXF K data Qtot model IsF pay Φ G (L ++ [⟨m, r⟩]) (next r)) :
    GoodXF K data Qtot model IsF pay Φ G L (signCostSourceH K.p data m >>= next) := by
  intro budget s P Ms d R hB
  set loop := signCostSourceH K.p data m with hloop
  set E1 : Run HashInput Coordinate (Option Signature) × State → ℝ≥0∞ := fun o1 =>
    o1.1.1.elim 0 (fun r => expCount K model IsF (next r) (budget - traceCost o1.1.2.2.1) o1.2) with hE1
  have hpt : ∀ o1 ∈ support (interp K.tg K.initial model loop budget s),
      ∑' out, Pr{let x ← interpThen K.tg K.initial model next budget o1}[x = out] * G out.1.1 (R ++ out.1.2.1) out.2 ≤
        o1.1.1.elim 0 (fun r => Φ o1.2 (newPairs K.p data m s o1.2 ++ P) (addMsg Ms m) (L ++ [⟨m, r⟩])
          (discAfter K.p data m s d o1) (R ++ o1.1.2.1) (budget - traceCost o1.1.2.2.1)) + pay * E1 o1 := by
    intro o1 ho1
    cases hres : o1.1.1 with
    | none =>
        rw [interpThen_none K.tg K.initial model next budget o1 hres, OracleComp.tsum_prEvent_pure_mul]
        simp only [hG0, zero_le]
    | some r =>
        rw [interpThen_some K.tg K.initial model next budget o1 r hres, OracleComp.tsum_prEvent_map_mul]
        simp only [Option.elim, hE1, hres]
        have hB' := hsinv budget s P Ms L d R hB m hm o1 ho1 r hres
        refine le_trans (le_of_eq (tsum_congr fun o2 => ?_)) (h r _ o1.2 _ _ _ _ hB')
        simp only [List.append_assoc]
  have hE1le : ∀ o1, E1 o1 ≤ ∑' out, Pr{let x ← interpThen K.tg K.initial model next budget o1}[x = out] *
      (fleafCount IsF out.1.2.2.1 : ℝ≥0∞) := by
    intro o1
    cases hres : o1.1.1 with
    | none => simp only [hE1, hres, Option.elim, zero_le]
    | some r =>
        simp only [hE1, hres, Option.elim]
        rw [interpThen_some K.tg K.initial model next budget o1 r hres, OracleComp.tsum_prEvent_map_mul]
        unfold expCount
        refine tsum_le_tsum fun o2 => mul_le_mul_right ?_ _
        simp only [fleafCount_append, Nat.cast_add]
        exact le_add_self
  rw [interp_bind, OracleComp.tsum_prEvent_bind_mul]
  calc _ ≤ ∑' o1, Pr{let x ← interp K.tg K.initial model loop budget s}[x = o1] *
        (o1.1.1.elim 0 (fun r => Φ o1.2 (newPairs K.p data m s o1.2 ++ P) (addMsg Ms m) (L ++ [⟨m, r⟩])
          (discAfter K.p data m s d o1) (R ++ o1.1.2.1) (budget - traceCost o1.1.2.2.1)) + pay * E1 o1) := by
        refine tsum_le_tsum fun o1 => ?_
        by_cases ho1 : o1 ∈ support (interp K.tg K.initial model loop budget s)
        · exact mul_le_mul_right (hpt o1 ho1) _
        · rw [(prEvent_eq_zero_of_not_mem_support _) ho1, zero_mul, zero_mul]
    _ = ∑' o1, Pr{let x ← interp K.tg K.initial model loop budget s}[x = o1] *
          o1.1.1.elim 0 (fun r => Φ o1.2 (newPairs K.p data m s o1.2 ++ P) (addMsg Ms m) (L ++ [⟨m, r⟩])
            (discAfter K.p data m s d o1) (R ++ o1.1.2.1) (budget - traceCost o1.1.2.2.1)) +
        pay * ∑' o1, Pr{let x ← interp K.tg K.initial model loop budget s}[x = o1] * E1 o1 := by
        simp only [mul_add, tsum_add]
        rw [← ENNReal.tsum_mul_left]
        congr 1
        exact tsum_congr fun a => by ring
    _ ≤ Φ s P Ms L d R budget + pay * expCount K model IsF (loop >>= next) budget s := by
        refine add_le_add (hsign budget s P Ms L d R hB m hm) (mul_le_mul_right ?_ _)
        unfold expCount
        rw [interp_bind, OracleComp.tsum_prEvent_bind_mul]
        exact tsum_le_tsum fun o1 => mul_le_mul_right (hE1le o1) _

/-- **A paid potential through any adversary that never repeats a message**, with the payments. -/
theorem goodXFH_advProg (hMp : model.parse = HiddenGraph.parse K.p (candidateActive K.p))
    (hMi : model.incoming = Address.inputCoordinate)
    (hparse : ∀ p call, model.parse (pblk K.p data p call) = none) (hFp : ∀ p call, ¬IsF (pblk K.p data p call))
    (hmsg : ∀ x, IsMsgInput x → K.tg.kind x = .none)
    (hG0 : ∀ R s, G none R s = 0) (hG1 : ∀ o R s, G o R s ≤ 1)
    (hGstore : ∀ o R (s : State) x u, s.cache x = none → G o R s ≤ G o R (s.store x u))
    (hnewp : NewPairPaysF K data Qtot model Φ) (hord : OrdinaryPaysF K data Qtot model IsF pay Φ)
    (hsign : SignPaysF K data Qtot model Φ) (hsinv : SignInvH K data Qtot model) (hfin : FinalPaysF K data Qtot model Φ G) :
    ∀ (M : OracleComp (OracleWorld + SigningSpec) Forgery) (L : QueryLog SigningSpec),
      NoRepeat M (L.map Sigma.fst) →
        GoodXF K data Qtot model IsF pay Φ G L (advProgH K.p data M L) := by
  intro M
  induction M using OracleComp.inductionOn with
  | pure forgery =>
      intro L _
      rw [advProgH_pure]
      unfold finishGameH
      exact goodXFH_liftHash K data Qtot model IsF pay hMp hMi hparse hFp hmsg hG0 hG1 hGstore hnewp hord
        L _ _ fun v => goodXFH_pure K data Qtot model IsF pay hfin L forgery v
  | query_bind input next ih =>
      intro L hnr
      rcases input with (draw | bytes) | message
      · rw [advProgH_draw]
        exact goodXFH_draw K data Qtot model IsF pay L draw _ fun v => ih v L (hnr v)
      · rw [advProgH_hash]
        exact goodXFH_ordinary K data Qtot model IsF pay hMp hMi hparse hFp hmsg hG0 hG1 hGstore hnewp hord
          L bytes _ fun v => ih v L (hnr v)
      · rw [advProgH_sign]
        obtain ⟨hnot, hrest⟩ := (noRepeat_sign message next _).1 hnr
        have hm : ∀ entry ∈ L, entry.1 ≠ message := by
          intro entry he heq
          exact hnot (heq ▸ List.mem_map_of_mem he)
        refine goodXFH_sign K data Qtot model IsF pay hG0 hsign hsinv L message hm _ fun r => ih r _ ?_
        rw [List.map_append]
        exact hrest r

/-- **The final value of the whole run** is at most the start potential plus `pay` times the
expected number of queries of the class. -/
theorem final_le_startF (hMp : model.parse = HiddenGraph.parse K.p (candidateActive K.p))
    (hMi : model.incoming = Address.inputCoordinate)
    (hparse : ∀ p call, model.parse (pblk K.p data p call) = none) (hFp : ∀ p call, ¬IsF (pblk K.p data p call))
    (hmsg : ∀ x, IsMsgInput x → K.tg.kind x = .none)
    (hclean : ∀ p call, K.initial (pblk K.p data p call) = none)
    (total : ℕ) (hG0 : ∀ R s, G none R s = 0) (hG1 : ∀ o R s, G o R s ≤ 1)
    (hGstore : ∀ o R (s : State) x u, s.cache x = none → G o R s ≤ G o R (s.store x u))
    (hnewp : NewPairPaysF K data total model Φ) (hord : OrdinaryPaysF K data total model IsF pay Φ)
    (hsign : SignPaysF K data total model Φ) (hsinv : SignInvH K data total model) (hfin : FinalPaysF K data total model Φ G)
    (M : OracleComp (OracleWorld + SigningSpec) Forgery) (hnr : NoRepeat M []) (known : HiddenReveal.Knowledge Coordinate)
    (hinv : K.Inv (DebtState.start K.initial known)) :
    ∑' out, Pr{let x ← interp K.tg K.initial model (advProgH K.p data M []) total (DebtState.start K.initial known)}[x = out] *
        G out.1.1 out.1.2.1 out.2 ≤
      Φ (DebtState.start K.initial known) [] [] [] 0 [] total +
        pay * expCount K model IsF (advProgH K.p data M []) total (DebtState.start K.initial known) := by
  have h := goodXFH_advProg K data total model IsF pay hMp hMi hparse hFp hmsg hG0 hG1 hGstore hnewp hord
    hsign hsinv hfin M [] hnr total
    (DebtState.start K.initial known) [] [] 0 [] (binvFH_start hclean known hinv total)
  simpa only [List.nil_append] using h

end Steps

end FORS.Security.ForsPotential
end

end

-- FORS/SmallBudget/Contact/Potential.lean
section

@[expose] public section

/-! **The FORS contact potential (A4).** A recorded FORS leaf query is a contact with weight
`cw` (one if decided, `2^-128` while its written coordinate is unexposed). It is *settled*
once a reveal opens its secret: the contact then pays one. An unsettled contact pays
its coefficient: the reveal rate of the remaining signatures, the coin part (the mass off the identity
of the groups of the live messages and the creation rate of the remaining budget), and the capped
near potential. The potential

  `Ψ = Σ_{recorded} cw · (settled ? 1 : sig + coin + min(1, potN(y))) + y 2^-128 coin +
      κ 2^-128 Σ_{j < y} potN(j) + lam Lmax (live landed pairs) y`

pays, at the end, a recorded contact at a revealed secret, or a near cover with a
recorded contact; a FORS leaf query costs `2^-128 (N rate + 1 - κ)`. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsPotential

variable [Params]

open FORS.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenBridge
open PotentialA
open Common.LoopWalk FORS.LoopWalk

attribute [local instance] Classical.propDecidable

/-! ### Capped expectations -/

theorem tsum_min_leF {α : Type} (mx : ProbComp α) (X : α → ℝ≥0∞) :
    ∑' a, Pr{let x ← mx}[x = a] * min 1 (X a) ≤ min 1 (∑' a, Pr{let x ← mx}[x = a] * X a) := by
  refine le_min ?_ (tsum_le_tsum fun a => mul_le_mul_right (min_le_right _ _) _)
  calc ∑' a, Pr{let x ← mx}[x = a] * min 1 (X a) ≤ ∑' a, Pr{let x ← mx}[x = a] * 1 :=
        tsum_le_tsum fun a => mul_le_mul_right (min_le_left _ _) _
    _ = ∑' a, Pr{let x ← mx}[x = a] := by simp only [mul_one]
    _ ≤ 1 := (OracleComp.tsum_prEvent_le_one _)

theorem pairE_min_leF (F : (DigestCall → HashOutput) → ℝ≥0∞) :
    pairE (fun a => min 1 (F a)) ≤ min 1 (pairE F) :=
  tsum_min_leF _ F

/-- **The split of one contact.** A contact with capped value is paid by `pay` and `κ` times its
uncapped value. -/
theorem capped_splitF {pay κ : ℝ≥0∞} (hκ : ν ≤ pay + κ * ν) (Q : ℝ≥0∞) :
    ν * min 1 Q ≤ pay + κ * ν * Q :=
  calc ν * min 1 Q ≤ (pay + κ * ν) * min 1 Q := mul_le_mul_left hκ _
    _ = pay * min 1 Q + κ * ν * min 1 Q := add_mul _ _ _
    _ ≤ pay * 1 + κ * ν * Q :=
        add_le_add (mul_le_mul_right (min_le_left _ _) _) (mul_le_mul_right (min_le_right _ _) _)
    _ = pay + κ * ν * Q := by rw [mul_one]

theorem pairE_sum_range (n : ℕ) (F : (DigestCall → HashOutput) → ℕ → ℝ≥0∞) :
    pairE (fun a => ∑ j ∈ Finset.range n, F a j) = ∑ j ∈ Finset.range n, pairE fun a => F a j := by
  unfold pairE
  simp only [Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]

/-! ### The potential -/

section DefsA4

variable (K : Ctx) (data : PublicData) (wbar κ : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))

/-- The leaf of a FORS leaf query is opened by a reveal of its secret. -/
def Settled (R : List Coordinate) (f : FIn) : Prop := f.inC ∈ R

/-- Coefficient of a contact: one once settled, `C` otherwise. -/
noncomputable def gA (R : List Coordinate) (C : ℝ≥0∞) (f : FIn) : ℝ≥0∞ := if Settled R f then 1 else C

/-- The reveal rate of the remaining signatures. -/
noncomputable def sigRiskF (L : QueryLog SigningSpec) : ℝ≥0∞ := ((signatureLimit - L.length : ℕ) : ℝ≥0∞) * revRate

/-- The creation rate of the scan signer: `(2 − landing)/2^128` per query. -/
noncomputable def rateS : ℝ≥0∞ := (Fintype.card Randomness : ℝ≥0∞)⁻¹ * ((1 - landing) + 1)

/-- **The mass off the identity of the group of a message**: the mean over the starts of the walk
value with payoff 1 at every cached landed pair, 0 for a fresh start that ends at a fresh position
and 1 for a cached start that ends at a fresh position (pending mass). -/
noncomputable def offMass (parameter : PublicParameter) (data : PublicData) (s : State) (m : Message) : ℝ≥0∞ :=
  (Fintype.card Randomness : ℝ≥0∞)⁻¹ *
    gv (nextRand (data.steps m)) landing (stOf parameter data m s) (fun _ => 1) 0 1 digestAttemptLimit

/-- The coin part of the reveal rate: the mass off the identity of the groups of the live messages
and the creation rate of the remaining budget. -/
noncomputable def coinRiskF (s : State) (Ms : List Message) (L : QueryLog SigningSpec) (budget : ℕ) : ℝ≥0∞ :=
  ((live L Ms).map fun m => offMass K.p data s m).sum + budget * rateS

/-- **The coin potential**: every unit of the remaining budget is either a contact attempt, hurt by the
masses off the identity of the live messages and by the digest queries of the budget after it, or a
digest query: `ν (y offSum + C(y, 2) rateS)`. -/
noncomputable def coinPotF (s : State) (Ms : List Message) (L : QueryLog SigningSpec) (budget : ℕ) : ℝ≥0∞ :=
  ν * ((budget : ℝ≥0∞) * ((live L Ms).map fun m => offMass K.p data s m).sum +
    ((Nat.choose budget 2 : ℕ) : ℝ≥0∞) * rateS)

/-- **The near potential**: one coin, subtree-free near witness, baseline zero, no gate. -/
noncomputable def potNF (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec)
    (d : Multiset View) (k : ℕ) : ℝ≥0∞ :=
  potG K.p data witnessNear wbar 0 Fail (fun _ => False) s P Ms L d k

/-- The coefficient of an unsettled contact. -/
noncomputable def coefU (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec)
    (d : Multiset View) (budget : ℕ) : ℝ≥0∞ :=
  sigRiskF L + coinRiskF K data s Ms L budget + min 1 (potNF K data wbar Fail s P Ms L d budget)

/-- The contact potential without the cap term. -/
noncomputable def psiCoreF : PotF := fun s P Ms L d R budget =>
  if signatureLimit < L.length then 0
  else K.wsum (gA R (coefU K data wbar Fail s P Ms L d budget)) s +
      coinPotF K data s Ms L budget +
    κ * ν * ∑ j ∈ Finset.range budget, potNF K data wbar Fail s P Ms L d j

/-- **The contact potential**, with the cap term of the landed pairs of unsigned messages. -/
noncomputable def psiF (Lmax : ℕ) : PotF := fun s P Ms L d R budget =>
  psiCoreF K data wbar κ Fail s P Ms L d R budget + lam Lmax (livePairs L P).length budget

/-- The near forecast of a new pair at the start of the run. -/
noncomputable def startNearF (k : ℕ) : ℝ≥0∞ :=
  creations Finset.univ landing (fun I => virtualOnce Finset.univ wbar (excessW witnessNear 0) signatureLimit I 0) k []

end DefsA4

/-! ### Basic facts -/

section Basic

variable (K : Ctx)

theorem gA_mono (R : List Coordinate) {C C' : ℝ≥0∞} (h : C ≤ C') (f : FIn) : gA R C f ≤ gA R C' f := by
  unfold gA
  split_ifs
  · exact le_rfl
  · exact h

theorem wsum_mono_g {g g' : FIn → ℝ≥0∞} (h : ∀ f, g f ≤ g' f) (s : State) : K.wsum g s ≤ K.wsum g' s := by
  unfold Ctx.wsum
  refine Finset.sum_le_sum fun f _ => ?_
  split_ifs
  · exact mul_le_mul_left (h f) _
  · exact le_rfl

/-- The weights split into the settled part and the unsettled part times the coefficient. -/
theorem wsum_gA (R : List Coordinate) (C : ℝ≥0∞) (s : State) :
    K.wsum (gA R C) s = K.wsum (gA R 0) s + K.wsum (fun f => if Settled R f then 0 else 1) s * C := by
  unfold Ctx.wsum gA
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases hr : Ctx.Recd s f <;> by_cases hS : Settled R f <;> simp [hr, hS, mul_comm]

theorem coinRiskF_mono (data : PublicData) (s : State) (Ms : List Message) (L : QueryLog SigningSpec) {k k' : ℕ}
    (h : k ≤ k') : coinRiskF K data s Ms L k ≤ coinRiskF K data s Ms L k' := by
  unfold coinRiskF
  gcongr

/-- One unit of budget releases the coin risk of one contact. -/
theorem coinPotF_succ (data : PublicData) (s : State) (Ms : List Message) (L : QueryLog SigningSpec) (y : ℕ) :
    coinPotF K data s Ms L (y + 1) = coinPotF K data s Ms L y + ν * coinRiskF K data s Ms L y := by
  unfold coinPotF coinRiskF
  rw [Nat.choose_succ_succ' y 1, Nat.choose_one_right]
  push_cast
  ring

theorem potNF_mono (data : PublicData) (wbar : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight))) (hw : wbar ≤ 1)
    (s : State) (P : List Pair) (hPl : ∀ q ∈ P, LandedIn K.p data s q) (Ms : List Message)
    (L : QueryLog SigningSpec) (d : Multiset View) {k k' : ℕ} (h : k ≤ k') :
    potNF K data wbar Fail s P Ms L d k ≤ potNF K data wbar Fail s P Ms L d k' :=
  potG_grow wbar 0 Fail witnessNear_props (fun _ _ _ h => h) hw ENNReal.zero_ne_top (Extends.refl s)
    (fun _ => rfl) (fun _ _ _ => rfl) hPl Ms L d h

/-- An unexposed read coordinate is not settled. -/
theorem not_settled_of_unknown {s : State} {R : List Coordinate} (hrinv : ∀ c ∈ R, s.known c ≠ none)
    {f : FIn} (hk : s.known f.inC = none) : ¬Settled R f := fun hmem => hrinv _ hmem hk

end Basic

/-! ### The mass off the identity -/

section OffMass

variable {parameter : PublicParameter} {data : PublicData}

/-- The probability that the scan signs with a cached landed pair is at most the mass off the
identity. -/
theorem hitMass_le_offMass (s : State) (m : Message) :
    hitMass parameter data s m ≤ offMass parameter data s m := by
  unfold hitMass offMass gv
  refine mul_le_mul' le_rfl (Finset.sum_le_sum fun ρ _ => ?_)
  exact walk_mono _ (fun _ => le_rfl) bot_le le_rfl _ _

/-- A message without cached digest has no mass off the identity. -/
theorem offMass_untouched (s : State) (m : Message) (h : ∀ ρ, s.cache (blk parameter data m ρ) = none) :
    offMass parameter data s m = 0 := by
  unfold offMass
  rw [gv_fresh landing_le_one _ (fun ρ => by simp [stOf, h ρ])]
  simp

/-- The mass off the identity of a message sees the state only through its digest blocks. -/
theorem offMass_congr {s s' : State} {m : Message}
    (h : ∀ ρ, s'.cache (blk parameter data m ρ) = s.cache (blk parameter data m ρ)) :
    offMass parameter data s' m = offMass parameter data s m := by
  have hst : stOf parameter data m s' = stOf parameter data m s := by
    funext ρ
    simp only [stOf]
    rw [h ρ]
  unfold offMass
  rw [hst]

/-- The mass off the identity sees the state only through the digest blocks. -/
theorem offMass_blocks {s s' : State}
    (h : ∀ q, s'.cache (pblk parameter data q firstCall) = s.cache (pblk parameter data q firstCall))
    (m : Message) : offMass parameter data s' m = offMass parameter data s m :=
  offMass_congr fun ρ => h (m, ρ)

/-- A new pair of another message keeps the mass off the identity. -/
theorem offMass_withPair_other (s : State) (p : Pair) (u : DigestCall → HashOutput) {m : Message}
    (hm : m ≠ p.1) :
    offMass parameter data (withPair parameter data s p u) m = offMass parameter data s m := by
  unfold offMass
  rw [stOf_withPair_other s p u hm]

/-- **A new pair, the mass off the identity of its message.** In the mean it grows by at most the
creation rate `(2 − landing)/2^128`. -/
theorem offMass_newPair (s : State) (p : Pair) (hp0 : s.cache (pblk parameter data p firstCall) = none) :
    pairE (fun u => offMass parameter data (withPair parameter data s p u) p.1) ≤
      offMass parameter data s p.1 + rateS := by
  set cinv := (Fintype.card Randomness : ℝ≥0∞)⁻¹ with hcinv
  set st := stOf parameter data p.1 s with hstdef
  have hst : st p.2 = .fresh := by
    have h : s.cache (blk parameter data p.1 p.2) = none := hp0
    simp [hstdef, stOf, h]
  set Gh := gv (nextRand (data.steps p.1)) landing (Function.update st p.2 .hit) (fun _ => (1 : ℝ≥0∞)) 0 1 digestAttemptLimit with hGh
  set Gm := gv (nextRand (data.steps p.1)) landing (Function.update st p.2 .miss) (fun _ => (1 : ℝ≥0∞)) 0 1 digestAttemptLimit with hGm
  have hpt : ∀ u, offMass parameter data (withPair parameter data s p u) p.1 =
      if Landed parameter (blockIndex (u firstCall)) then (fun _ : View => cinv * Gh) (viewOf u)
      else cinv * Gm := by
    intro u
    unfold offMass
    rw [stOf_withPair_self]
    split_ifs <;> rfl
  simp only [hpt]
  rw [pairE_landed parameter (fun _ => cinv * Gh) (cinv * Gm), freshAvg_const _ Finset.univ_nonempty]
  have hc := creation_le (σ := (nextRand (data.steps p.1))) (p := landing) landing_le_one st (fun _ => (1 : ℝ≥0∞)) 0 1
    ENNReal.zero_ne_top ENNReal.one_ne_top p.2 hst digestAttemptLimit
    (fun j h0 hj => nextRand_pow_ne (data.steps p.1) p.2 j h0 (lt_trans hj (by unfold digestAttemptLimit; norm_num)))
  have hupd : Function.update (fun _ : Randomness => (1 : ℝ≥0∞)) p.2 (0 + 1) = fun _ => 1 := by
    funext x
    by_cases hx : x = p.2
    · rw [hx, Function.update_self, zero_add]
    · rw [Function.update_of_ne hx]
  rw [hupd, zero_add, mul_one] at hc
  unfold offMass rateS
  calc landing * (cinv * Gh) + (1 - landing) * (cinv * Gm)
      = cinv * (landing * Gh + (1 - landing) * Gm) := by ring
    _ ≤ cinv * (gv (nextRand (data.steps p.1)) landing st (fun _ => (1 : ℝ≥0∞)) 0 1 digestAttemptLimit + (1 - landing) + 1) :=
        mul_le_mul' le_rfl hc
    _ = _ := by ring

/-- A new pair, the masses off the identity of a list of messages without repetition. -/
theorem offSum_newPair (s : State) (p : Pair) (hp0 : s.cache (pblk parameter data p firstCall) = none)
    (l : List Message) (hl : l.Nodup) :
    pairE (fun u => (l.map fun m => offMass parameter data (withPair parameter data s p u) m).sum) ≤
      (l.map fun m => offMass parameter data s m).sum + rateS := by
  have hsame : ∀ (l' : List Message), p.1 ∉ l' → ∀ u,
      (l'.map fun m => offMass parameter data (withPair parameter data s p u) m).sum =
        (l'.map fun m => offMass parameter data s m).sum := by
    intro l' hnot u
    rw [List.map_congr_left fun m hm => offMass_withPair_other s p u fun h => hnot (h ▸ hm)]
  by_cases hp : p.1 ∈ l
  · have hperm : l.Perm (p.1 :: l.erase p.1) := List.perm_cons_erase hp
    have hnot : p.1 ∉ l.erase p.1 := fun h => ((List.Nodup.mem_erase_iff hl).1 h).1 rfl
    have hpt : ∀ u, (l.map fun m => offMass parameter data (withPair parameter data s p u) m).sum =
        offMass parameter data (withPair parameter data s p u) p.1 +
          ((l.erase p.1).map fun m => offMass parameter data s m).sum := by
      intro u
      rw [(hperm.map _).sum_eq, List.map_cons, List.sum_cons, hsame _ hnot u]
    simp only [hpt]
    rw [pairE_add, pairE_const, (hperm.map _).sum_eq, List.map_cons, List.sum_cons, add_right_comm]
    exact add_le_add (offMass_newPair s p hp0) le_rfl
  · simp only [hsame l hp, pairE_const]
    exact le_self_add

/-- Listing one more message does not change the masses off the identity: it has no cached digest. -/
theorem offSum_addMsg {s : State} {Ms : List Message} (hM : MInv parameter data s Ms) (L : QueryLog SigningSpec)
    (m : Message) :
    ((live L (addMsg Ms m)).map fun m' => offMass parameter data s m').sum =
      ((live L Ms).map fun m' => offMass parameter data s m').sum := by
  unfold addMsg
  split_ifs with hm
  · rfl
  · have hun : ∀ ρ, s.cache (blk parameter data m ρ) = none := by
      intro ρ
      by_contra h
      exact hm (hM.mem m ρ h)
    unfold live
    rw [List.filter_cons]
    split_ifs
    · rw [List.map_cons, List.sum_cons, offMass_untouched s m hun, zero_add]
    · rfl

end OffMass

/-! ### A new pair -/

section NewPair

variable (K : Ctx) (data : PublicData) (wbar κ : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight))) (Qtot : ℕ)
  (model : HiddenRows.Model HashInput HashOutput Address Coordinate)

/-- A new pair moves the near potential down by one level. -/
theorem potNF_newPair (hw : wbar ≤ 1) {s : State} {P : List Pair} {Ms : List Message} (hP : PInv K.p data s P)
    (hM : MInv K.p data s Ms) {p : Pair}
    (hp0 : s.cache (pblk K.p data p firstCall) = none) (L : QueryLog SigningSpec)
    (hrate : MsgLive L p.1 → Rate K.p data wbar s p.1) (d : Multiset View) (j : ℕ) :
    pairE (fun u => potNF K data wbar Fail (withPair K.p data s p u) (addPair K.p P p u) (addMsg Ms p.1) L d j) ≤
      potNF K data wbar Fail s P Ms L d (j + 1) := by
  unfold potNF potG
  by_cases hL : False ∨ signatureLimit < L.length
  · simp only [ite_eq_left hL, pairE_const, le_refl]
  · simp only [ite_eq_right hL]
    have h := coreG_newPair wbar 0 Fail witnessNear_props hw ENNReal.zero_ne_top hP hM hp0 L hrate d
      (signatureLimit - L.length) j
    rwa [add_zero] at h

/-- **A new pair, the coin risk**: the mass off the identity of the message grows by at most the
creation rate in the mean, whether or not the message is live. -/
theorem coinRiskF_newPair {s : State} {Ms : List Message} (hM : MInv K.p data s Ms) (L : QueryLog SigningSpec)
    (p : Pair) (hp0 : s.cache (pblk K.p data p firstCall) = none) (y : ℕ) :
    pairE (fun u => coinRiskF K data (withPair K.p data s p u) (addMsg Ms p.1) L y) ≤
      coinRiskF K data s Ms L (y + 1) := by
  unfold coinRiskF
  rw [pairE_add, pairE_const, ← offSum_addMsg hM L p.1]
  have h := offSum_newPair (parameter := K.p) (data := data) s p hp0 (live L (addMsg Ms p.1))
    (live_nodup L (addMsg_nodup hM.nodup _))
  calc _ ≤ ((live L (addMsg Ms p.1)).map fun m => offMass K.p data s m).sum + rateS + (y : ℝ≥0∞) * rateS :=
        add_le_add h le_rfl
    _ = _ := by push_cast; ring

/-- **A new pair, the coin potential**: `y (offSum + rateS) + C(y, 2) rateS = y offSum + C(y + 1, 2) rateS`. -/
theorem coinPotF_newPair {s : State} {Ms : List Message} (hM : MInv K.p data s Ms) (L : QueryLog SigningSpec)
    (p : Pair) (hp0 : s.cache (pblk K.p data p firstCall) = none) (y : ℕ) :
    pairE (fun u => coinPotF K data (withPair K.p data s p u) (addMsg Ms p.1) L y) ≤
      coinPotF K data s Ms L (y + 1) := by
  unfold coinPotF
  rw [pairE_const_mul, pairE_add, pairE_const_mul, pairE_const, ← offSum_addMsg hM L p.1]
  have h := offSum_newPair (parameter := K.p) (data := data) s p hp0 (live L (addMsg Ms p.1))
    (live_nodup L (addMsg_nodup hM.nodup _))
  have hy : ((y : ℝ≥0∞)) ≤ ((y + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.le_succ y
  calc _ ≤ ν * ((y : ℝ≥0∞) * (((live L (addMsg Ms p.1)).map fun m => offMass K.p data s m).sum + rateS) +
          ((Nat.choose y 2 : ℕ) : ℝ≥0∞) * rateS) := by gcongr
    _ = ν * ((y : ℝ≥0∞) * ((live L (addMsg Ms p.1)).map fun m => offMass K.p data s m).sum +
          ((Nat.choose (y + 1) 2 : ℕ) : ℝ≥0∞) * rateS) := by
        rw [Nat.choose_succ_succ' y 1, Nat.choose_one_right]
        push_cast
        ring
    _ ≤ _ := by gcongr

end NewPair

/-! ### Any other ordinary query -/

/-! ### The start -/

section Start

variable (K : Ctx) (data : PublicData) (wbar κ : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))

theorem potNF_start (known : HiddenReveal.Knowledge Coordinate) (total : ℕ) :
    potNF K data wbar Fail (DebtState.start K.initial known) [] [] [] 0 total =
      total * (startNearF wbar total + failMass Fail) + signatureLimit * failMass Fail := by
  unfold potNF potG
  rw [ite_eq_right (by simp)]
  unfold coreG
  simp only [List.map_nil, List.sum_nil, zero_add, List.length_nil, Nat.sub_zero]
  rfl

/-- The coin potential at the start: the digest queries of the budget after each unit. -/
theorem coinPotF_start (s : State) (total : ℕ) :
    coinPotF K data s [] [] total = ν * (((Nat.choose total 2 : ℕ) : ℝ≥0∞) * rateS) := by
  unfold coinPotF live
  simp

/-- **The start of the contact potential.** -/
theorem psiF_start (Lmax : ℕ) (known : HiddenReveal.Knowledge Coordinate) (total : ℕ) :
    psiF K data wbar κ Fail Lmax (DebtState.start K.initial known) [] [] [] 0 [] total =
      ν * (((Nat.choose total 2 : ℕ) : ℝ≥0∞) * rateS) +
        κ * ν * ∑ j ∈ Finset.range total, ((j : ℝ≥0∞) * (startNearF wbar j + failMass Fail) +
          signatureLimit * failMass Fail) + lam Lmax 0 total := by
  unfold psiF psiCoreF
  rw [ite_eq_right (by simp)]
  have hw0 : ∀ g, K.wsum g (DebtState.start K.initial known) = 0 := fun g => by
    unfold Ctx.wsum
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [ite_eq_right]
    intro h
    cases h
  rw [hw0, zero_add]
  simp only [potNF_start, coinPotF_start]
  rfl

end Start

end FORS.Security.ForsPotential
end

end

-- FORS/SmallBudget/Contact/PotentialH.lean
section

@[expose] public section

/-! **The contact potential's payments with the honest signer**: `psiF` pays a new pair, any
other ordinary query and the end of the game under the invariants `BInvFH` (count kept for live
messages only), as under `BInvF`; and the contact bound for the game with the honest signer
(`advProgH`), given the honest signing call's payment and invariants. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsPotential

variable [Params]

open FORS.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenBridge
open HiddenReveal PotentialA
open Common.LoopWalk FORS.LoopWalk

attribute [local instance] Classical.propDecidable

section PaysH

variable (K : Ctx) (data : PublicData) (wbar κ : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight))) (Qtot : ℕ)
  (model : HiddenRows.Model HashInput HashOutput Address Coordinate)

theorem psiF_newPair {Cmax Lmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : Qtot ≤ Cmax) :
    NewPairPaysF K data Qtot model (psiF K data wbar κ Fail Lmax) := by
  intro budget s P Ms L d R hb hB p hp0
  have hw := hfair.le_one
  set ℓ := (livePairs L P).length with hℓ
  by_cases hcap : 1 ≤ lam Lmax ℓ budget
  · refine Or.inl (le_trans hcap ?_)
    unfold psiF psiCoreF
    exact le_add_self
  refine Or.inr ?_
  have hlen : ℓ ≤ Lmax := by
    by_contra hlt
    exact hcap (one_le_lam (by omega) budget)
  have hrate : MsgLive L p.1 → Rate K.p data wbar s p.1 := fun hlive =>
    rate_of_fair hfair s p.1 (by have := hB.count p.1 hlive; omega) (le_trans (landedCount_le hB.pinv L hlive) hlen)
  have hM := hB.minv
  obtain ⟨y, rfl⟩ : ∃ y, budget = y + 1 := ⟨budget - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hlam : pairE (fun u => lam Lmax (livePairs L (addPair K.p P p u)).length y) ≤ lam Lmax ℓ (y + 1) :=
    pairE_lam_addPair K.p Lmax y L P p
  unfold psiF psiCoreF
  rw [pairE_add]
  refine add_le_add ?_ hlam
  by_cases hL : signatureLimit < L.length
  · simp only [ite_eq_left hL, pairE_const, le_refl]
  simp only [ite_eq_right hL]
  have hfresh : ∀ call, s.cache (pblk K.p data p call) = none := hB.pinv.first p hp0
  have hi : ∀ call, K.initial (pblk K.p data p call) = none := fun call =>
    initial_none_of_fresh K.initial s hB.inv.prepared _ (hfresh call)
  have hnf : ∀ (call : DigestCall) (f : FIn), pblk K.p data p call ≠ f.input K.p := fun call f =>
    msg_ne_fleaf (msgInput_digestInput K.p data.root p.1 p.2 call)
  have hw' : ∀ (g : FIn → ℝ≥0∞) u, K.wsum g (withPair K.p data s p u) = K.wsum g s := fun g u =>
    K.wsum_storeAll_other g _ u s (pblk_call_injective K.p data p) hfresh hi hnf
  set wS := K.wsum (gA R 0) s with hwS
  set wU := K.wsum (fun f => if Settled R f then 0 else 1) s with hwU
  have hpt : ∀ u, K.wsum (gA R (coefU K data wbar Fail (withPair K.p data s p u) (addPair K.p P p u)
        (addMsg Ms p.1) L d y)) (withPair K.p data s p u) =
      wS + wU * (sigRiskF L + coinRiskF K data (withPair K.p data s p u) (addMsg Ms p.1) L y +
        min 1 (potNF K data wbar Fail (withPair K.p data s p u) (addPair K.p P p u) (addMsg Ms p.1) L d y)) := by
    intro u
    rw [hw', wsum_gA]
    rfl
  simp only [hpt]
  rw [pairE_add, pairE_add, pairE_add, pairE_const, pairE_const_mul, pairE_add, pairE_add, pairE_const,
    pairE_const_mul, pairE_sum_range]
  have h0 := coinPotF_newPair K data hM L p hp0 y
  have h1 := coinRiskF_newPair K data hM L p hp0 y
  have h2 : pairE (fun u => min 1 (potNF K data wbar Fail (withPair K.p data s p u) (addPair K.p P p u)
      (addMsg Ms p.1) L d y)) ≤ min 1 (potNF K data wbar Fail s P Ms L d (y + 1)) :=
    le_trans (pairE_min_leF _)
      (min_le_min le_rfl (potNF_newPair K data wbar Fail hw hB.pinv hM hp0 L hrate d y))
  have h3 : ∑ j ∈ Finset.range y, pairE (fun u =>
      potNF K data wbar Fail (withPair K.p data s p u) (addPair K.p P p u) (addMsg Ms p.1) L d j) ≤
      ∑ j ∈ Finset.range (y + 1), potNF K data wbar Fail s P Ms L d j := by
    rw [Finset.sum_range_succ']
    exact le_trans (Finset.sum_le_sum fun j _ =>
      potNF_newPair K data wbar Fail hw hB.pinv hM hp0 L hrate d j) le_self_add
  rw [wsum_gA K R (coefU K data wbar Fail s P Ms L d (y + 1)) s, ← hwS, ← hwU]
  unfold coefU
  gcongr

theorem psiF_ordinary (hMp : model.parse = HiddenGraph.parse K.p (candidateActive K.p))
    (hMi : model.incoming = Address.inputCoordinate) (hw : wbar ≤ 1) {payB : ℝ≥0∞}
    (hκ : ν ≤ payB + κ * ν) (Lmax : ℕ) :
    OrdinaryPaysF K data Qtot model (IsFleafIn K.p) (ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB)
      (psiF K data wbar κ Fail Lmax) := by
  intro budget s P Ms L d R hb hB x hnew
  obtain ⟨y, rfl⟩ : ∃ y, budget = y + 1 := ⟨budget - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hmass : ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] = 1 := by simp
  unfold psiF psiCoreF
  simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, hmass, one_mul]
  rw [add_right_comm]
  refine add_le_add ?_ (lam_mono le_rfl (Nat.le_succ y))
  by_cases hL : signatureLimit < L.length
  · simp only [ite_eq_left hL, mul_zero, tsum_zero, zero_le]
  simp only [ite_eq_right hL]
  set C0 := coefU K data wbar Fail s P Ms L d y with hC0
  set Q := potNF K data wbar Fail s P Ms L d y with hQ
  set S := ∑ j ∈ Finset.range y, potNF K data wbar Fail s P Ms L d j with hS
  set f1 : ℝ≥0∞ := if IsFleafIn K.p x then 1 else 0 with hf1
  have hpt : ∀ r ∈ support (ordinaryStep model x s.known s),
      K.wsum (gA R (coefU K data wbar Fail r.2 P Ms L d y)) r.2 + coinPotF K data r.2 Ms L y +
          κ * ν * ∑ j ∈ Finset.range y, potNF K data wbar Fail r.2 P Ms L d j ≤
        K.wsum (gA R C0) r.2 + coinPotF K data s Ms L y + κ * ν * S := by
    intro r hr
    have hext := ordinaryStep_extends model x s r hr
    have hblocks := same_blocks (parameter := K.p) (data := data) hext (ordinaryStep_cache_ne model x s r hr) hnew
    have hcalls : ∀ q : Pair, LandedIn K.p data s q → ∀ call,
        r.2.cache (pblk K.p data q call) = s.cache (pblk K.p data q call) := by
      intro q hq call
      obtain ⟨w, hw⟩ := Option.ne_none_iff_exists'.1 (hB.pinv.all q hq call)
      rw [hw]
      exact hext.1 _ w hw
    have hcoin : coinRiskF K data r.2 Ms L y = coinRiskF K data s Ms L y := by
      unfold coinRiskF
      simp only [offMass_blocks hblocks]
    have hgrow : ∀ j, potNF K data wbar Fail r.2 P Ms L d j ≤ potNF K data wbar Fail s P Ms L d j := fun j =>
      potG_grow wbar 0 Fail witnessNear_props (fun _ _ _ h => h) hw ENNReal.zero_ne_top hext hblocks
        hcalls (fun q hq => (hB.pinv.mem q).1 hq) Ms L d le_rfl
    have hcoinP : coinPotF K data r.2 Ms L y = coinPotF K data s Ms L y := by
      unfold coinPotF
      simp only [offMass_blocks hblocks]
    refine add_le_add (add_le_add (wsum_mono_g K (fun f => gA_mono R ?_ f) r.2) (le_of_eq hcoinP))
      (mul_le_mul_right (Finset.sum_le_sum fun j _ => hgrow j) _)
    rw [hC0]; unfold coefU; rw [hcoin]
    gcongr
    exact hgrow y
  have hC : ∀ f : FIn, x = f.input K.p → s.known f.inC = none → gA R C0 f ≤ C0 := by
    intro f _ hk
    unfold gA
    rw [ite_eq_right (not_settled_of_unknown hB.rinv hk)]
  have hmean := K.wsum_ordinary model hMp hMi hB.inv hB.gc x (gA R C0) C0 hC
  have hf1le : f1 ≤ 1 := by rw [hf1]; split_ifs <;> simp
  have hC0le : ν * C0 * f1 ≤ (ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB) * f1 + ν * coinRiskF K data s Ms L y +
      κ * ν * Q := by
    have hsig : sigRiskF L ≤ (signatureLimit : ℝ≥0∞) * revRate := by
      unfold sigRiskF
      gcongr
      exact_mod_cast Nat.sub_le _ _
    calc ν * C0 * f1 = (ν * sigRiskF L + ν * min 1 Q) * f1 + ν * coinRiskF K data s Ms L y * f1 := by
          rw [hC0]; unfold coefU; ring
      _ ≤ (ν * ((signatureLimit : ℝ≥0∞) * revRate) + (payB + κ * ν * Q)) * f1 + ν * coinRiskF K data s Ms L y * 1 := by
          gcongr
          exact capped_splitF hκ Q
      _ = (ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB) * f1 + ν * coinRiskF K data s Ms L y +
            κ * ν * Q * f1 := by ring
      _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right' hf1le)
  calc _ ≤ ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] *
        (K.wsum (gA R C0) r.2 + coinPotF K data s Ms L y + κ * ν * S) := by
        refine tsum_le_tsum fun r => ?_
        by_cases hr : r ∈ support (ordinaryStep model x s.known s)
        · exact mul_le_mul_right (hpt r hr) _
        · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul, zero_mul]
    _ = ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] * K.wsum (gA R C0) r.2 +
          (coinPotF K data s Ms L y + κ * ν * S) := by
        simp only [mul_add, tsum_add, ENNReal.tsum_mul_right, hmass, one_mul]
        ring
    _ ≤ (K.wsum (gA R C0) s + ν * C0 * f1) + (coinPotF K data s Ms L y + κ * ν * S) :=
        add_le_add hmean le_rfl
    _ ≤ K.wsum (gA R C0) s + ((ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB) * f1 +
          ν * coinRiskF K data s Ms L y + κ * ν * Q) + (coinPotF K data s Ms L y + κ * ν * S) := by
        gcongr
    _ = K.wsum (gA R C0) s + (coinPotF K data s Ms L y + ν * coinRiskF K data s Ms L y) + κ * ν * (S + Q) +
          (ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB) * f1 := by ring
    _ ≤ K.wsum (gA R (coefU K data wbar Fail s P Ms L d (y + 1))) s +
          coinPotF K data s Ms L (y + 1) +
          κ * ν * ∑ j ∈ Finset.range (y + 1), potNF K data wbar Fail s P Ms L d j +
          (ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB) * f1 := by
        rw [Finset.sum_range_succ, ← coinPotF_succ]
        gcongr
        refine wsum_mono_g K (fun f => gA_mono R ?_ f) s
        rw [hC0]; unfold coefU
        gcongr
        · exact coinRiskF_mono K data s Ms L (Nat.le_succ y)
        · exact potNF_mono K data wbar Fail hw s P (fun q hq => (hB.pinv.mem q).1 hq) Ms L d
            (Nat.le_succ y)

/-- A near cover of a valid finished game makes the near potential at least one. -/
theorem potNF_ge_of_near (hw : wbar ≤ 1) {budget : ℕ} {s : State} {P : List Pair} {Ms : List Message}
    {d : Multiset View} {R : List Coordinate} {L : QueryLog SigningSpec}
    (hB : BInvFH K data Qtot model s P Ms L d R budget) {T : Coordinate → Digest}
    {forgery : Forgery} {verified : Bool}
    (h : ForsNearRecorded s T K data.root (forgery, L, verified) R) :
    1 ≤ potNF K data wbar Fail s P Ms L d budget := by
  obtain ⟨hvalid, digest, hdig, -, hunsigned, κ, -, hcov⟩ := h
  set q : Pair := (forgery.message, forgery.signature.randomness) with hq
  have hpb : cachedDigest s.cache K.p data.root forgery.message forgery.signature.randomness =
      (pcache K.p data q.1 s q.2).map truncateMessageDigest := rfl
  rw [hpb] at hdig
  cases h0 : pcache K.p data q.1 s q.2 with
  | none =>
      rw [h0] at hdig
      cases hdig
  | some u =>
      rw [h0] at hdig
      have hdig' : truncateMessageDigest u = digest := by simpa using hdig
      subst hdig'
      have hlanded : LandedIn K.p data s q :=
        ⟨u firstCall, cached_of_pcache K.p data (p := q) h0 firstCall, landed_full _ _⟩
      have hqP := (hB.pinv.mem q).2 hlanded
      have hv : pview K.p data s q = Lifetime.localDigestView (truncateMessageDigest u) :=
        pview_of_pcache (q := q) h0
      unfold potNF potG
      rw [ite_eq_right (by
        rintro (h | h)
        · exact h
        · exact absurd hvalid (by simp [SigningTranscript.Valid]; omega))]
      unfold coreG
      refine le_trans ?_ (le_trans (List.le_sum_of_mem (List.mem_map_of_mem hqP)) (le_self_add.trans le_self_add))
      unfold candG
      rw [ite_eq_left (show Unsigned L q from hunsigned)]
      split_ifs
      · exact le_rfl
      · calc (1 : ℝ≥0∞) ≤ witnessNear (pview K.p data s q) d := by
              rw [hv]
              exact nearWitness_pos hB.dinv _ κ hcov
          _ ≤ _ := base_le_candValueG wbar witnessNear_props hw s Ms L d _ _ q

/-- **The end of the game.** -/
theorem psiF_final (hw : wbar ≤ 1) (Lmax : ℕ) :
    FinalPaysF K data Qtot model (psiF K data wbar κ Fail Lmax) (finalA4 K data.root) := by
  intro budget s P Ms L d R hB forgery verified
  unfold finalA4
  rw [Option.elim_some]
  by_cases hL : signatureLimit < L.length
  · refine le_of_eq_of_le (prEvent_eq_zero_of_forall_mem_support _ _ fun T _ h => ?_) zero_le
    exact absurd h.1 (by simp [SigningTranscript.Valid]; omega)
  unfold psiF psiCoreF
  rw [ite_eq_right hL]
  refine le_trans ?_ (le_trans le_self_add (le_trans le_self_add le_self_add))
  let near : Prop := 1 ≤ potNF K data wbar Fail s P Ms L d budget
  have hsub : ∀ T, SigningTranscript.Valid L ∧ A4ev K data.root T s (forgery, L, verified) R →
      ∃ f ∈ (Finset.univ : Finset FIn), K.FCT T s f ∧ Ctx.Recd s f ∧ (Settled R f ∨ near) := by
    rintro T ⟨-, h | h⟩
    · obtain ⟨index, κ, leaf, hmem, v, hfct, hrec⟩ := h
      exact ⟨⟨index, κ, leaf, v⟩, Finset.mem_univ _, hfct, hrec, Or.inl hmem⟩
    · have hn := potNF_ge_of_near K data wbar Fail Qtot model hw hB h
      obtain ⟨-, digest, -, -, -, κ, ⟨v, hfct, hrec⟩, -⟩ := h
      exact ⟨_, Finset.mem_univ _, hfct, hrec, Or.inr hn⟩
  calc Pr{let T ← completion s.known}[SigningTranscript.Valid L ∧ A4ev K data.root T s (forgery, L, verified) R]
      ≤ Pr{let T ← completion s.known}[∃ f ∈ (Finset.univ : Finset FIn), K.FCT T s f ∧ Ctx.Recd s f ∧ (Settled R f ∨ near)] := prEvent_mono_of_support _ _ _ fun T _ h => hsub T h
    _ ≤ ∑ f ∈ (Finset.univ : Finset FIn),
          Pr{let T ← completion s.known}[K.FCT T s f ∧ Ctx.Recd s f ∧ (Settled R f ∨ near)] :=
        prEvent_exists_finset_le _ _ _
    _ ≤ K.wsum (gA R (coefU K data wbar Fail s P Ms L d budget)) s := by
        unfold Ctx.wsum
        refine Finset.sum_le_sum fun f _ => ?_
        by_cases hc : Ctx.Recd s f ∧ (Settled R f ∨ near)
        · rw [ite_eq_left hc.1]
          calc Pr{let T ← completion s.known}[K.FCT T s f ∧ Ctx.Recd s f ∧ (Settled R f ∨ near)]
              ≤ Pr{let T ← completion s.known}[K.FCT T s f] := prEvent_mono_of_support _ _ _ fun T _ h => h.1
            _ = K.cw s f := K.prob_fct s f
            _ ≤ gA R (coefU K data wbar Fail s P Ms L d budget) f * K.cw s f := by
                refine le_mul_of_one_le_left zero_le ?_
                unfold gA
                split_ifs with hS
                · exact le_rfl
                · rcases hc.2 with h | h
                  · exact absurd h hS
                  · unfold coefU
                    refine le_trans ?_ le_add_self
                    rw [min_eq_left h]
        · rw [prEvent_eq_zero_of_forall_mem_support _ _ fun T _ h => hc h.2]
          exact zero_le

end PaysH

/-! ### The bound -/

section BoundH

variable (K : Ctx) (data : PublicData) (wbar κ : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  (model : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (hMp : model.parse = HiddenGraph.parse K.p (candidateActive K.p))
  (hMi : model.incoming = Address.inputCoordinate)

include hMp hMi in
/-- **The contact bound with the honest signer**, for the game whose signer reads
honestly (`advProgH`), given that an honest signing call on a fresh message pays the potential
(`SignPaysF`) and keeps the invariants (`SignInvH`). -/
theorem a4F_bound (hparse : ∀ p call, model.parse (pblk K.p data p call) = none)
    (hmsg : ∀ x, IsMsgInput x → K.tg.kind x = .none)
    (hclean : ∀ p call, K.initial (pblk K.p data p call) = none)
    (total : ℕ) {Cmax Lmax : ℕ} (hfair : FairS wbar Cmax Lmax) (hQ : total ≤ Cmax)
    {payB : ℝ≥0∞} (hκ : ν ≤ payB + κ * ν)
    (hsign : SignPaysF K data total model (psiF K data wbar κ Fail Lmax))
    (hsinv : SignInvH K data total model)
    (M : OracleComp (OracleWorld + SigningSpec) Forgery) (hnr : NoRepeat M [])
    (known : HiddenReveal.Knowledge Coordinate) (hinv : K.Inv (DebtState.start K.initial known)) :
    ∑' out, Pr{let x ← interp K.tg K.initial model (advProgH K.p data M []) total (DebtState.start K.initial known)}[x = out] *
        finalA4 K data.root out.1.1 out.1.2.1 out.2 ≤
      (ν * (((Nat.choose total 2 : ℕ) : ℝ≥0∞) * rateS) +
        κ * ν * ∑ j ∈ Finset.range total, ((j : ℝ≥0∞) * (startNearF wbar j + failMass Fail) +
          signatureLimit * failMass Fail) + lam Lmax 0 total) +
        (ν * ((signatureLimit : ℝ≥0∞) * revRate) + payB) *
          expCount K model (IsFleafIn K.p) (advProgH K.p data M []) total (DebtState.start K.initial known) := by
  rw [← psiF_start K data wbar κ Fail Lmax known total]
  exact final_le_startF K data model (IsFleafIn K.p) _ hMp hMi hparse
    (fun p call => by
      rintro ⟨f, hf⟩
      exact msg_ne_fleaf (msgInput_digestInput K.p data.root p.1 p.2 call) hf) hmsg hclean total
    (fun _ _ => rfl) (finalA4_le_one K data.root) (finalA4_store K data.root)
    (psiF_newPair K data wbar κ Fail total model hfair hQ)
    (psiF_ordinary K data wbar κ Fail total model hMp hMi hfair.le_one hκ Lmax)
    hsign hsinv
    (psiF_final K data wbar κ Fail total model hfair.le_one Lmax) M hnr known hinv

end BoundH

end FORS.Security.ForsPotential
end

end

-- FORS/SmallBudget/SampleEvents.lean
section

@[expose] public section

/-! **One sample of the small-budget route.** On the stopped experiment with the above-word values
exposed, a correct guess or the refined bad event of a valid finished run is a payoff event of the
linear potential, the event of the contact bound A4 against the completed table, or a cover. The
linear potential leaves `(ρ - 1 - x) 2^-128` per FORS leaf query unused; A4 takes
`2^-128 (N rate + 1 - κ)` of it, which fits once `κ ≥ 2 - ρ + x + N rate`. -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenReveal
  FORS.Base.Domination
open HiddenBridge PotentialA

attribute [local instance] Classical.propDecidable

open Completeness SeedModel _root_.FORS.Security.Graph Assembly Reduce Internalize in
attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

/-! ### Flagged touches are digest queries -/

section Flagged

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
variable (tg : Targeting D R ι) (initial : HiddenOutside.Cache D R) (model : HiddenRows.Model D R A ι)
variable {H : Type} [HonestInputs H D]

omit [Fintype ι] [SampleableType R] in
theorem flaggedCount_touch_leF (state : DebtState D R ι) (input : (SourceCostSpec D R ι H).Domain) :
    flaggedCount tg (touch tg initial state input) ≤ digestCount tg (recorded input) := by
  rcases input with (draw | (bytes | coordinate)) | (amount | honest)
  · simp [touch, flaggedCount, recorded, digestCount]
  · by_cases hd : tg.digest bytes
    · simp only [touch, flaggedCount, recorded, digestCount, hd, List.filter_cons, List.filter_nil]
      split_ifs <;> simp_all
    · simp [touch, flaggedCount, recorded, digestCount, hd]
  · simp [touch, flaggedCount, recorded, digestCount]
  · simp [touch, flaggedCount, recorded, digestCount]
  · simp [touch, flaggedCount, recorded, digestCount]

omit [Fintype ι] in
theorem flagged_le_digestF {α : Type} (comp : OracleComp (SourceCostSpec D R ι H) α) :
    ∀ budget s, ∀ out ∈ support (interp tg initial model comp budget s),
      flaggedCount tg out.1.2.2.2 ≤ digestCount tg out.1.2.2.1 := by
  induction comp using OracleComp.inductionOn with
  | pure value =>
      intro budget s out hout
      rw [interp_pure, support_pure, Set.mem_singleton_iff] at hout
      subst hout
      simp [flaggedCount, digestCount]
  | query_bind input next ih =>
      intro budget s out hout
      rw [interp_query_bind] at hout
      split_ifs at hout with hcost
      · rw [support_bind] at hout
        simp only [Set.mem_iUnion, support_map, Set.mem_image] at hout
        obtain ⟨result, hresult, inner, hinner, rfl⟩ := hout
        simp only [flaggedCount_append, digestCount_append]
        exact Nat.add_le_add (flaggedCount_touch_leF tg initial s input) (ih result.1 _ _ inner hinner)
      · rw [support_pure, Set.mem_singleton_iff] at hout
        subst hout
        simp [flaggedCount, digestCount]

omit [Fintype ι] in
theorem expectedFlagged_le_digestF {α : Type} (comp : OracleComp (SourceCostSpec D R ι H) α) (budget : ℕ)
    (s : DebtState D R ι) :
    expectedFlagged tg initial model comp budget s ≤
      ∑' out, Pr{let x ← interp tg initial model comp budget s}[x = out] * (digestCount tg out.1.2.2.1 : ℝ≥0∞) := by
  unfold expectedFlagged
  refine tsum_le_tsum fun out => ?_
  by_cases hout : out ∈ support (interp tg initial model comp budget s)
  · exact mul_le_mul_right (by exact_mod_cast flagged_le_digestF tg initial model comp budget s out hout) _
  · rw [(prEvent_eq_zero_of_not_mem_support _) hout, zero_mul, zero_mul]

end Flagged

/-! ### The pointwise split of the refined bad event -/

/-! ### Helpers -/

section Helpers

open Completeness SeedModel _root_.FORS.Security.Graph Assembly Reduce Internalize

theorem targetingA_msgF (parameterOutput : HashOutput) (fixed : HiddenGraph.Table) (highs : CoordinateHighs)
    (remaining : RemainingOutputs) (results : OtsKey → Option (Counter × Encoding)) (x : HashInput)
    (h : IsMsgInput x) : (targetingA parameterOutput fixed highs remaining results).kind x = .none := by
  show (if SecondOrderInput (truncateHash parameterOutput) results x then .none
    else sampleKind parameterOutput fixed highs remaining results x) = .none
  split_ifs
  · rfl
  · exact sampleTargeting_msg parameterOutput fixed highs remaining results x h

theorem numeric_monoF {ρ x x' : ℝ} (h : Numeric ρ x) (hx : x' ≤ x) (_hx0 : 0 ≤ x') : Numeric ρ x' where
  low := h.low
  high := h.high
  enc := by
    have h1 := h.enc
    have h2 : 0 ≤ 2 - ρ := by linarith [h.high]
    have h3 : (2 - ρ) * x' ≤ (2 - ρ) * x := mul_le_mul_of_nonneg_left hx h2
    nlinarith
  contact := by have := h.contact; linarith
  small := by have := h.small; linarith

theorem probEvent_le_endValueF (payoff : (Coordinate → Digest) → State → ℝ≥0∞) (s : State)
    (E : (Coordinate → Digest) → Prop) (h : ∀ T, E T → payoff T s = 1) :
    Pr{let x ← completion s.known}[E x] ≤ endValue payoff s := by
  rw [OracleComp.prEvent_eq_tsum_ite]
  unfold endValue
  refine tsum_le_tsum fun T => ?_
  split_ifs with hT
  · rw [h T hT, mul_one]
  · exact bot_le

theorem digestCount_cons_inrF {D R ι : Type} (tg : Targeting D R ι) (amount : ℕ) (entries : List (Entry D)) :
    digestCount tg (.inr amount :: entries) = digestCount tg entries := by
  simp [digestCount]

/-- The reveal rate in real form. -/
theorem revRate_eq : revRate = ENNReal.ofReal (((2 : ℝ) ^ subtreeHeight * 2 ^ forsHeight)⁻¹) := by
  unfold revRate
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos (by positivity)]
  push_cast
  norm_num

/-- One contact split between the A4 payment `(1 - κ) 2^-128` and `κ 2^-128`. -/
theorem arm_splitF (κ : ℝ) : ν ≤ ν * ENNReal.ofReal (1 - κ) + ENNReal.ofReal κ * ν :=
  calc ν = ν * ENNReal.ofReal ((1 - κ) + κ) := by rw [sub_add_cancel, ENNReal.ofReal_one, mul_one]
    _ ≤ ν * (ENNReal.ofReal (1 - κ) + ENNReal.ofReal κ) := mul_le_mul_right ENNReal.ofReal_add_le _
    _ = _ := by ring

/-- **The A4 payments per FORS leaf query fit in the slack of the linear potential.** -/
theorem arm_paysF (ρ x κ : ℝ) (hκ1 : κ ≤ 1)
    (hκ : 2 - ρ + x + (signatureLimit : ℝ) * (((2 : ℝ) ^ subtreeHeight * 2 ^ forsHeight)⁻¹) ≤ κ) :
    ν * ((signatureLimit : ℝ≥0∞) * revRate) + ν * ENNReal.ofReal (1 - κ) ≤
      ENNReal.ofReal ((ρ - 1 - x) / 2 ^ 128) := by
  have hm : (0 : ℝ) ≤ (signatureLimit : ℝ) * (((2 : ℝ) ^ subtreeHeight * 2 ^ forsHeight)⁻¹) := by positivity
  have hν : (0 : ℝ) ≤ ((2 : ℝ) ^ 128)⁻¹ := by positivity
  have h1 : (0 : ℝ) ≤ 1 - κ := by linarith
  rw [ν_eq_ofReal, revRate_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul hν, ← ENNReal.ofReal_mul hν, ← ENNReal.ofReal_add (mul_nonneg hν hm) (mul_nonneg hν h1)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_eq_inv_mul, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) hν

/-- The near forecast at the start grows with the number of future pairs. -/
theorem startNearF_mono {wbar : ℝ≥0∞} (hw : wbar ≤ 1) {j k : ℕ} (hjk : j ≤ k) :
    startNearF wbar j ≤ startNearF wbar k := by
  unfold startNearF
  exact creations_mono_count Finset.univ_nonempty landing_le_one
    (fun v I => virtualOnce_le_consM hw (excessW_props witnessNear_props ENNReal.zero_ne_top).1 signatureLimit I v 0)
    (fun _ _ h => virtualOnce_perm signatureLimit h 0) hjk []

/-- **The start sum.** With `startNear y ≤ 2h`, the near potentials at the levels below `y` sum
to at most `y (y (h + φ) + N φ)`. -/
theorem start_sum_leF {wbar : ℝ≥0∞} (hw : wbar ≤ 1) (y : ℕ) (φ h : ℝ≥0∞) (hh : startNearF wbar y ≤ 2 * h) :
    ∑ j ∈ Finset.range y, ((j : ℝ≥0∞) * (startNearF wbar j + φ) + signatureLimit * φ) ≤
      y * (y * (h + φ) + signatureLimit * φ) := by
  set T : ℝ≥0∞ := ∑ j ∈ Finset.range y, (j : ℝ≥0∞) with hTdef
  have hT : T * 2 ≤ (y : ℝ≥0∞) * y := by
    have h1 : (∑ j ∈ Finset.range y, j) * 2 ≤ y * y := by
      rw [Finset.sum_range_id_mul_two]
      exact Nat.mul_le_mul_left _ (Nat.sub_le y 1)
    have h2 : (((∑ j ∈ Finset.range y, j) * 2 : ℕ) : ℝ≥0∞) ≤ ((y * y : ℕ) : ℝ≥0∞) := Nat.cast_le.2 h1
    simpa only [hTdef, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using h2
  calc ∑ j ∈ Finset.range y, ((j : ℝ≥0∞) * (startNearF wbar j + φ) + signatureLimit * φ)
      ≤ ∑ j ∈ Finset.range y, ((j : ℝ≥0∞) * (2 * h + φ) + signatureLimit * φ) := by
        refine Finset.sum_le_sum fun j hj => ?_
        gcongr
        exact le_trans (startNearF_mono hw (Finset.mem_range.1 hj).le) hh
    _ = T * 2 * h + T * φ + y * (signatureLimit * φ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ ≤ y * y * h + y * y * φ + y * (signatureLimit * φ) := by
        gcongr
        exact le_trans (le_mul_of_one_le_right' one_le_two) hT
    _ = _ := by ring

/-- The creation rate of the scan signer in real form: `(2 − 1/M) / 2^128`, `M = scanM`. -/
theorem rateS_eqF : rateS = ENNReal.ofReal ((2 - 1 / (H0.scanM : ℝ)) / 2 ^ 128) := by
  have hM : (1 : ℝ) ≤ (H0.scanM : ℝ) := by exact_mod_cast H0.scanM_pos
  have h1M : (0 : ℝ) ≤ 1 - 1 / (H0.scanM : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; exact hM
  have hc : (Fintype.card Randomness : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2 ^ 128) := by
    rw [GraphView.card_randomness, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    rw [← ENNReal.ofReal_natCast]
    congr 1
    norm_num
  have hl1 : (1 : ℝ≥0∞) - landing = ENNReal.ofReal (1 - 1 / (H0.scanM : ℝ)) := by
    rw [H0.landing_eq_M, ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  unfold rateS
  rw [hc, hl1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add h1M (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end Helpers

end FORS.Security.ForsPotential
end

end

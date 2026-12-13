module

public import LeanSphincs.Proof.LazyRun.InterpreterFacts

@[expose] public section

/-! Weighted saturation payments: a digest query pays the baseline times the current survival
weight. The survival weight is a supermartingale of the interpreted run: untargeted reads keep it,
fresh answers and guesses only lower it, and exposures keep it in expectation. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
attribute [local instance] saturationDecEqCoordinate
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

/-! ### The survival weight is a supermartingale -/

theorem debts_finiteW (state : DebtState D R ι) (coordinate : ι) :
    (debts tg initial state coordinate).Finite := Set.toFinite _

theorem survival_le_of_extendsW {state state' : DebtState D R ι} (h : Extends state state')
    (hknown : state'.known = state.known) :
    survival tg initial state' ≤ survival tg initial state := by
  unfold survival
  rw [hknown]
  refine Finset.prod_le_prod fun coordinate _ => ?_
  split_ifs
  · refine tsub_le_tsub_left (ENNReal.div_le_div_right ?_ _) _
    exact ENat.toENNReal_le.mpr (Set.encard_le_encard (debts_mono tg initial h coordinate))
  · exact le_rfl

theorem weight_le_of_extendsW {state state' : DebtState D R ι} (h : Extends state state')
    (hknown : state'.known = state.known) :
    weight tg initial state' ≤ weight tg initial state := by
  unfold weight
  by_cases hr : Realized tg initial state
  · rw [ite_eq_left (realized_of_extends tg initial h hr), ite_eq_left hr]
  · rw [ite_eq_right hr]
    split_ifs
    · exact bot_le
    · exact survival_le_of_extendsW tg initial h hknown

theorem weight_store_untargetedW (state : DebtState D R ι) (x : D) (u : R) (hk : tg.kind x = .none) :
    weight tg initial (state.store x u) = weight tg initial state := by
  have hknown : (state.store x u).known = state.known := rfl
  unfold weight survival
  simp only [realized_store_untargeted tg initial state x u hk, debts_store_untargeted tg initial state x u hk,
    hknown]

theorem meanWeight_le_of_supportW {β : Type} (step : ProbComp (β × DebtState D R ι)) (c : ℝ≥0∞)
    (h : ∀ r ∈ support step, weight tg initial r.2 ≤ c) : meanWeight tg initial step ≤ c := by
  unfold meanWeight
  calc ∑' r, Pr{let x ← step}[x = r] * weight tg initial r.2 ≤ ∑' r, Pr{let x ← step}[x = r] * c := by
        refine tsum_le_tsum fun r => ?_
        by_cases hr : r ∈ support step
        · exact mul_le_mul_right (h r hr) _
        · rw [(prEvent_eq_zero_of_not_mem_support _) hr, zero_mul, zero_mul]
    _ ≤ c := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_of_le_one_left' (OracleComp.tsum_prEvent_le_one _)

theorem readOutside_weight_leW (bytes : D) (state : DebtState D R ι) :
    ∀ r ∈ support (readOutside bytes state), weight tg initial r.2 ≤ weight tg initial state := by
  intro r hr
  rcases readOutside_support bytes state r hr with h | ⟨hc, h⟩
  · rw [h]
  · rw [h]
    exact weight_le_of_extendsW tg initial (extends_store state bytes r.1 hc) rfl

theorem meanWeight_costStep_leW (input : (SourceCostSpec D R ι).Domain) (state : DebtState D R ι) :
    meanWeight tg initial (costStep model input state) ≤ weight tg initial state := by
  rcases input with (draw | (bytes | coordinate)) | amount
  · refine meanWeight_le_of_supportW tg initial _ _ fun r hr => ?_
    change r ∈ support ((fun v => (v, state)) <$> (liftM (unifSpec.query draw) : ProbComp _)) at hr
    rw [support_map] at hr
    obtain ⟨v, _, rfl⟩ := hr
    exact le_rfl
  · rw [costStep_ordinary]
    unfold ordinaryStep
    split
    · refine meanWeight_le_of_supportW tg initial _ _ fun r hr => ?_
      rcases unparsedStep_support model bytes _ state r hr with hr | hr
      · exact readOutside_weight_leW tg initial bytes state r hr
      · rw [hr]
    · split
      · refine meanWeight_le_of_supportW tg initial _ _ fun r hr => ?_
        rcases readOutside_support bytes _ r hr with h | ⟨hc, h⟩
        · rw [h]
          exact weight_le_of_extendsW tg initial (extends_record state _) rfl
        · rw [h]
          exact weight_le_of_extendsW tg initial
            ((extends_record state _).trans (extends_store _ bytes r.1 hc)) rfl
      · split
        · rw [meanWeight_map, meanWeight_sample tg initial _ state (debts_finiteW tg initial state _)]
        · exact meanWeight_le_of_supportW tg initial _ _ (readOutside_weight_leW tg initial bytes state)
  · change meanWeight tg initial (sampleCoordinate coordinate state) ≤ _
    rw [meanWeight_sample tg initial coordinate state (debts_finiteW tg initial state _)]
  · change meanWeight tg initial (pure ((), state) : ProbComp _) ≤ _
    rw [meanWeight, OracleComp.tsum_prEvent_pure_mul]

theorem interp_weight_leW {α : Type} (computation : OracleComp (SourceCostSpec D R ι) α) :
    ∀ budget (state : DebtState D R ι),
      ∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] * weight tg initial out.2 ≤
        weight tg initial state := by
  induction computation using OracleComp.inductionOn with
  | pure value =>
      intro budget state
      rw [interp_pure, OracleComp.tsum_prEvent_pure_mul]
  | query_bind input next ih =>
      intro budget state
      rw [interp_query_bind]
      split_ifs with hcost
      · rw [OracleComp.tsum_prEvent_bind_mul]
        simp only [OracleComp.tsum_prEvent_map_mul]
        calc _ ≤ ∑' r, Pr{let x ← costStep model input state}[x = r] * weight tg initial r.2 :=
              tsum_le_tsum fun r => mul_le_mul_right (ih r.1 _ r.2) _
          _ ≤ _ := meanWeight_costStep_leW tg initial model input state
      · rw [OracleComp.tsum_prEvent_pure_mul]

theorem interp_weight_mul_leW {α : Type} (computation : OracleComp (SourceCostSpec D R ι) α) (budget : ℕ)
    (state : DebtState D R ι) (G : Run D ι α × DebtState D R ι → ℝ≥0∞) (K : ℝ≥0∞)
    (hG : ∀ out ∈ support (interp tg initial model computation budget state), G out ≤ K) :
    ∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] * (weight tg initial out.2 * G out) ≤
      weight tg initial state * K := by
  calc _ ≤ ∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] *
        (weight tg initial out.2 * K) := by
        refine tsum_le_tsum fun out => ?_
        by_cases hout : out ∈ support (interp tg initial model computation budget state)
        · exact mul_le_mul_right (mul_le_mul_right (hG out hout) _) _
        · rw [(prEvent_eq_zero_of_not_mem_support _) hout, zero_mul, zero_mul]
    _ = (∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] * weight tg initial out.2) * K := by
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun out => by ring
    _ ≤ _ := mul_le_mul_left (interp_weight_leW tg initial model computation budget state) _

/-! ### Weighted payments -/

/-- A digest query pays the current survival weight. -/
noncomputable def wpays (state : DebtState D R ι) : (SourceCostSpec D R ι).Domain → ℝ≥0∞
  | .inl (.inr (.inl bytes)) => if tg.digest bytes then weight tg initial state else 0
  | _ => 0

/-! ### Weighted saturation -/

section SatW

variable (hcompat : Compatible tg model) (htrunc : UniformTruncation (R := R) tg)
include hcompat htrunc

theorem step_goodW (total : ℕ) (htotal : (total : ℝ) + 1 < spaceReal) (payment : ℝ≥0∞)
    (hpayment : ∀ probes remaining, probes + remaining + 1 ≤ total →
      payment ≤ budget probes remaining - budget probes (remaining + 1))
    (input : (SourceCostSpec D R ι).Domain) (state : DebtState D R ι) (probes remaining : ℕ)
    (hinv : Inv tg initial state probes) (hcost : sourceCost input ≤ remaining) (hsum : probes + remaining ≤ total) :
    ∃ probes', probes' + (remaining - sourceCost input) ≤ total ∧
      (∀ result ∈ support (costStep model input state), Inv tg initial result.2 probes') ∧
      budget probes remaining * weight tg initial state + payment * wpays tg initial state input ≤
        budget probes' (remaining - sourceCost input) * meanWeight tg initial (costStep model input state) := by
  have hreal : (probes + remaining : ℝ) + 1 < spaceReal := by
    have h : ((probes + remaining : ℕ) : ℝ) ≤ total := by exact_mod_cast hsum
    push_cast at h
    linarith
  cases input with
  | inr amount =>
      refine ⟨probes, by simp only [sourceCost]; omega, ?_, ?_⟩
      · intro result hresult
        change result ∈ support (pure ((), state) : ProbComp _) at hresult
        rw [support_pure, Set.mem_singleton_iff] at hresult
        subst hresult
        exact hinv
      · change _ + payment * 0 ≤ _ * meanWeight tg initial (pure ((), state) : ProbComp _)
        rw [meanWeight, OracleComp.tsum_prEvent_pure_mul, mul_zero, add_zero]
        gcongr
        exact budget_le_of_le probes _ _ (Nat.sub_le _ _) (by linarith)
  | inl input =>
      cases input with
      | inl draw =>
          refine ⟨probes, by simp only [sourceCost]; omega, ?_, ?_⟩
          · intro result hresult
            rw [costStep_inl, lazyStep_draw, support_map] at hresult
            obtain ⟨value, _, rfl⟩ := hresult
            exact hinv
          · change _ + payment * 0 ≤ _
            rw [costStep_inl, lazyStep_draw, meanWeight, OracleComp.tsum_prEvent_map_mul]
            dsimp only
            rw [ENNReal.tsum_mul_right, OracleComp.tsum_prEvent_eq_one _, one_mul,
              mul_zero, add_zero]
            simp only [sourceCost, Nat.sub_zero, le_refl]
      | inr input =>
          cases input with
          | inr coordinate =>
              refine ⟨probes, by simp only [sourceCost]; omega, ?_, ?_⟩
              · intro result hresult
                rw [costStep_inl, lazyStep_reveal] at hresult
                rw [sampleCoordinate_expose coordinate state result hresult]
                exact hinv.expose tg initial _ _
              · change _ + payment * 0 ≤ _
                rw [costStep_inl, lazyStep_reveal, meanWeight_sample tg initial coordinate state (hinv.finite _),
                  mul_zero, add_zero]
                simp only [sourceCost, Nat.sub_zero, le_refl]
          | inl bytes =>
              have hone : sourceCost (D := D) (R := R) (ι := ι) (.inl (.inr (.inl bytes))) = 1 := rfl
              rw [hone] at hcost ⊢
              obtain ⟨rest, rfl⟩ : ∃ rest, remaining = rest + 1 := ⟨remaining - 1, by omega⟩
              simp only [Nat.add_sub_cancel]
              have hpays : wpays tg initial state (.inl (.inr (.inl bytes))) =
                  if tg.digest bytes then weight tg initial state else 0 := rfl
              rw [hpays]
              have hbudget : (probes + rest + 1 : ℝ) < spaceReal := by push_cast at hreal; linarith
              by_cases hdigest : tg.digest bytes
              · have hp := hcompat.digestPlain bytes hdigest
                have hk := hcompat.digestKind bytes hdigest
                refine ⟨probes, by omega, ?_, ?_⟩
                · intro result hresult
                  rw [costStep_inl, lazyStep_plain model bytes state hp] at hresult
                  exact inv_readOutside_none tg initial bytes state probes hinv hk result hresult
                · rw [costStep_inl, lazyStep_plain model bytes state hp,
                    meanWeight_readOutside_none tg initial bytes state hk hinv.prepared, ite_eq_left hdigest]
                  calc budget probes (rest + 1) * weight tg initial state + payment * weight tg initial state
                      ≤ budget probes (rest + 1) * weight tg initial state +
                          (budget probes rest - budget probes (rest + 1)) * weight tg initial state :=
                        add_le_add le_rfl (mul_le_mul_left (hpayment probes rest (by omega)) _)
                    _ = budget probes rest * weight tg initial state := by
                        rw [← add_mul, add_tsub_cancel_of_le (budget_succ_le probes rest (by linarith))]
              · rw [ite_eq_right hdigest, mul_zero, add_zero]
                cases hp : model.parse bytes with
                | none =>
                    rcases unparsedStep_cases model bytes state.known state with hstep | ⟨answer, hstep⟩
                    · refine ⟨probes + 1, by omega, ?_, ?_⟩
                      · intro result hresult
                        rw [costStep_inl, lazyStep_unparsed model bytes state hp, hstep] at hresult
                        exact inv_readOutside tg initial bytes state probes hinv result hresult
                      · rw [costStep_inl, lazyStep_unparsed model bytes state hp, hstep]
                        exact readOutside_step tg initial htrunc bytes state probes rest hinv hbudget
                    · refine ⟨probes, by omega, ?_, ?_⟩
                      · intro result hresult
                        rw [costStep_inl, lazyStep_unparsed model bytes state hp, hstep, support_pure,
                          Set.mem_singleton_iff] at hresult
                        rw [hresult]
                        exact hinv
                      · rw [costStep_inl, lazyStep_unparsed model bytes state hp, hstep, meanWeight,
                          OracleComp.tsum_prEvent_pure_mul]
                        gcongr
                        exact budget_succ_le probes rest (by linarith)
                | some query =>
                    cases hk : state.known (model.incoming query.1) with
                    | none =>
                        refine ⟨probes + 1, by omega, ?_, ?_⟩
                        · intro result hresult
                          rw [costStep_inl, lazyStep_guess model bytes state query hp hk] at hresult
                          exact inv_guess tg initial bytes state _ probes hinv (hcompat.row bytes query hp)
                            result hresult
                        · rw [costStep_inl, lazyStep_guess model bytes state query hp hk]
                          refine probe_inequality probes rest _ _ hbudget ?_
                          have hprobes : (probes : ℝ) < spaceReal := by
                            linarith [(Nat.cast_nonneg rest : (0 : ℝ) ≤ rest)]
                          have hrecord := weight_record tg initial state (model.incoming query.1, query.2) hk
                            (hinv.finite _) probes (hinv.bound _) hprobes
                          have hfinite : ∀ coordinate,
                              (debts tg initial (state.record (model.incoming query.1, query.2)) coordinate).Finite :=
                            fun coordinate => debts_finiteW tg initial _ coordinate
                          have hmean := weight_readOutside_mean tg initial htrunc bytes
                            (state.record (model.incoming query.1, query.2)) hinv.prepared hfinite
                          calc probeFactor probes ^ 2 * weight tg initial state
                              = probeFactor probes * (probeFactor probes * weight tg initial state) := by ring
                            _ ≤ (1 - 1 / space) *
                                weight tg initial (state.record (model.incoming query.1, query.2)) := by
                                gcongr
                                exact HiddenDebt.probeFactor_le_fresh probes hprobes
                            _ ≤ _ := hmean
                    | some canonical =>
                        by_cases heq : query.2 = canonical
                        · refine ⟨probes, by omega, ?_, ?_⟩
                          · intro result hresult
                            rw [costStep_inl, lazyStep_canonical model bytes state query hp canonical hk heq,
                              support_map] at hresult
                            obtain ⟨sample, hsample, rfl⟩ := hresult
                            rw [sampleCoordinate_expose _ state sample hsample]
                            exact hinv.expose tg initial _ _
                          · rw [costStep_inl, lazyStep_canonical model bytes state query hp canonical hk heq,
                              meanWeight_map, meanWeight_sample tg initial _ state (hinv.finite _)]
                            gcongr
                            exact budget_succ_le probes rest (by linarith)
                        · refine ⟨probes + 1, by omega, ?_, ?_⟩
                          · intro result hresult
                            rw [costStep_inl, lazyStep_other model bytes state query hp canonical hk heq] at hresult
                            exact inv_readOutside tg initial bytes state probes hinv result hresult
                          · rw [costStep_inl, lazyStep_other model bytes state query hp canonical hk heq]
                            exact readOutside_step tg initial htrunc bytes state probes rest hinv hbudget

end SatW

/-- The weighted baseline payment per digest query for a total budget `q`: `(2 (N - q) + 1) / N^2`,
about `2^-143 (1 - q / N)`, with `N = 2^digestBits`. -/
noncomputable def baselineW (total : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 * (spaceReal - total) + 1) / spaceReal ^ 2)

theorem baselineW_ne_top (total : ℕ) : baselineW total ≠ ⊤ := ENNReal.ofReal_ne_top

theorem baselineW_payment (total : ℕ) (htotal : (total : ℝ) ≤ spaceReal) :
    ∀ probes remaining, probes + remaining + 1 ≤ total →
      baselineW total ≤ budget probes remaining - budget probes (remaining + 1) := by
  intro probes remaining hle
  have hN := spaceReal_pos
  have hreal : (probes : ℝ) + remaining + 1 ≤ total := by exact_mod_cast hle
  have hp : (0 : ℝ) ≤ probes := Nat.cast_nonneg _
  have hr : (0 : ℝ) ≤ remaining := Nat.cast_nonneg _
  have hden : 0 < spaceReal - probes := by linarith
  unfold baselineW
  rw [budget, budget, ← ENNReal.ofReal_sub _ (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hdiff : ((spaceReal - probes - remaining) / (spaceReal - probes)) ^ 2 -
      ((spaceReal - probes - (remaining + 1 : ℕ)) / (spaceReal - probes)) ^ 2 =
      (2 * (spaceReal - probes - remaining) - 1) / (spaceReal - probes) ^ 2 := by
    push_cast
    field_simp
    ring
  rw [hdiff]
  have hnum : 2 * (spaceReal - total) + 1 ≤ 2 * (spaceReal - probes - remaining) - 1 := by linarith
  have hnum0 : 0 ≤ 2 * (spaceReal - total) + 1 := by linarith
  have hsq : (spaceReal - probes) ^ 2 ≤ spaceReal ^ 2 := by
    have : spaceReal - probes ≤ spaceReal := by linarith
    nlinarith
  calc (2 * (spaceReal - total) + 1) / spaceReal ^ 2 ≤ (2 * (spaceReal - total) + 1) / (spaceReal - probes) ^ 2 :=
        div_le_div_of_nonneg_left hnum0 (pow_pos hden 2) hsq
    _ ≤ _ := div_le_div_of_nonneg_right hnum (by positivity)

end leanSphincs.Security.HiddenDebt

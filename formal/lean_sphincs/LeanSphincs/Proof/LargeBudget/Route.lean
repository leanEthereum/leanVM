module

public import LeanSphincs.Proof.LargeBudget.WeightedPotential
public import LeanSphincs.Proof.LazyRun.RouteStart
public import LeanSphincs.Proof.CoverPotential.StartValue
public import LeanSphincs.Proof.Reduction.SeedElimination
public import LeanSphincs.Proof.CoverPotential.FairCoin
public import LeanSphincs.Proof.Classification.Targeting
public import LeanSphincs.Proof.Checkers.Levels
public import LeanSphincs.Proof.LazyRun.PreparedRun

@[expose] public section

/-! Parts of the large-budget route with the weighted baseline. The saturation pays each digest query the
baseline times the current survival weight, and the one-coin FORS potential is weighted by the same weight, so
the baseline is the budget decrement `(2 (N - q) + 1) / N^2`, `N = 2^digestBits` (`baselineW_eq_betaWQD`). The
chance of a hit or a cover is at most one minus the final weight plus the weighted final value
(`hit_or_cover_le`), and the negligible terms fit in the slack (`large_slack_le`). The route is in `Proof/Own/RouteLarge.lean`. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenReveal leanSphincs.Base.Domination

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable


theorem baselineW_eq_betaWQD (q : ℕ) :
    HiddenDebt.baselineW q = ENNReal.ofReal (betaWQD digestBits q : ℝ) := by
  unfold HiddenDebt.baselineW HiddenDebt.spaceReal betaWQD
  congr 1
  push_cast
  ring

theorem baselineW_geD (q qb : ℕ) (hq : q ≤ qb) :
    ENNReal.ofReal (betaWQD digestBits qb : ℝ) ≤ HiddenDebt.baselineW q := by
  rw [baselineW_eq_betaWQD]
  apply ENNReal.ofReal_le_ofReal
  unfold betaWQD
  push_cast
  have h : (q : ℝ) ≤ qb := by exact_mod_cast hq
  have h2 : (0 : ℝ) < 2 ^ (2 * digestBits) := by positivity
  rw [div_le_div_iff_of_pos_right h2]
  linarith

section RestW

variable (parameter : PublicParameter) (data : PublicData) (wbar : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))
  {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput) (model : HiddenRows.Model HashInput HashOutput A Coordinate)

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

open HiddenBridge Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize

/-- The targeting facts at every prepared sample of a parameter set. -/
def TargetingAll : Prop :=
  ∀ keyOutput fixed highs remaining prepared,
    prepared ∈ support (preparation keyOutput fixed highs remaining) →
    TargetingFor keyOutput fixed highs remaining prepared

theorem targetingAll : TargetingAll := by
  intro keyOutput fixed highs remaining prepared hprepared
  obtain ⟨tg, htrunc, hcompat, hmsg, hhit⟩ :=
    exists_targeting keyOutput fixed highs remaining prepared hprepared
  exact ⟨tg, hcompat, uniformTruncation_of_trunc tg htrunc, hmsg, hhit⟩

attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

/-- The guesses of the seed and of `SK.prf`, `2 q / 2^256`, are at most `q 2^-(G + 1)` for `G ≤ 254`. -/
theorem seedTerm_le (q G : ℕ) (hG : G ≤ 254) :
    2 * ((q : ℝ≥0∞) / 2 ^ 256) ≤ (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (G + 1) := by
  rw [div_two_pow, mul_left_comm]
  refine mul_le_mul' le_rfl ?_
  rw [show (256 : ℕ) = 255 + 1 by norm_num, two_mul_inv_pow_succ]
  exact pow_le_pow_of_le_one bot_le (by norm_num) (by omega)

/-- The negligible terms of a large route fit in the slack `(q + N) 2^-G`, `G ≤ 254`: the failing
searches, the guesses of the seed and of `SK.prf`, and a cap term `L ≤ 2^-(G + 1)`. -/
theorem large_slack_le (q' q G : ℕ) (hG : G ≤ 254) (hq : q' + 1 ≤ q) (L : ℝ≥0∞)
    (hL : L ≤ (2 : ℝ≥0∞)⁻¹ ^ (G + 1)) :
    ((q' : ℝ≥0∞) + signatureLimit) * expectedFail + 2 * ((q : ℝ≥0∞) / 2 ^ 256) + L ≤
      ((q + signatureLimit : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ G := by
  have hE := expectedFail_le_pow (G + 1) (by omega)
  have hnat : ((q' : ℝ≥0∞) + signatureLimit) + (q : ℝ≥0∞) + 1 ≤ 2 * ((q + signatureLimit : ℕ) : ℝ≥0∞) := by
    have h : (q' + signatureLimit) + q + 1 ≤ 2 * (q + signatureLimit) := by omega
    have h' : (((q' + signatureLimit) + q + 1 : ℕ) : ℝ≥0∞) ≤ ((2 * (q + signatureLimit) : ℕ) : ℝ≥0∞) := by
      exact_mod_cast h
    push_cast at h' ⊢
    exact h'
  calc _ ≤ ((q' : ℝ≥0∞) + signatureLimit) * (2 : ℝ≥0∞)⁻¹ ^ (G + 1) +
        (q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (G + 1) + 1 * (2 : ℝ≥0∞)⁻¹ ^ (G + 1) :=
        add_le_add (add_le_add (mul_le_mul' le_rfl hE) (seedTerm_le q G hG)) (by rw [one_mul]; exact hL)
    _ = (((q' : ℝ≥0∞) + signatureLimit) + (q : ℝ≥0∞) + 1) * (2 : ℝ≥0∞)⁻¹ ^ (G + 1) := by ring
    _ ≤ (2 * ((q + signatureLimit : ℕ) : ℝ≥0∞)) * (2 : ℝ≥0∞)⁻¹ ^ (G + 1) := mul_le_mul' hnat le_rfl
    _ = _ := by rw [mul_comm (2 : ℝ≥0∞), mul_assoc, two_mul_inv_pow_succ]

end ChainW

end leanSphincs.Security.ForsPotential

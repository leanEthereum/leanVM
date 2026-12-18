/-
  LeanVM.Protocol.ToVCVio.Rom.CostPotential

  A potential bound for lazily sampled random oracles that is paid by a cost on states instead of
  the query budget: the expected potential rises by at most the expected cost. Candidate for VCVio.
-/

module

public import LeanVM.Protocol.ToVCVio.Rom.LoggedOracle
import ToCslib.Probability.UniformOn

/-!
# Potentials paid by a cost on states

`LeanVM.Protocol.ToVCVio.Rom.Potential` bounds the expected potential of the final state of a run
against a lazy random oracle by `Φ s₀ + Q · δ`: every query of the budget pays `δ`, whatever it
asks. Here a fresh query pays what it adds to a *cost* `c` on states, so a run pays only for the
queries of the kind the cost counts. The hypothesis is local (`LazyCostStep lookup record Φ c`):
from every state `s` and every point `t` that `s` does not answer,

  `(∑ u, Φ (record s t u)) / |R t| + c s ≤ Φ s + (∑ u, c (record s t u)) / |R t|`,

that is, the potential less the cost does not rise in expectation. The conclusion is global and
has no query bound (`lintegral_run_add_le_of_costStep`): after a run from `s₀`,

  `E[g] + c s₀ ≤ Φ s₀ + E[h]`

for every payoff `g` and every `h` with `g + c ≤ Φ + h` on the reachable outcomes. With `h` the
cost of the final state, an event that forces `1 ≤ Φ` has probability at most
`Φ s₀ + E[c (final state)] - c s₀` (`prEvent_run_add_le_of_costStep`); `h` is free so that the
bound composes over the stages of an experiment, the second stage's bound being the first stage's
leaf condition.

For the logged oracle (`Rom.loggedRO`) the step condition is one oracle at a time
(`LogCostStep`, `logCostStep_lazy`). Its instance for an event of fresh entries: `BadAt bad ℓ`
says some entry of the log is bad for the entries before it, and `countL P ℓ` counts the left
entries whose input satisfies `P`. If only an answer to an input of `P` can be bad, at most a `δ`
fraction of the answers to a fresh one are, and no right entry is, the indicator of `BadAt bad` is
paid by `δ · countL P` (`logCostStep_badAt`). Paid by the budget, it rises by at most `δ` at every
fresh query (`logFreshStepBound_badAt`).
-/

namespace LeanVM.Protocol

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Rom

section Lazy

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}
  [∀ t, SampleableType (spec.Range t)] [∀ t, Fintype (spec.Range t)]
  {σ : Type} {lookup : σ → (t : spec.Domain) → Option (spec.Range t)}
  {record : σ → (t : spec.Domain) → spec.Range t → σ}

/-- `Φ` rises by at most what `c` rises by, in expectation, at every fresh query: from every
state `s` and point `t` with `lookup s t = none`, the average of `Φ` over the states that record a
uniform answer at `t`, with `c s`, is at most `Φ s` with the average of `c` over those states. -/
def LazyCostStep (lookup : σ → (t : spec.Domain) → Option (spec.Range t))
    (record : σ → (t : spec.Domain) → spec.Range t → σ) (Φ c : σ → ℝ≥0∞) : Prop :=
  ∀ (s : σ) (t : spec.Domain), lookup s t = none →
    (∑ u, Φ (record s t u)) / Fintype.card (spec.Range t) + c s ≤
      Φ s + (∑ u, c (record s t u)) / Fintype.card (spec.Range t)

/-- **The potential bound paid by a cost.** If `Φ` rises by at most what the finite cost `c`
rises by at every fresh query, a computation run against a lazy sampler from `s₀` has
`E[g] + c s₀ ≤ Φ s₀ + E[h]` for every payoff `g` and every `h` with `g + c ≤ Φ + h` at the final
state of every reachable outcome. -/
theorem lintegral_run_add_le_of_costStep {impl : QueryImpl spec (StateT σ ProbComp)}
    (himpl : IsLazySampler lookup record impl) {α : Type}
    [MeasurableSpace (α × σ)] [DiscreteMeasurableSpace (α × σ)]
    {Φ c : σ → ℝ≥0∞} (hc : ∀ s, c s ≠ ⊤) (hΦ : LazyCostStep lookup record Φ c)
    (oa : OracleComp spec α) (s₀ : σ) (g h : α × σ → ℝ≥0∞)
    (hg : ∀ z ∈ support ((simulateQ impl oa).run s₀), g z + c z.2 ≤ Φ z.2 + h z) :
    ∫⁻ z, g z ∂𝒟[(simulateQ impl oa).run s₀] + c s₀ ≤
      Φ s₀ + ∫⁻ z, h z ∂𝒟[(simulateQ impl oa).run s₀] := by
  induction oa using OracleComp.inductionOn generalizing s₀ with
  | pure x =>
    rw [simulateQ_pure, StateT.run_pure] at hg ⊢
    rw [evalDist_pure, lintegral_dirac, lintegral_dirac]
    exact hg _ (by simp)
  | query_bind t mx ih =>
    rw [simulateQ_query_bind, StateT.run_bind] at hg ⊢
    simp only [OracleQuery.input_query, monadLift_self] at hg ⊢
    change ∫⁻ z, g z ∂𝒟[(impl t).run s₀ >>= fun p ↦ (simulateQ impl (mx p.1)).run p.2] + c s₀ ≤
      Φ s₀ + ∫⁻ z, h z ∂𝒟[(impl t).run s₀ >>= fun p ↦ (simulateQ impl (mx p.1)).run p.2]
    change ∀ z ∈ support ((impl t).run s₀ >>= fun p ↦ (simulateQ impl (mx p.1)).run p.2), _
      at hg
    rw [himpl t s₀] at hg ⊢
    rcases hs : lookup s₀ t with _ | u
    · simp only [hs, bind_assoc, pure_bind] at hg ⊢
      let _ : MeasurableSpace (spec.Range t) := ⊤
      have hcard : (Fintype.card (spec.Range t) : ℝ≥0∞) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      rw [lintegral_evalDist_bind_of_discrete _ _ (g := g) Measurable.of_discrete,
        lintegral_evalDist_bind_of_discrete _ _ (g := h) Measurable.of_discrete,
        SampleableType.evalDist_uniformSample, ProbabilityTheory.lintegral_uniformOn_univ,
        ProbabilityTheory.lintegral_uniformOn_univ]
      set G : spec.Range t → ℝ≥0∞ := fun u ↦
        ∫⁻ z, g z ∂𝒟[(simulateQ impl (mx u)).run (record s₀ t u)]
      set H : spec.Range t → ℝ≥0∞ := fun u ↦
        ∫⁻ z, h z ∂𝒟[(simulateQ impl (mx u)).run (record s₀ t u)]
      have hu : ∀ u, G u + c (record s₀ t u) ≤ Φ (record s₀ t u) + H u := fun u ↦
        ih u _ fun z hz ↦ hg z
          ((mem_support_bind_iff _ _ _).mpr ⟨u, mem_support_uniformSample _, hz⟩)
      have havg : (∑ u, G u) / Fintype.card (spec.Range t) +
          (∑ u, c (record s₀ t u)) / Fintype.card (spec.Range t) ≤
          (∑ u, Φ (record s₀ t u)) / Fintype.card (spec.Range t) +
            (∑ u, H u) / Fintype.card (spec.Range t) := by
        rw [← ENNReal.add_div, ← ENNReal.add_div, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib]
        exact ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ ↦ hu u) _
      have hfin : (∑ u, c (record s₀ t u)) / Fintype.card (spec.Range t) ≠ ⊤ :=
        ENNReal.div_ne_top (ENNReal.sum_ne_top.mpr fun u _ ↦ hc _) hcard
      rw [← ENNReal.add_le_add_iff_right hfin]
      calc (∑ u, G u) / Fintype.card (spec.Range t) + c s₀ +
            (∑ u, c (record s₀ t u)) / Fintype.card (spec.Range t)
          = (∑ u, G u) / Fintype.card (spec.Range t) +
            (∑ u, c (record s₀ t u)) / Fintype.card (spec.Range t) + c s₀ := by
            rw [add_right_comm]
        _ ≤ (∑ u, Φ (record s₀ t u)) / Fintype.card (spec.Range t) +
            (∑ u, H u) / Fintype.card (spec.Range t) + c s₀ := by gcongr ?_ + _
        _ = (∑ u, Φ (record s₀ t u)) / Fintype.card (spec.Range t) + c s₀ +
            (∑ u, H u) / Fintype.card (spec.Range t) := by rw [add_right_comm]
        _ ≤ Φ s₀ + (∑ u, c (record s₀ t u)) / Fintype.card (spec.Range t) +
            (∑ u, H u) / Fintype.card (spec.Range t) := by
            gcongr ?_ + _
            exact hΦ s₀ t hs
        _ = Φ s₀ + (∑ u, H u) / Fintype.card (spec.Range t) +
            (∑ u, c (record s₀ t u)) / Fintype.card (spec.Range t) := by rw [add_right_comm]
    · simp only [hs, pure_bind] at hg ⊢
      exact ih u s₀ hg

/-- **Markov at one, paid by a cost.** If `Φ` rises by at most what the finite cost `c` rises by
at every fresh query, an event on reachable outcomes that forces `1 ≤ Φ` of the final state has
probability at most `Φ s₀` and the expected cost of the final state, less the cost of `s₀`. -/
theorem prEvent_run_add_le_of_costStep {impl : QueryImpl spec (StateT σ ProbComp)}
    (himpl : IsLazySampler lookup record impl) {α : Type}
    [MeasurableSpace (α × σ)] [DiscreteMeasurableSpace (α × σ)]
    {Φ c : σ → ℝ≥0∞} (hc : ∀ s, c s ≠ ⊤) (hΦ : LazyCostStep lookup record Φ c)
    (oa : OracleComp spec α) (s₀ : σ) (ev : α → σ → Prop)
    (hev : ∀ z ∈ support ((simulateQ impl oa).run s₀), ev z.1 z.2 → 1 ≤ Φ z.2) :
    Pr{let z ← (simulateQ impl oa).run s₀}[ev z.1 z.2] + c s₀ ≤
      Φ s₀ + ∫⁻ z, c z.2 ∂𝒟[(simulateQ impl oa).run s₀] := by
  classical
  rw [prEvent_eq_evalDist_of_discrete _ (fun z : α × σ ↦ ev z.1 z.2),
    ← lintegral_indicator_one MeasurableSet.of_discrete]
  refine lintegral_run_add_le_of_costStep himpl hc hΦ oa s₀ _ (fun z ↦ c z.2) fun z hz ↦ ?_
  gcongr
  by_cases hz' : ev z.1 z.2
  · simpa [Set.indicator_of_mem (show z ∈ {z : α × σ | ev z.1 z.2} from hz')]
      using hev z hz hz'
  · simp [Set.indicator_of_notMem (show z ∉ {z : α × σ | ev z.1 z.2} from hz')]

end Lazy

/-! ## The logged oracle -/

section Logged

variable {D₁ R₁ D₂ R₂ : Type} [DecidableEq D₁] [DecidableEq D₂] [Fintype R₁] [Fintype R₂]

/-- The cost step condition on logs, one oracle at a time: a fresh query to either oracle raises
`Φ` by at most what it raises `c` by, in expectation. -/
def LogCostStep (Φ c : List (LogEntry D₁ R₁ D₂ R₂) → ℝ≥0∞) : Prop :=
  (∀ (ℓ : List (LogEntry D₁ R₁ D₂ R₂)) (x : D₁), lookL ℓ x = none →
    (∑ u : R₁, Φ (ℓ ++ [.inl (x, u)])) / Fintype.card R₁ + c ℓ ≤
      Φ ℓ + (∑ u : R₁, c (ℓ ++ [.inl (x, u)])) / Fintype.card R₁) ∧
  (∀ (ℓ : List (LogEntry D₁ R₁ D₂ R₂)) (s : D₂), lookR ℓ s = none →
    (∑ u : R₂, Φ (ℓ ++ [.inr (s, u)])) / Fintype.card R₂ + c ℓ ≤
      Φ ℓ + (∑ u : R₂, c (ℓ ++ [.inr (s, u)])) / Fintype.card R₂)

theorem logCostStep_lazy {Φ c : List (LogEntry D₁ R₁ D₂ R₂) → ℝ≥0∞} (h : LogCostStep Φ c) :
    LazyCostStep (spec := Spec₂ D₁ R₁ D₂ R₂) logLookup logRecord Φ c := by
  intro ℓ t ht
  rcases t with x | s
  · exact h.1 ℓ x ht
  · exact h.2 ℓ s ht

variable [SampleableType R₁] [SampleableType R₂]

/-- **The potential bound paid by a cost, for `loggedRO`.** -/
theorem lintegral_run_loggedRO_add_le_of_costStep {α : Type}
    [MeasurableSpace (α × List (LogEntry D₁ R₁ D₂ R₂))]
    [DiscreteMeasurableSpace (α × List (LogEntry D₁ R₁ D₂ R₂))]
    {Φ c : List (LogEntry D₁ R₁ D₂ R₂) → ℝ≥0∞} (hc : ∀ ℓ, c ℓ ≠ ⊤) (hΦ : LogCostStep Φ c)
    (oa : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α) (ℓ₀ : List (LogEntry D₁ R₁ D₂ R₂))
    (g h : α × List (LogEntry D₁ R₁ D₂ R₂) → ℝ≥0∞)
    (hg : ∀ z ∈ support ((simulateQ loggedRO oa).run ℓ₀), g z + c z.2 ≤ Φ z.2 + h z) :
    ∫⁻ z, g z ∂𝒟[(simulateQ loggedRO oa).run ℓ₀] + c ℓ₀ ≤
      Φ ℓ₀ + ∫⁻ z, h z ∂𝒟[(simulateQ loggedRO oa).run ℓ₀] :=
  lintegral_run_add_le_of_costStep loggedRO_isLazySampler hc (logCostStep_lazy hΦ) oa ℓ₀ g h hg

end Logged

/-! ## Events of fresh entries -/

section BadAt

variable {D₁ R₁ D₂ R₂ : Type}

/-- **Some entry of the log is bad** for the entries before it. -/
def BadAt (bad : List (LogEntry D₁ R₁ D₂ R₂) → LogEntry D₁ R₁ D₂ R₂ → Prop)
    (ℓ : List (LogEntry D₁ R₁ D₂ R₂)) : Prop :=
  ∃ (j : ℕ) (hj : j < ℓ.length), bad (ℓ.take j) ℓ[j]

variable {bad : List (LogEntry D₁ R₁ D₂ R₂) → LogEntry D₁ R₁ D₂ R₂ → Prop}

theorem not_badAt_nil : ¬ BadAt bad [] := fun ⟨_, hj, _⟩ ↦ by simp at hj

/-- A log with one more entry has a bad entry if the log has one or the new entry is bad. -/
theorem badAt_append {ℓ : List (LogEntry D₁ R₁ D₂ R₂)} {e : LogEntry D₁ R₁ D₂ R₂} :
    BadAt bad (ℓ ++ [e]) ↔ BadAt bad ℓ ∨ bad ℓ e := by
  constructor
  · rintro ⟨j, hj, hb⟩
    rcases Nat.lt_or_ge j ℓ.length with hjl | hjl
    · left
      refine ⟨j, hjl, ?_⟩
      rwa [List.take_append_of_le_length hjl.le, List.getElem_append_left hjl] at hb
    · right
      have hje : j = ℓ.length := by simp at hj; omega
      subst hje
      simpa using hb
  · rintro (⟨j, hj, hb⟩ | hb)
    · refine ⟨j, by simp; omega, ?_⟩
      rwa [List.take_append_of_le_length hj.le, List.getElem_append_left hj]
    · exact ⟨ℓ.length, by simp, by simpa using hb⟩

/-- **The number of left entries of a log whose input satisfies `P`.** -/
def countL (P : D₁ → Prop) [DecidablePred P] (ℓ : List (LogEntry D₁ R₁ D₂ R₂)) : ℕ :=
  (leftOf ℓ).countP fun e ↦ P e.1

section Count

variable (P : D₁ → Prop) [DecidablePred P]

@[simp] theorem countL_nil : countL P ([] : List (LogEntry D₁ R₁ D₂ R₂)) = 0 := rfl

theorem countL_append_inl (ℓ : List (LogEntry D₁ R₁ D₂ R₂)) (x : D₁) (u : R₁) :
    countL P (ℓ ++ [.inl (x, u)]) = countL P ℓ + if P x then 1 else 0 := by
  simp [countL, List.countP_append, List.countP_cons]

theorem countL_append_inr (ℓ : List (LogEntry D₁ R₁ D₂ R₂)) (e : D₂ × R₂) :
    countL P (ℓ ++ [.inr e]) = countL P ℓ := by
  simp [countL]

end Count

variable [Fintype R₁] [Fintype R₂] [Nonempty R₁] [Nonempty R₂]

/-- The average of a constant over a finite nonempty type. -/
private theorem sum_const_div_card (R : Type) [Fintype R] [Nonempty R] (a : ℝ≥0∞) :
    (∑ _u : R, a) / Fintype.card R = a := by
  have hcard : (Fintype.card R : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
    ENNReal.mul_div_cancel_right hcard (ENNReal.natCast_ne_top _)]

omit [Fintype R₂] [Nonempty R₂] in
open Classical in
/-- **One more left entry**: the average, over its answer, of the indicator that the log has a
bad entry is at most that indicator before it and the fraction of the answers that are bad. -/
theorem avg_badAt_le (bad : List (LogEntry D₁ R₁ D₂ R₂) → LogEntry D₁ R₁ D₂ R₂ → Prop)
    (ℓ : List (LogEntry D₁ R₁ D₂ R₂)) (x : D₁) :
    (∑ u : R₁, if BadAt bad (ℓ ++ [.inl (x, u)]) then (1 : ℝ≥0∞) else 0) / Fintype.card R₁ ≤
      (if BadAt bad ℓ then 1 else 0) +
        ((Finset.univ.filter fun u : R₁ ↦ bad ℓ (.inl (x, u))).card : ℝ≥0∞) / Fintype.card R₁ := by
  have hle : ∀ u : R₁, (if BadAt bad (ℓ ++ [.inl (x, u)]) then (1 : ℝ≥0∞) else 0) ≤
      (if BadAt bad ℓ then 1 else 0) + if bad ℓ (.inl (x, u)) then 1 else 0 := by
    intro u
    by_cases h : BadAt bad (ℓ ++ [.inl (x, u)])
    · rw [ite_eq_left h]
      rcases badAt_append.mp h with h' | h'
      · rw [ite_eq_left h']
        exact le_self_add
      · rw [ite_eq_left h']
        exact le_add_self
    · rw [ite_eq_right h]
      exact zero_le
  refine (ENNReal.div_le_div_right (Finset.sum_le_sum fun u _ ↦ hle u) _).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ENNReal.add_div, sum_const_div_card, Finset.sum_boole]

variable [DecidableEq D₁] [DecidableEq D₂]

open Classical in
/-- **An event of fresh entries, paid by the entries of one kind.** If only an answer to an input
of `P` can be bad, at most a `δ` fraction of the answers to a fresh input of `P` are, and no right
entry is, the indicator that the log has a bad entry is paid by `δ` for each left entry of `P`. -/
theorem logCostStep_badAt (bad : List (LogEntry D₁ R₁ D₂ R₂) → LogEntry D₁ R₁ D₂ R₂ → Prop)
    (P : D₁ → Prop) [DecidablePred P] (δ : ℝ≥0∞) (hF : ∀ ℓ e, ¬ bad ℓ (.inr e))
    (hP : ∀ ℓ x u, bad ℓ (.inl (x, u)) → P x)
    (hH : ∀ ℓ x, lookL ℓ x = none → P x →
      ((Finset.univ.filter fun u : R₁ ↦ bad ℓ (.inl (x, u))).card : ℝ≥0∞) / Fintype.card R₁ ≤ δ) :
    LogCostStep (fun ℓ ↦ if BadAt bad ℓ then 1 else 0) (fun ℓ ↦ δ * countL P ℓ) := by
  refine ⟨fun ℓ x hx ↦ ?_, fun ℓ s _ ↦ ?_⟩
  · simp only [countL_append_inl, sum_const_div_card]
    have hB : ((Finset.univ.filter fun u : R₁ ↦ bad ℓ (.inl (x, u))).card : ℝ≥0∞) /
        Fintype.card R₁ ≤ δ * ((if P x then 1 else 0 : ℕ) : ℝ≥0∞) := by
      by_cases hPx : P x
      · simpa [hPx] using hH ℓ x hx hPx
      · rw [Finset.filter_eq_empty_iff.mpr fun u _ hb ↦ hPx (hP ℓ x u hb)]
        simp
    calc (∑ u : R₁, if BadAt bad (ℓ ++ [.inl (x, u)]) then (1 : ℝ≥0∞) else 0) / Fintype.card R₁ +
          δ * countL P ℓ
        ≤ (if BadAt bad ℓ then 1 else 0) +
            ((Finset.univ.filter fun u : R₁ ↦ bad ℓ (.inl (x, u))).card : ℝ≥0∞) /
              Fintype.card R₁ + δ * countL P ℓ := by
          gcongr ?_ + _
          exact avg_badAt_le bad ℓ x
      _ ≤ (if BadAt bad ℓ then 1 else 0) + δ * ((if P x then 1 else 0 : ℕ) : ℝ≥0∞) +
            δ * countL P ℓ := by gcongr
      _ = (if BadAt bad ℓ then 1 else 0) +
            δ * ((countL P ℓ + if P x then 1 else 0 : ℕ) : ℝ≥0∞) := by
          push_cast
          ring
  · simp only [badAt_append, hF, or_false, countL_append_inr, sum_const_div_card]
    exact le_rfl

open Classical in
/-- **An event of fresh entries, paid by the budget.** If at most a `δ` fraction of the answers to
a fresh left query are bad and no right entry is, the indicator that the log has a bad entry rises
by at most `δ` in expectation at every fresh query. -/
theorem logFreshStepBound_badAt (bad : List (LogEntry D₁ R₁ D₂ R₂) → LogEntry D₁ R₁ D₂ R₂ → Prop)
    (δ : ℝ≥0∞) (hF : ∀ ℓ e, ¬ bad ℓ (.inr e))
    (hH : ∀ ℓ x, lookL ℓ x = none →
      ((Finset.univ.filter fun u : R₁ ↦ bad ℓ (.inl (x, u))).card : ℝ≥0∞) / Fintype.card R₁ ≤ δ) :
    LogFreshStepBound (fun ℓ ↦ if BadAt bad ℓ then 1 else 0) δ := by
  rw [logFreshStepBound_iff]
  refine ⟨fun ℓ x hx ↦ (avg_badAt_le bad ℓ x).trans ?_, fun ℓ s _ ↦ ?_⟩
  · gcongr
    exact hH ℓ x ((lookL_eq_none_iff ℓ x).mpr hx)
  · simp only [badAt_append, hF, or_false, sum_const_div_card]
    exact le_self_add

end BadAt

end Rom

end
end LeanVM.Protocol

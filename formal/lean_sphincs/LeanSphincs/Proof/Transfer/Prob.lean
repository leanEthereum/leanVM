module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad
public import LeanSphincs.Proof.Transfer.Defs
public import LeanSphincs.Proof.Transfer.Game2
public import LeanSphincs.Proof.Transfer.QueryCost

@[expose] public section

/-! # Game-playing lemmas for stateful simulations -/

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanSphincs.Transfer

open Model

variable {ι : Type} {spec : OracleSpec.{0, 0} ι} {σ α : Type}

section UntilBad

variable {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} [AnswerMeasure spec']

/-- Identical until bad: two simulations whose handlers agree on good-to-good steps and keep bad
states bad give every output event probabilities within the probability that the second ends bad. -/
theorem prEvent_run_le_add_bad
    (impl₁ impl₂ : QueryImpl spec (StateT σ (OracleComp spec'))) (bad : σ → Prop)
    (h_agree : ∀ t s, ¬bad s → ∀ q : spec.Range t × σ → Prop,
      Pr{let z ← (impl₁ t).run s}[q z ∧ ¬bad z.2] =
        Pr{let z ← (impl₂ t).run s}[q z ∧ ¬bad z.2])
    (h_mono₁ : ∀ t s, bad s → ∀ z ∈ support ((impl₁ t).run s), bad z.2)
    (h_mono₂ : ∀ t s, bad s → ∀ z ∈ support ((impl₂ t).run s), bad z.2)
    (oa : OracleComp spec α) (s₀ : σ) (p : α → Prop) :
    Pr{let z ← (simulateQ impl₁ oa).run s₀}[p z.1] ≤
      Pr{let z ← (simulateQ impl₂ oa).run s₀}[p z.1] +
        Pr{let z ← (simulateQ impl₂ oa).run s₀}[bad z.2] := by
  have hgood := ProgramLogic.Relational.prEvent_simulateQ_run_and_not_bad_eq impl₁ impl₂ bad
    h_agree h_mono₁ h_mono₂ oa s₀ (fun z ↦ p z.1)
  calc Pr{let z ← (simulateQ impl₁ oa).run s₀}[p z.1]
      ≤ Pr{let z ← (simulateQ impl₁ oa).run s₀}[bad z.2] +
          Pr{let z ← (simulateQ impl₁ oa).run s₀}[p z.1 ∧ ¬bad z.2] :=
        prEvent_le_prEvent_add_prEvent_and_not _ _ _
    _ = Pr{let z ← (simulateQ impl₂ oa).run s₀}[bad z.2] +
          Pr{let z ← (simulateQ impl₂ oa).run s₀}[p z.1 ∧ ¬bad z.2] := by
        rw [hgood, ProgramLogic.Relational.prEvent_simulateQ_run_bad_eq impl₁ impl₂ bad h_agree
          h_mono₁ h_mono₂ oa s₀]
    _ ≤ Pr{let z ← (simulateQ impl₂ oa).run s₀}[bad z.2] +
          Pr{let z ← (simulateQ impl₂ oa).run s₀}[p z.1] := by
        gcongr
        exact prEvent_mono _ _ _ fun z hz ↦ hz.1
    _ = _ := add_comm _ _

end UntilBad

section Projection

variable {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} [AnswerMeasure spec'] {σ₁ σ₂ : Type}

/-- If projecting the state of each `impl₁` step gives the `impl₂` step in distribution, on states
satisfying an invariant that `impl₁` keeps, the projected runs agree in distribution. -/
theorem map_run_simulateQ_evalDistEq_of_inv
    (impl₁ : QueryImpl spec (StateT σ₁ (OracleComp spec')))
    (impl₂ : QueryImpl spec (StateT σ₂ (OracleComp spec')))
    (inv : σ₁ → Prop) (proj : σ₁ → σ₂)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl₁ t).run s), inv z.2)
    (hproj : ∀ t s, inv s → Prod.map id proj <$> (impl₁ t).run s =ᵈ (impl₂ t).run (proj s))
    (oa : OracleComp spec α) (s : σ₁) (hs : inv s) :
    Prod.map id proj <$> (simulateQ impl₁ oa).run s =ᵈ (simulateQ impl₂ oa).run (proj s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
    calc ((impl₁ t).run s >>= fun z ↦ Prod.map id proj <$> (simulateQ impl₁ (k z.1)).run z.2)
        =ᵈ ((impl₁ t).run s >>= fun z ↦ (simulateQ impl₂ (k z.1)).run (proj z.2)) :=
          EvalDistEq.bind_congr_of_support _ fun z hz ↦ ih z.1 z.2 (hinv t s hs z hz)
      _ = ((Prod.map id proj <$> (impl₁ t).run s) >>= fun z ↦
            (simulateQ impl₂ (k z.1)).run z.2) := by
          rw [bind_map_left]; rfl
      _ =ᵈ ((impl₂ t).run (proj s) >>= fun z ↦ (simulateQ impl₂ (k z.1)).run z.2) :=
          EvalDistEq.bind_left (hproj t s hs) _

theorem run'_simulateQ_evalDistEq_of_inv
    (impl₁ : QueryImpl spec (StateT σ₁ (OracleComp spec')))
    (impl₂ : QueryImpl spec (StateT σ₂ (OracleComp spec')))
    (inv : σ₁ → Prop) (proj : σ₁ → σ₂)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl₁ t).run s), inv z.2)
    (hproj : ∀ t s, inv s → Prod.map id proj <$> (impl₁ t).run s =ᵈ (impl₂ t).run (proj s))
    (oa : OracleComp spec α) (s : σ₁) (hs : inv s) :
    (simulateQ impl₁ oa).run' s =ᵈ (simulateQ impl₂ oa).run' (proj s) := by
  have h := (map_run_simulateQ_evalDistEq_of_inv impl₁ impl₂ inv proj hinv hproj oa s hs).map
    Prod.fst
  simpa [StateT.run'_eq, Functor.map_map, Function.comp_def] using h

end Projection

section Size

variable {ι' : Type} {spec' : OracleSpec.{0, 0} ι'}

theorem size_le_of_mem_support_run
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (inv : σ → Prop)
    (w : ι → ℕ) (size : σ → ℕ)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), inv z.2)
    (hsize : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), size z.2 ≤ size s + w t)
    (oa : OracleComp spec α) (Q : ℕ) (hQ : QueryCostAtMost oa w Q) {s₀ : σ} (hs₀ : inv s₀) :
    ∀ z ∈ support ((simulateQ impl oa).run s₀), size z.2 ≤ size s₀ + Q := by
  induction oa using OracleComp.inductionOn generalizing Q s₀ with
  | pure a =>
    intro z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz; exact Nat.le_add_right _ _
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at hQ
    intro z hz
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨us, hus, hz⟩ := hz
    have h1 := hsize t s₀ hs₀ us hus
    have h2 := ih us.1 (Q - w t) (hQ.2 us.1) (hinv t s₀ hs₀ us hus) z hz
    omega

end Size

section Budget

variable {ι' : Type} {spec' : OracleSpec.{0, 0} ι'} [AnswerMeasure spec']

/-- The bad-event budget with two weights. If every step `t` from a good invariant state of size at
most `N - w₁ t` turns bad with probability at most `w₁ t · δ₁ + w₂ t · δ₂` and raises the size by
at most `w₁ t`, a computation of weights at most `Q₁` and `Q₂`, run from a state of size at most
`N - Q₁`, ends bad with probability at most `[bad s₀] + Q₁ · δ₁ + Q₂ · δ₂`. -/
theorem prEvent_run_bad_le₂
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (bad inv : σ → Prop)
    [DecidablePred bad] (w₁ w₂ : ι → ℕ) (size : σ → ℕ) (N : ℕ) (δ₁ δ₂ : ℝ≥0∞)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), inv z.2)
    (hsize : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), size z.2 ≤ size s + w₁ t)
    (hstep : ∀ t s, inv s → ¬bad s → size s + w₁ t ≤ N →
      Pr{let z ← (impl t).run s}[bad z.2] ≤ w₁ t * δ₁ + w₂ t * δ₂)
    (oa : OracleComp spec α) (Q₁ Q₂ : ℕ) (hQ₁ : QueryCostAtMost oa w₁ Q₁)
    (hQ₂ : QueryCostAtMost oa w₂ Q₂) (s₀ : σ) (hs₀ : inv s₀) (hN : size s₀ + Q₁ ≤ N) :
    Pr{let z ← (simulateQ impl oa).run s₀}[bad z.2] ≤
      (if bad s₀ then 1 else 0) + (Q₁ * δ₁ + Q₂ * δ₂) := by
  induction oa using OracleComp.inductionOn generalizing Q₁ Q₂ s₀ with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, prEvent_pure]
    split_ifs <;> simp
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at hQ₁ hQ₂
    obtain ⟨hwt₁, hk₁⟩ := hQ₁
    obtain ⟨hwt₂, hk₂⟩ := hQ₂
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map, StateT.run_bind]
    let : MeasurableSpace (spec.Range t × σ) := ⊤
    rw [prEvent_bind_eq_lintegral_of_discrete]
    have hbound : ∀ z ∈ support ((impl t).run s₀),
        Pr{let y ← (simulateQ impl (k z.1)).run z.2}[bad y.2] ≤
          (if bad z.2 then 1 else 0) + ((Q₁ - w₁ t : ℕ) * δ₁ + (Q₂ - w₂ t : ℕ) * δ₂) :=
      fun z hz ↦ ih z.1 (Q₁ - w₁ t) (Q₂ - w₂ t) (hk₁ z.1) (hk₂ z.1) z.2 (hinv t s₀ hs₀ z hz)
        (by have := hsize t s₀ hs₀ z hz; omega)
    calc ∫⁻ z, Pr{let y ← (simulateQ impl (k z.1)).run z.2}[bad y.2] ∂𝒟[(impl t).run s₀]
        ≤ ∫⁻ z, ((if bad z.2 then 1 else 0) + ((Q₁ - w₁ t : ℕ) * δ₁ + (Q₂ - w₂ t : ℕ) * δ₂))
            ∂𝒟[(impl t).run s₀] := by
          apply lintegral_mono_ae
          filter_upwards [ae_evalDist_of_forall_mem_support _ hbound] with z hz using hz
      _ ≤ Pr{let z ← (impl t).run s₀}[bad z.2] +
            ((Q₁ - w₁ t : ℕ) * δ₁ + (Q₂ - w₂ t : ℕ) * δ₂) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const]
          refine add_le_add (le_of_eq ?_)
            (mul_le_of_le_one_right' (evalDist_apply_univ_le_one _))
          rw [prEvent_eq_evalDist_of_discrete, ← lintegral_indicator_one MeasurableSet.of_discrete]
          exact lintegral_congr fun z ↦ by by_cases h : bad z.2 <;> simp [h, Set.indicator]
      _ ≤ ((if bad s₀ then 1 else 0) + (w₁ t * δ₁ + w₂ t * δ₂)) +
            ((Q₁ - w₁ t : ℕ) * δ₁ + (Q₂ - w₂ t : ℕ) * δ₂) := by
          gcongr
          by_cases hb : bad s₀
          · simp only [hb, ite_true]
            exact (prEvent_le_one _).trans le_self_add
          · simp only [hb, ite_false, zero_add]
            exact hstep t s₀ hs₀ hb (by omega)
      _ = (if bad s₀ then 1 else 0) + (Q₁ * δ₁ + Q₂ * δ₂) := by
          have e₁ : ((w₁ t : ℕ) : ℝ≥0∞) + (Q₁ - w₁ t : ℕ) = Q₁ := by
            exact_mod_cast Nat.add_sub_cancel' hwt₁
          have e₂ : ((w₂ t : ℕ) : ℝ≥0∞) + (Q₂ - w₂ t : ℕ) = Q₂ := by
            exact_mod_cast Nat.add_sub_cancel' hwt₂
          rw [← e₁, ← e₂]
          ring

/-- `prEvent_run_bad_le₂` with one weight. -/
theorem prEvent_run_bad_le
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (bad inv : σ → Prop)
    [DecidablePred bad] (w : ι → ℕ) (size : σ → ℕ) (N : ℕ) (δ : ℝ≥0∞)
    (hinv : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), inv z.2)
    (hsize : ∀ t s, inv s → ∀ z ∈ support ((impl t).run s), size z.2 ≤ size s + w t)
    (hstep : ∀ t s, inv s → ¬bad s → size s + w t ≤ N →
      Pr{let z ← (impl t).run s}[bad z.2] ≤ w t * δ)
    (oa : OracleComp spec α) (Q : ℕ) (hQ : QueryCostAtMost oa w Q) (s₀ : σ) (hs₀ : inv s₀)
    (hN : size s₀ + Q ≤ N) :
    Pr{let z ← (simulateQ impl oa).run s₀}[bad z.2] ≤ (if bad s₀ then 1 else 0) + Q * δ := by
  simpa using prEvent_run_bad_le₂ impl bad inv w (fun _ ↦ 0) size N δ 0 hinv hsize
    (fun t s hs hb hN ↦ by simpa using hstep t s hs hb hN) oa Q 0 hQ
    (Common.QueryCostAtMost.zero_weight oa) s₀ hs₀ hN

end Budget

end leanSphincs.Transfer

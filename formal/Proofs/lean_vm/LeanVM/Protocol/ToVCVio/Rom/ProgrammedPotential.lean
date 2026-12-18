/-
  LeanVM.Protocol.ToVCVio.Rom.ProgrammedPotential

  Potential bounds for computations run against a lazily sampled random oracle programmed at some
  points. Candidate for VCVio.
-/

module

public import LeanVM.Protocol.ToVCVio.Rom.Potential
import ToCslib.Probability.UniformOn

/-!
# Potential bounds for programmed random oracles

A lazy random oracle is *programmed* by `prog : (t : spec.Domain) → Option (spec.Range t)` when a
fresh query at a point `t` where `prog` gives an answer returns and records that answer, with no
draw, and every other fresh query draws a uniform answer as a lazy sampler does
(`IsProgrammedSampler lookup record prog impl`; `IsLazySampler` is the case of `prog` giving no
answer).

The potential bounds of `LeanVM.Protocol.ToVCVio.Rom.Potential` hold against a programmed sampler
when a programmed answer raises the potential no more than its budget allows: for a potential
indexed by the remaining query budget that a fresh uniform answer does not raise in expectation
and a programmed answer does not raise, the expected payoff of a computation with at most `Q`
queries is at most `Φ Q s₀` (`lintegral_run_le_of_programmedBudgeted`). The size-indexed Markov
form (`prEvent_run_le_of_programmedStepAt`) takes an increment `δ k` at states of size `k`, in
expectation at a uniform answer and outright at a programmed one.
-/

namespace LeanVM.Protocol

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Rom

variable {ι : Type} {spec : OracleSpec.{0, 0} ι}
  [∀ t, SampleableType (spec.Range t)] [∀ t, Fintype (spec.Range t)] {σ : Type}
  {lookup : σ → (t : spec.Domain) → Option (spec.Range t)}
  {record : σ → (t : spec.Domain) → spec.Range t → σ}
  {prog : (t : spec.Domain) → Option (spec.Range t)}

omit [∀ t, Fintype (spec.Range t)] in
/-- `impl` is a lazy random oracle over the state `σ` programmed by `prog`: at a point the state
answers it returns that answer and keeps the state; at a fresh point `t` it returns and records
the answer `prog` gives at `t`, or, where `prog` gives none, a uniform one. -/
def IsProgrammedSampler (lookup : σ → (t : spec.Domain) → Option (spec.Range t))
    (record : σ → (t : spec.Domain) → spec.Range t → σ)
    (prog : (t : spec.Domain) → Option (spec.Range t))
    (impl : QueryImpl spec (StateT σ ProbComp)) : Prop :=
  ∀ (t : spec.Domain) (s : σ), (impl t).run s =
    match lookup s t with
    | some u => pure (u, s)
    | none =>
      match prog t with
      | some v => pure (v, record s t v)
      | none => ($ᵗ spec.Range t) >>= fun u ↦ pure (u, record s t u)

/-- **The budgeted potential bound against a programmed sampler.** For a potential indexed by the
remaining query budget that a fresh uniform answer does not raise in expectation, a programmed
answer does not raise, and a larger budget never lowers, a computation with at most `Q` queries
run from `s₀` has expected payoff at most `Φ Q s₀`, for every payoff bounded on reachable outcomes
by the potential at budget zero of the final state. -/
theorem lintegral_run_le_of_programmedBudgeted {impl : QueryImpl spec (StateT σ ProbComp)}
    (himpl : IsProgrammedSampler lookup record prog impl) {α : Type}
    [MeasurableSpace (α × σ)] [DiscreteMeasurableSpace (α × σ)] {Φ : ℕ → σ → ℝ≥0∞}
    (hfresh : ∀ (n : ℕ) (s : σ) (t : spec.Domain), lookup s t = none → prog t = none →
      (∑ u, Φ n (record s t u)) / Fintype.card (spec.Range t) ≤ Φ (n + 1) s)
    (hprog : ∀ (n : ℕ) (s : σ) (t : spec.Domain) (v : spec.Range t), lookup s t = none →
      prog t = some v → Φ n (record s t v) ≤ Φ (n + 1) s)
    (hmono : ∀ (n : ℕ) (s : σ), Φ n s ≤ Φ (n + 1) s)
    (oa : OracleComp spec α) (Q : ℕ) (hQ : IsTotalQueryBound oa Q)
    (s₀ : σ) (g : α × σ → ℝ≥0∞)
    (hg : ∀ z ∈ support ((simulateQ impl oa).run s₀), g z ≤ Φ 0 z.2) :
    ∫⁻ z, g z ∂𝒟[(simulateQ impl oa).run s₀] ≤ Φ Q s₀ := by
  induction oa using OracleComp.inductionOn generalizing Q s₀ with
  | pure x =>
    rw [simulateQ_pure, StateT.run_pure] at hg ⊢
    rw [evalDist_pure, lintegral_dirac]
    exact (hg _ (by simp)).trans
      (monotone_nat_of_le_succ (f := fun n ↦ Φ n s₀) (fun n ↦ hmono n s₀) (Nat.zero_le Q))
  | query_bind t mx ih =>
    rw [isTotalQueryBound_query_bind_iff] at hQ
    obtain ⟨hpos, hrest⟩ := hQ
    obtain ⟨n, rfl⟩ : ∃ n, Q = n + 1 := ⟨Q - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hrest
    rw [simulateQ_query_bind, StateT.run_bind] at hg ⊢
    simp only [OracleQuery.input_query, monadLift_self] at hg ⊢
    change ∫⁻ z, g z ∂𝒟[(impl t).run s₀ >>= fun p ↦ (simulateQ impl (mx p.1)).run p.2] ≤ _
    change ∀ z ∈ support ((impl t).run s₀ >>= fun p ↦ (simulateQ impl (mx p.1)).run p.2), _
      at hg
    rw [himpl t s₀] at hg ⊢
    rcases hs : lookup s₀ t with _ | u
    · rcases hp : prog t with _ | v
      · simp only [hs, hp, bind_assoc, pure_bind] at hg ⊢
        let _ : MeasurableSpace (spec.Range t) := ⊤
        rw [lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete,
          SampleableType.evalDist_uniformSample, ProbabilityTheory.lintegral_uniformOn_univ]
        calc (∑ u, ∫⁻ z, g z ∂𝒟[(simulateQ impl (mx u)).run (record s₀ t u)])
              / Fintype.card (spec.Range t)
            ≤ (∑ u, Φ n (record s₀ t u)) / Fintype.card (spec.Range t) := by
              gcongr with u
              refine ih u n (hrest u) _ fun z hz ↦ hg z ?_
              exact (mem_support_bind_iff _ _ _).mpr ⟨u, mem_support_uniformSample _, hz⟩
          _ ≤ Φ (n + 1) s₀ := hfresh n s₀ t hs hp
      · simp only [hs, hp, pure_bind] at hg ⊢
        exact (ih v n (hrest v) _ hg).trans (hprog n s₀ t v hs hp)
    · simp only [hs, pure_bind] at hg ⊢
      exact (ih u n (hrest u) s₀ hg).trans (hmono n s₀)

/-- **The expected payoff against a programmed sampler, size-indexed form.** For a state size that
a recording raises by one, if at a state of size `k` a fresh uniform answer raises `Φ` by at most
`δ k` in expectation and a programmed answer raises it by at most `δ k`, a payoff that the
potential of the final state bounds on every reachable outcome has expectation at most
`Φ s₀ + δ (size s₀) + ⋯ + δ (size s₀ + Q - 1)`. -/
theorem lintegral_run_le_of_programmedStepAt {impl : QueryImpl spec (StateT σ ProbComp)}
    (himpl : IsProgrammedSampler lookup record prog impl) {α : Type}
    [MeasurableSpace (α × σ)] [DiscreteMeasurableSpace (α × σ)]
    {Φ : σ → ℝ≥0∞} {δ : ℕ → ℝ≥0∞} (size : σ → ℕ)
    (hsize : ∀ s t u, lookup s t = none → size (record s t u) = size s + 1)
    (hfresh : ∀ (s : σ) (t : spec.Domain), lookup s t = none → prog t = none →
      (∑ u, Φ (record s t u)) / Fintype.card (spec.Range t) ≤ Φ s + δ (size s))
    (hprog : ∀ (s : σ) (t : spec.Domain) (v : spec.Range t), lookup s t = none →
      prog t = some v → Φ (record s t v) ≤ Φ s + δ (size s))
    (oa : OracleComp spec α) (Q : ℕ) (hQ : IsTotalQueryBound oa Q)
    (s₀ : σ) (g : α × σ → ℝ≥0∞)
    (hg : ∀ z ∈ support ((simulateQ impl oa).run s₀), g z ≤ Φ z.2) :
    ∫⁻ z, g z ∂𝒟[(simulateQ impl oa).run s₀] ≤
      Φ s₀ + ∑ i ∈ Finset.range Q, δ (size s₀ + i) := by
  have e : ∀ s t u, lookup s t = none → ∀ n, ∑ i ∈ Finset.range n, δ (size (record s t u) + i) =
      ∑ i ∈ Finset.range n, δ (size s + (i + 1)) := fun s t u h n ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [hsize s t u h, Nat.add_right_comm, Nat.add_assoc]
  refine lintegral_run_le_of_programmedBudgeted
    (Φ := fun n s ↦ Φ s + ∑ i ∈ Finset.range n, δ (size s + i)) himpl ?_ ?_ ?_ oa Q hQ s₀ _
    fun z hz ↦ ?_
  · intro n s t hs hp
    have e' : ∀ u, ∑ i ∈ Finset.range n, δ (size (record s t u) + i) =
        ∑ i ∈ Finset.range n, δ (size s + (i + 1)) := fun u ↦ e s t u hs n
    simp only [e']
    rw [sum_add_const_div_card, Finset.sum_range_succ', Nat.add_zero, add_comm _ (δ (size s)),
      ← add_assoc]
    gcongr
    exact hfresh s t hs hp
  · intro n s t v hs hp
    rw [e s t v hs, Finset.sum_range_succ', Nat.add_zero, add_comm _ (δ (size s)), ← add_assoc]
    gcongr
    exact hprog s t v hs hp
  · intro n s
    rw [Finset.sum_range_succ, ← add_assoc]
    exact le_self_add
  · simpa using hg z hz

/-- **Markov at one against a programmed sampler, size-indexed form.** For a state size that a
recording raises by one, if at a state of size `k` a fresh uniform answer raises `Φ` by at most
`δ k` in expectation and a programmed answer raises it by at most `δ k`, an event that forces
`1 ≤ Φ` has probability at most `Φ s₀ + δ (size s₀) + ⋯ + δ (size s₀ + Q - 1)`. -/
theorem prEvent_run_le_of_programmedStepAt {impl : QueryImpl spec (StateT σ ProbComp)}
    (himpl : IsProgrammedSampler lookup record prog impl) {α : Type}
    {Φ : σ → ℝ≥0∞} {δ : ℕ → ℝ≥0∞} (size : σ → ℕ)
    (hsize : ∀ s t u, lookup s t = none → size (record s t u) = size s + 1)
    (hfresh : ∀ (s : σ) (t : spec.Domain), lookup s t = none → prog t = none →
      (∑ u, Φ (record s t u)) / Fintype.card (spec.Range t) ≤ Φ s + δ (size s))
    (hprog : ∀ (s : σ) (t : spec.Domain) (v : spec.Range t), lookup s t = none →
      prog t = some v → Φ (record s t v) ≤ Φ s + δ (size s))
    (oa : OracleComp spec α) (Q : ℕ) (hQ : IsTotalQueryBound oa Q)
    (s₀ : σ) (ev : α → σ → Prop)
    (hev : ∀ z ∈ support ((simulateQ impl oa).run s₀), ev z.1 z.2 → 1 ≤ Φ z.2) :
    Pr{let z ← (simulateQ impl oa).run s₀}[ev z.1 z.2] ≤
      Φ s₀ + ∑ i ∈ Finset.range Q, δ (size s₀ + i) := by
  classical
  let _ : MeasurableSpace (α × σ) := ⊤
  rw [prEvent_eq_evalDist_of_discrete _ (fun z : α × σ ↦ ev z.1 z.2),
    ← lintegral_indicator_one MeasurableSet.of_discrete]
  refine lintegral_run_le_of_programmedStepAt himpl size hsize hfresh hprog oa Q hQ s₀ _
    fun z hz ↦ ?_
  by_cases hz' : ev z.1 z.2
  · simpa [Set.indicator_of_mem (show z ∈ {z : α × σ | ev z.1 z.2} from hz')]
      using hev z hz hz'
  · simp [Set.indicator_of_notMem (show z ∉ {z : α × σ | ev z.1 z.2} from hz')]

end Rom

end
end LeanVM.Protocol

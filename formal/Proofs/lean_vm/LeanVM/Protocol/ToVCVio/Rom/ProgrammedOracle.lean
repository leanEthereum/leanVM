/-
  LeanVM.Protocol.ToVCVio.Rom.ProgrammedOracle

  The logged random oracle with the left oracle programmed on a finite sub-domain, and the lazy
  experiment as the average of the programmed ones. Candidate for VCVio.
-/

module

public import LeanVM.Protocol.ToVCVio.Rom.LoggedOracle
public import Common.RomEager

/-!
# The logged oracle programmed on a sub-domain

`Rom.programmedRO P O` is `Rom.loggedRO` with the left oracle programmed on the sub-domain `P` of
its inputs by the table `O : {x // P x} → R₁`: a fresh left query at an input of `P` is answered
by `O` instead of a uniform draw, and logged as `loggedRO` logs it, the entry `.inl (x, O x)` at
the end of the log. Every other query, and every query the log answers, is `loggedRO`'s. The log
keeps its type: an entry is programmed when it is a left entry whose input satisfies `P`.

When `P` has finitely many inputs, running against `loggedRO` has the distribution of output and
final log of drawing a uniform table and running against `programmedRO`
(`run_loggedRO_evalDistEq`), so the logged experiment is the average of the programmed
experiments (`logExperiment_evalDistEq`, `prEvent_logExperiment_eq_sum_div`,
`prEvent_romExperiment_eq_sum_div`), and a bound on an
event of the adversary's output, the verdict and the final log that holds in the programmed
experiment of every table holds in the logged experiment (`prEvent_logExperiment_le_of_forall`)
and, for an event of the final cache, in VCVio's `romExperiment`
(`prEvent_romExperiment_le_of_forall`).

In a programmed experiment the log answers every input of `P` it holds by the table
(`lookL_eq_of_mem_support_progExperiment`), and every outcome is an outcome of the logged
experiment (`support_progExperiment_subset`), so what holds of every reachable outcome of the
logged experiment holds of the programmed ones.
-/

namespace LeanVM.Protocol

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Rom

variable {D₁ R₁ D₂ R₂ : Type} [DecidableEq D₁] [DecidableEq D₂]
  [SampleableType R₁] [SampleableType R₂] (P : D₁ → Prop) [DecidablePred P]

/-- The logged random oracle with the left oracle programmed on `P` by the table `O`: a fresh left
query at an input `x` of `P` is answered by `O x` and logged, and every other query is
`loggedRO`'s. -/
def programmedRO (O : {x // P x} → R₁) :
    QueryImpl (Spec₂ D₁ R₁ D₂ R₂) (StateT (List (LogEntry D₁ R₁ D₂ R₂)) ProbComp) :=
  Common.programmedOn P lookL (fun ℓ x u ↦ ℓ ++ [.inl (x, u)]) loggedRO O

variable {P}

/-- A left query at an input of `P` that the log answers gets that answer. -/
theorem programmedRO_run_of_some (O : {x // P x} → R₁) {x : D₁} (hx : P x)
    {ℓ : List (LogEntry D₁ R₁ D₂ R₂)} {u : R₁} (h : lookL ℓ x = some u) :
    (programmedRO P O (.inl x)).run ℓ = pure (u, ℓ) :=
  Common.programmedOn_run_of_some O hx h

/-- A fresh left query at an input of `P` gets the table's answer, appended to the log. -/
theorem programmedRO_run_of_none (O : {x // P x} → R₁) {x : D₁} (hx : P x)
    {ℓ : List (LogEntry D₁ R₁ D₂ R₂)} (h : lookL ℓ x = none) :
    (programmedRO P O (.inl x)).run ℓ = pure (O ⟨x, hx⟩, ℓ ++ [.inl (x, O ⟨x, hx⟩)]) :=
  Common.programmedOn_run_of_none O hx h

/-- A left query outside `P` is the logged random oracle's. -/
theorem programmedRO_inl_of_not (O : {x // P x} → R₁) {x : D₁} (hx : ¬ P x) :
    programmedRO (D₂ := D₂) (R₂ := R₂) P O (.inl x) = loggedRO (.inl x) :=
  Common.programmedOn_inl_of_not O hx

/-- A right query is the logged random oracle's. -/
theorem programmedRO_inr (O : {x // P x} → R₁) (s : D₂) :
    programmedRO (D₂ := D₂) (R₂ := R₂) P O (.inr s) = loggedRO (.inr s) := rfl

variable (P)

/-- The logged random oracle samples its left oracle lazily on `P`, over itself. -/
theorem loggedRO_eq_lazyOn :
    (loggedRO : QueryImpl (Spec₂ D₁ R₁ D₂ R₂) _) =
      Common.lazyOn P lookL (fun ℓ x u ↦ ℓ ++ [.inl (x, u)]) loggedRO := by
  funext t
  rcases t with x | s
  · by_cases hx : P x
    · refine StateT.ext fun ℓ ↦ ?_
      rcases h : lookL ℓ x with _ | u
      · rw [Common.lazyOn_run_of_none hx h, loggedRO_isLazySampler (.inl x) ℓ]
        simp only [logLookup, h]
        rfl
      · rw [Common.lazyOn_run_of_some hx h, loggedRO_isLazySampler (.inl x) ℓ]
        simp only [logLookup, h]
    · rw [Common.lazyOn_inl_of_not hx]
  · rfl

omit [DecidablePred P] in
/-- A log's left answers on `P` are those logged there. -/
theorem keepsAnswers_loggedRO :
    Common.KeepsAnswers P lookL (fun ℓ x u ↦ ℓ ++ [.inl (x, u)])
      (loggedRO : QueryImpl (Spec₂ D₁ R₁ D₂ R₂) _) where
  ofRecord ℓ x u x' _ _ h := by
    rw [lookL_append, lookL_inl]
    by_cases e : x' = x
    · subst e; simp [h]
    · simp [e, Ne.symm e]
  ofBase q hq ℓ z hz x' hx' := by
    rw [loggedRO_isLazySampler q ℓ] at hz
    rcases h : logLookup ℓ q with _ | u
    · simp only [h, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hz
      obtain ⟨u, -, rfl⟩ := hz
      rcases q with x | s
      · have hne : x ≠ x' := fun e ↦ hq x rfl (e ▸ hx')
        simp [logRecord, lookL_append, lookL_inl, hne]
      · simp [logRecord, lookL_append]
    · simp only [h, support_pure, Set.mem_singleton_iff] at hz
      rw [hz]

variable [Finite {x // P x}] [SampleableType ({x // P x} → R₁)] {α : Type}

/-- **The logged random oracle, eagerly sampled on a sub-domain.** A run against `loggedRO` has
the distribution of output and final log of drawing a uniform table on `P` and running against
the oracle programmed by it. -/
theorem run_loggedRO_evalDistEq (oa : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α)
    (ℓ₀ : List (LogEntry D₁ R₁ D₂ R₂)) :
    (simulateQ loggedRO oa).run ℓ₀ =ᵈ
      (($ᵗ ({x // P x} → R₁)) >>= fun O ↦ (simulateQ (programmedRO P O) oa).run ℓ₀) := by
  conv_lhs => rw [loggedRO_eq_lazyOn P]
  exact Common.run_lazyOn_evalDistEq (keepsAnswers_loggedRO P) oa ℓ₀

omit [Finite {x // P x}] [SampleableType ({x // P x} → R₁)] in
/-- From a log whose left answers on `P` are the table's, a programmed run ends in a log whose
left answers on `P` are the table's. -/
theorem lookL_eq_of_mem_support_run_programmedRO (O : {x // P x} → R₁)
    (oa : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α) {ℓ₀ : List (LogEntry D₁ R₁ D₂ R₂)}
    (h₀ : ∀ x (hx : P x) u, lookL ℓ₀ x = some u → u = O ⟨x, hx⟩) :
    ∀ z ∈ support ((simulateQ (programmedRO P O) oa).run ℓ₀),
      ∀ x (hx : P x) u, lookL z.2 x = some u → u = O ⟨x, hx⟩ :=
  Common.lookup_eq_of_mem_support_run_programmedOn (keepsAnswers_loggedRO P) O oa h₀

/-- Every outcome of a programmed run is an outcome of the run against `loggedRO`. -/
theorem support_run_programmedRO_subset (O : {x // P x} → R₁)
    (oa : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α) (ℓ₀ : List (LogEntry D₁ R₁ D₂ R₂)) :
    support ((simulateQ (programmedRO P O) oa).run ℓ₀) ⊆
      support ((simulateQ loggedRO oa).run ℓ₀) := by
  conv_rhs => rw [loggedRO_eq_lazyOn P]
  exact Common.support_run_programmedOn_subset (keepsAnswers_loggedRO P) oa ℓ₀ O

/-! ## The programmed experiment -/

omit [Finite {x // P x}] [SampleableType ({x // P x} → R₁)] in
/-- The adversary-then-verifier experiment with the left oracle programmed on `P` by the table
`O`: `logExperiment` against `programmedRO P O`. -/
noncomputable def progExperiment (O : {x // P x} → R₁) (A : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α)
    (V : α → OracleComp (Spec₂ D₁ R₁ D₂ R₂) Bool) :
    ProbComp ((α × Bool) × List (LogEntry D₁ R₁ D₂ R₂)) :=
  (simulateQ (programmedRO P O) (A >>= fun a ↦ (a, ·) <$> V a)).run []

/-- **The logged experiment is the average of the programmed experiments**: it has the
distribution of adversary's output, verdict and final log of drawing a uniform table on `P` and
running the experiment programmed by it. -/
theorem logExperiment_evalDistEq (A : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α)
    (V : α → OracleComp (Spec₂ D₁ R₁ D₂ R₂) Bool) :
    logExperiment A V =ᵈ (($ᵗ ({x // P x} → R₁)) >>= fun O ↦ progExperiment P O A V) :=
  run_loggedRO_evalDistEq P _ []

/-- The probability of an event of the logged experiment is the average, over the tables on `P`,
of its probability in the programmed experiment. -/
theorem prEvent_logExperiment_eq_sum_div [Fintype ({x // P x} → R₁)]
    (A : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α) (V : α → OracleComp (Spec₂ D₁ R₁ D₂ R₂) Bool)
    (ev : (α × Bool) → List (LogEntry D₁ R₁ D₂ R₂) → Prop) :
    Pr{let z ← logExperiment A V}[ev z.1 z.2] =
      (∑ O : {x // P x} → R₁, Pr{let z ← progExperiment P O A V}[ev z.1 z.2]) /
        Fintype.card ({x // P x} → R₁) := by
  let _ : MeasurableSpace ({x // P x} → R₁) := ⊤
  rw [(logExperiment_evalDistEq P A V).prEvent_eq fun z ↦ ev z.1 z.2,
    prEvent_bind_eq_lintegral_of_discrete, SampleableType.evalDist_uniformSample,
    ProbabilityTheory.lintegral_uniformOn_univ]

/-- A bound on an event of the adversary's output, the verdict and the final log that holds in
the programmed experiment of every table holds in the logged experiment. -/
theorem prEvent_logExperiment_le_of_forall (A : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α)
    (V : α → OracleComp (Spec₂ D₁ R₁ D₂ R₂) Bool)
    (ev : (α × Bool) → List (LogEntry D₁ R₁ D₂ R₂) → Prop) {ε : ℝ≥0∞}
    (h : ∀ O, Pr{let z ← progExperiment P O A V}[ev z.1 z.2] ≤ ε) :
    Pr{let z ← logExperiment A V}[ev z.1 z.2] ≤ ε :=
  ((logExperiment_evalDistEq P A V).prEvent_eq fun z ↦ ev z.1 z.2).trans_le
    (prEvent_bind_le_of_forall_le _ _ _ h)

/-- The probability of an event of VCVio's `romExperiment` is the average, over the tables on `P`,
of its probability in the programmed experiment, read through `cacheOf`. -/
theorem prEvent_romExperiment_eq_sum_div [Fintype ({x // P x} → R₁)]
    (A : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α) (V : α → OracleComp (Spec₂ D₁ R₁ D₂ R₂) Bool)
    (ev : (α × Bool) → (Spec₂ D₁ R₁ D₂ R₂).QueryCache → Prop) :
    Pr{let z ← romExperiment A V}[ev z.1 z.2] =
      (∑ O : {x // P x} → R₁, Pr{let z ← progExperiment P O A V}[ev z.1 (cacheOf z.2)]) /
        Fintype.card ({x // P x} → R₁) := by
  rw [prEvent_romExperiment_eq_logExperiment A V ev]
  exact prEvent_logExperiment_eq_sum_div P A V fun r ℓ ↦ ev r (cacheOf ℓ)

/-- A bound on an event of the adversary's output, the verdict and the final cache that holds in
the programmed experiment of every table, read through `cacheOf`, holds in VCVio's
`romExperiment`. -/
theorem prEvent_romExperiment_le_of_forall (A : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α)
    (V : α → OracleComp (Spec₂ D₁ R₁ D₂ R₂) Bool)
    (ev : (α × Bool) → (Spec₂ D₁ R₁ D₂ R₂).QueryCache → Prop) {ε : ℝ≥0∞}
    (h : ∀ O, Pr{let z ← progExperiment P O A V}[ev z.1 (cacheOf z.2)] ≤ ε) :
    Pr{let z ← romExperiment A V}[ev z.1 z.2] ≤ ε := by
  rw [prEvent_romExperiment_eq_logExperiment A V ev]
  exact prEvent_logExperiment_le_of_forall P A V (fun r ℓ ↦ ev r (cacheOf ℓ)) h

omit [Finite {x // P x}] [SampleableType ({x // P x} → R₁)] in
/-- In a programmed experiment, the final log answers every input of `P` it holds by the
table. -/
theorem lookL_eq_of_mem_support_progExperiment (O : {x // P x} → R₁)
    (A : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α) (V : α → OracleComp (Spec₂ D₁ R₁ D₂ R₂) Bool)
    {z : (α × Bool) × List (LogEntry D₁ R₁ D₂ R₂)} (hz : z ∈ support (progExperiment P O A V))
    {x : D₁} (hx : P x) {u : R₁} (hu : lookL z.2 x = some u) : u = O ⟨x, hx⟩ :=
  lookL_eq_of_mem_support_run_programmedRO P O _ (fun _ _ _ h ↦ by simp at h) z hz x hx u hu

/-- Every outcome of a programmed experiment is an outcome of the logged experiment. -/
theorem support_progExperiment_subset (O : {x // P x} → R₁)
    (A : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α) (V : α → OracleComp (Spec₂ D₁ R₁ D₂ R₂) Bool) :
    support (progExperiment P O A V) ⊆ support (logExperiment A V) :=
  support_run_programmedRO_subset P O _ []

/-! ## Potentials against a programmed sampler -/

section Programmed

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
  · by_cases hz' : ev z.1 z.2
    · simpa [Set.indicator_of_mem (show z ∈ {z : α × σ | ev z.1 z.2} from hz')]
        using hev z hz hz'
    · simp [Set.indicator_of_notMem (show z ∉ {z : α × σ | ev z.1 z.2} from hz')]

end Programmed

/-! ## Potentials on programmed logs -/

section LogPotential

variable {D₁ R₁ D₂ R₂ : Type} [DecidableEq D₁] [DecidableEq D₂]
  [SampleableType R₁] [SampleableType R₂] (P : D₁ → Prop) [DecidablePred P]
  (O : {x // P x} → R₁)

omit [DecidableEq D₁] [DecidableEq D₂] [SampleableType R₁] [SampleableType R₂] in
/-- The answers the table gives: `O x` at a left query `x` of `P`, none elsewhere. -/
def progOf : (t : D₁ ⊕ D₂) → Option ((Spec₂ D₁ R₁ D₂ R₂).Range t)
  | .inl x => if h : P x then some (O ⟨x, h⟩) else none
  | .inr _ => none

/-- `programmedRO P O` is the lazy sampler over logs programmed by the table. -/
theorem programmedRO_isProgrammedSampler :
    IsProgrammedSampler (spec := Spec₂ D₁ R₁ D₂ R₂) logLookup logRecord (progOf P O)
      (programmedRO P O) := by
  intro t ℓ
  rcases t with x | s
  · by_cases hx : P x
    · rcases h : lookL ℓ x with _ | u
      · rw [programmedRO_run_of_none O hx h]
        simp [logLookup, h, progOf, hx, logRecord]
      · rw [programmedRO_run_of_some O hx h]
        simp [logLookup, h]
    · rw [programmedRO_inl_of_not O hx, loggedRO_isLazySampler]
      rcases logLookup ℓ (Sum.inl x) with _ | u <;> simp [progOf, hx]
  · rw [programmedRO_inr, loggedRO_isLazySampler]
    rcases logLookup ℓ (Sum.inr s) with _ | u <;> simp [progOf]

variable [Fintype R₁] [Fintype R₂]

omit [DecidableEq D₁] [DecidableEq D₂] [SampleableType R₁] [SampleableType R₂] [DecidablePred P] in
/-- The step condition of a potential on programmed logs, at each log length: at a log of length
`k`, a fresh uniform answer, to a left query outside `P` or to a right query, raises `Φ` by at
most `δ k` in expectation, and the table's answer to a fresh left query of `P` raises it by at
most `δ k`. -/
def LogProgStepAt (Φ : List (LogEntry D₁ R₁ D₂ R₂) → ℝ≥0∞) (δ : ℕ → ℝ≥0∞) : Prop :=
  (∀ (ℓ : List (LogEntry D₁ R₁ D₂ R₂)) (x : D₁), ¬ P x → x ∉ (leftOf ℓ).map Prod.fst →
    (∑ u : R₁, Φ (ℓ ++ [.inl (x, u)])) / Fintype.card R₁ ≤ Φ ℓ + δ ℓ.length) ∧
  (∀ (ℓ : List (LogEntry D₁ R₁ D₂ R₂)) (x : D₁) (hx : P x), x ∉ (leftOf ℓ).map Prod.fst →
    Φ (ℓ ++ [.inl (x, O ⟨x, hx⟩)]) ≤ Φ ℓ + δ ℓ.length) ∧
  (∀ (ℓ : List (LogEntry D₁ R₁ D₂ R₂)) (s : D₂), s ∉ (rightOf ℓ).map Prod.fst →
    (∑ u : R₂, Φ (ℓ ++ [.inr (s, u)])) / Fintype.card R₂ ≤ Φ ℓ + δ ℓ.length)

variable {P O} {α : Type}

/-- **Markov at one for `programmedRO`, length-indexed form.** -/
theorem prEvent_run_programmedRO_le_of_stepAt
    {Φ : List (LogEntry D₁ R₁ D₂ R₂) → ℝ≥0∞} {δ : ℕ → ℝ≥0∞} (hΦ : LogProgStepAt P O Φ δ)
    (oa : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α) (Q : ℕ) (hQ : IsTotalQueryBound oa Q)
    (ℓ₀ : List (LogEntry D₁ R₁ D₂ R₂)) (ev : α → List (LogEntry D₁ R₁ D₂ R₂) → Prop)
    (hev : ∀ z ∈ support ((simulateQ (programmedRO P O) oa).run ℓ₀), ev z.1 z.2 → 1 ≤ Φ z.2) :
    Pr{let z ← (simulateQ (programmedRO P O) oa).run ℓ₀}[ev z.1 z.2] ≤
      Φ ℓ₀ + ∑ i ∈ Finset.range Q, δ (ℓ₀.length + i) := by
  refine prEvent_run_le_of_programmedStepAt (programmedRO_isProgrammedSampler P O) List.length
    (fun ℓ t u _ ↦ length_logRecord ℓ t u) (fun ℓ t ht hp ↦ ?_) (fun ℓ t v ht hp ↦ ?_)
    oa Q hQ ℓ₀ ev hev
  · rcases t with x | s
    · refine hΦ.1 ℓ x (fun hx ↦ ?_) ((lookL_eq_none_iff ℓ x).mp ht)
      simp [progOf, hx] at hp
    · exact hΦ.2.2 ℓ s ((lookR_eq_none_iff ℓ s).mp ht)
  · rcases t with x | s
    · by_cases hx : P x
      · simp only [progOf, hx, ↓reduceDIte, Option.some.injEq] at hp
        subst hp
        exact hΦ.2.1 ℓ x hx ((lookL_eq_none_iff ℓ x).mp ht)
      · simp [progOf, hx] at hp
    · simp [progOf] at hp

/-- **The programmed experiment bound, length-indexed form.** If `Φ` on logs vanishes on the
empty log and rises by at most `δ k` at a log of length `k`, in expectation per fresh uniform
answer and outright per programmed answer, an adversary with at most `Q_A` queries and a verifier
with at most `Q_V` queries make the verifier accept while `bad` holds of the adversary's output
and the final log with probability at most `δ 0 + ⋯ + δ (Q_A + Q_V - 1)`, provided acceptance and
`bad` force `1 ≤ Φ` of the final log on every reachable outcome. -/
theorem prEvent_progExperiment_le_of_stepAt
    {Φ : List (LogEntry D₁ R₁ D₂ R₂) → ℝ≥0∞} {δ : ℕ → ℝ≥0∞} (hΦ : LogProgStepAt P O Φ δ)
    (hΦ₀ : Φ [] = 0) (A : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α)
    (V : α → OracleComp (Spec₂ D₁ R₁ D₂ R₂) Bool) (Q_A Q_V : ℕ)
    (hA : IsTotalQueryBound A Q_A) (hV : ∀ a, IsTotalQueryBound (V a) Q_V)
    (bad : α → List (LogEntry D₁ R₁ D₂ R₂) → Prop)
    (hbad : ∀ z ∈ support (progExperiment P O A V), z.1.2 = true → bad z.1.1 z.2 → 1 ≤ Φ z.2) :
    Pr{let z ← progExperiment P O A V}[z.1.2 = true ∧ bad z.1.1 z.2] ≤
      ∑ i ∈ Finset.range (Q_A + Q_V), δ i := by
  have h := prEvent_run_programmedRO_le_of_stepAt hΦ _ (Q_A + Q_V)
    (isTotalQueryBound_bind hA fun a ↦ (isQueryBound_map_iff (V a) _ Q_V _ _).mpr (hV a)) []
    (fun r ℓ ↦ r.2 = true ∧ bad r.1 ℓ) (fun z hz h ↦ hbad z hz h.1 h.2)
  simp only [hΦ₀, zero_add, List.length_nil] at h
  exact h

end LogPotential

end Rom

end
end LeanVM.Protocol

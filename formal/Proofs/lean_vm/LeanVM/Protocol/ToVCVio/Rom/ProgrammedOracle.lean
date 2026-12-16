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

end Rom

end
end LeanVM.Protocol

/-
  LeanVM.Protocol.Compile.Rom.EagerIntegral

  An expected payoff of the logged experiment, from its bound in every programmed experiment.
-/

module

public import LeanVM.Protocol.Compile.Rom.Eager
public import LeanVM.Protocol.Compile.Rom.SoundG
public import LeanVM.Protocol.ToVCVio.Rom.CostPotential

/-!
# Expected payoffs of the logged experiment

The logged experiment is the average of the experiments programmed on a finite sub-domain
(`Rom.logExperiment_evalDistEq`). So a bound on the expectation of a payoff of the adversary's
output, the verdict and the final log that holds in every programmed experiment holds in the
logged experiment (`Rom.lintegral_logExperiment_le_of_forall`): the form in which the random-oracle
theorem with the programmed entries counted (`romSound_logGen_lintegral`) is used.

`Rom.logExperimentProg_map`: a programmed experiment whose adversary's output is read through a
function. `progCount_eq_countL`: the programmed entries that theorem counts are the left entries
of the programmed inputs (`Rom.countL`).
-/

namespace LeanVM.Protocol

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

@[expose] public section

namespace Rom

variable {D₁ R₁ D₂ R₂ : Type} [DecidableEq D₁] [DecidableEq D₂]
  [SampleableType R₁] [SampleableType R₂] (S : D₁ → Prop) [DecidablePred S] {α : Type}

/-- **An expected payoff bounded in every programmed experiment is bounded in the logged
experiment.** A bound on the expectation of a payoff of the adversary's output, the verdict and
the final log that holds in `logExperimentProg S O` for every `O` holds in `logExperiment`. -/
theorem lintegral_logExperiment_le_of_forall [Finite {x // S x}]
    [SampleableType ({x // S x} → R₁)]
    [MeasurableSpace ((α × Bool) × List (LogEntry D₁ R₁ D₂ R₂))]
    [DiscreteMeasurableSpace ((α × Bool) × List (LogEntry D₁ R₁ D₂ R₂))]
    (A : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α) (V : α → OracleComp (Spec₂ D₁ R₁ D₂ R₂) Bool)
    (g : (α × Bool) × List (LogEntry D₁ R₁ D₂ R₂) → ℝ≥0∞) {ε : ℝ≥0∞}
    (h : ∀ O : D₁ → R₁, ∫⁻ z, g z ∂𝒟[logExperimentProg S O A V] ≤ ε) :
    ∫⁻ z, g z ∂𝒟[logExperiment A V] ≤ ε := by
  obtain ⟨d⟩ := (inferInstance : Nonempty R₁)
  let _ : MeasurableSpace ({x // S x} → R₁) := ⊤
  rw [(logExperiment_evalDistEq S d A V).evalDist_eq,
    lintegral_evalDist_bind_of_discrete _ _ Measurable.of_discrete]
  calc ∫⁻ O, ∫⁻ z, g z ∂𝒟[logExperimentProg S (tableFn S d O) A V] ∂𝒟[$ᵗ ({x // S x} → R₁)]
      ≤ ∫⁻ _, ε ∂𝒟[$ᵗ ({x // S x} → R₁)] := lintegral_mono fun O ↦ h (tableFn S d O)
    _ ≤ ε := by
      rw [lintegral_const]
      exact mul_le_of_le_one_right zero_le (evalDist_apply_le_one _ _)

/-- The programmed experiment of an adversary whose output is read through `f`. -/
theorem logExperimentProg_map {β : Type} (O : D₁ → R₁) (f : α → β)
    (A : OracleComp (Spec₂ D₁ R₁ D₂ R₂) α) (V : β → OracleComp (Spec₂ D₁ R₁ D₂ R₂) Bool) :
    logExperimentProg S O (f <$> A) V =
      (fun z ↦ ((f z.1.1, z.1.2), z.2)) <$> logExperimentProg S O A fun a ↦ V (f a) := by
  have e : (f <$> A >>= fun b ↦ (b, ·) <$> V b) =
      (fun r : α × Bool ↦ (f r.1, r.2)) <$> (A >>= fun a ↦ (a, ·) <$> V (f a)) := by
    simp only [bind_map_left, map_bind, Functor.map_map]
  rw [logExperimentProg, e, simulateQ_map, StateT.run_map]
  rfl

end Rom

namespace Compile.Rom

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom

variable {dw : ℕ}

/-- The programmed entries of a log are its hash entries at the programmed inputs. -/
theorem progCount_eq_countL (S : Bytes → Prop) [DecidablePred S] (ℓ : Log dw) :
    progCount S ℓ = countL S ℓ :=
  (List.countP_eq_length_filter ..).symm

end Compile.Rom

end
end LeanVM.Protocol

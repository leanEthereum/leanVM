module

public import Executable.Prover.Complete.Vcv
public import Zkvm.EndToEnd.Complete.Fixed
import Common.QueryCost

@[expose] public section

/-!
# Adaptive completeness on a fixed statement, and through a choice map

`LeanVM.completeness_fixed`: `AdaptiveCompleteness` at the adversary that outputs the statement,
the execution and the rate without a query, at `Q = 0`, where `completenessBound` is at most
`2^-256` (`RpmVcv.completenessBound_zero_le`, `leanvm/Proofs/zkvm/Zkvm/EndToEnd/Complete/Fixed.lean`).
`LeanVM.completeness_of_choice`: `AdaptiveCompleteness` for an adversary whose output a map turns
into a choice, its prover the honest one where the output is in scope, as the guest's adversary's
(`apps/aggregation/Guest/Statement/LeanVmGuestProver.lean`). Both are over the statement's model
(`Rpm.Comp`, `Rpm.Pr`), proved in VCVio's (`completeness_of_choice_vcv`, `completeness_fixed_vcv`)
through `adaptiveCompleteness_iff_vcv` (`Executable/Prover/Complete/Vcv.lean`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop Common
open Common (RandomPermutationOracles queryPermutation lazyRandomPermutationOracles
  runWithRandomPermutation)

/-- A game run against the lazy permutation is its first part's run, then the rest's from the
edges the first part left. -/
private theorem runWithRandomPermutation_bind {α β : Type}
    (oa : OracleComp RandomPermutationOracles α) (f : α → OracleComp RandomPermutationOracles β) :
    runWithRandomPermutation (oa >>= f) =
      (simulateQ lazyRandomPermutationOracles oa).run [] >>= fun p ↦
        (simulateQ lazyRandomPermutationOracles (f p.1)).run' p.2 := by
  simp only [runWithRandomPermutation, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]

/-- The event of a pair `(a, v)` after the verdict `v`, from the edges `e`, is the event of `v`. -/
private theorem prEvent_pair {α : Type} (a : α) (X : OracleComp RandomPermutationOracles Bool)
    (e : Common.PermutationEdges KeccakState) (E : α × Bool → Prop) :
    Pr{let outcome ← (simulateQ lazyRandomPermutationOracles (do
        let v ← X
        return (a, v))).run' e}[E outcome] =
      Pr{let v ← (simulateQ lazyRandomPermutationOracles X).run' e}[E (a, v)] := by
  rw [bind_pure_comp, simulateQ_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map,
    Functor.map_map, Functor.map_map, Functor.map_map]

/-- **Completeness through a choice map, in VCVio**: an adversary of at most `Q` queries outputs
`a`, which `choice` maps to a completeness choice; where `V a` holds, `choice a` is in scope and
`prover a` is the honest prover on it. Then `V a` holds and yet `prover a` makes no proof, or the
verifier rejects it, with probability at most `completenessBoundVcv Q`: `AdaptiveCompletenessVcv`
at `choice <$> adversary`. -/
theorem completeness_of_choice_vcv (h : AdaptiveCompletenessVcv) {α : Type}
    {adversary : OracleComp RandomPermutationOracles α} {Q : ℕ}
    (hQ : Common.QueryCostAtMost adversary Common.permutationCallCost Q)
    (choice : α → CompletenessChoice)
    (prover : α → OracleComp RandomPermutationOracles (Option Proof)) (V : α → Prop)
    (hV : ∀ a, V a → (choice a).Valid ∧ prover a = Prover.prove queryPermutation (choice a).program
      (choice a).input (choice a).execution (choice a).ρ (2 ^ 35)) :
    Pr{let outcome ← runWithRandomPermutation do
        let a ← adversary
        let accepted ←
          proveAndVerify queryPermutation (choice a).program (choice a).input (prover a)
        return (a, accepted)}[V outcome.1 ∧ outcome.2 = false] ≤ completenessBoundVcv Q := by
  refine le_trans ?_ (h (choice <$> adversary) Q (Common.isWeightBound_map choice hQ))
  rw [adaptiveCompletenessExperimentVcv, bind_map_left, runWithRandomPermutation_bind,
    runWithRandomPermutation_bind]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun ⟨a, e⟩ ↦ ?_
  rw [prEvent_pair, prEvent_pair]
  by_cases hv : V a
  · obtain ⟨hc, hp⟩ := hV a hv
    rw [hp]
    exact prEvent_mono _ _ _ fun _ h ↦ ⟨hc, h.2⟩
  · refine le_trans (prEvent_mono _ _ (fun _ ↦ False) fun _ h ↦ hv h.1) ?_
    rw [prEvent_false]
    exact bot_le

/-- **Completeness through a choice map**: an adversary of at most `Q` queries outputs `a`, which
`choice` maps to a completeness choice; where `V a` holds, `choice a` is in scope and `prover a` is
the honest prover on it. Then `V a` holds and yet `prover a` makes no proof, or the verifier rejects
it, with probability at most `completenessBound Q`: `AdaptiveCompleteness` at
`choice <$> adversary`. -/
theorem completeness_of_choice (h : AdaptiveCompleteness) {α : Type} {adversary : Rpm.Comp α}
    {Q : ℕ} (hQ : adversary.QueryCostAtMost Rpm.permutationCallCost Q)
    (choice : α → CompletenessChoice) (prover : α → Rpm.Comp (Option Proof)) (V : α → Prop)
    (hV : ∀ a, V a → (choice a).Valid ∧ prover a = Prover.prove Rpm.queryPermutation
      (choice a).program (choice a).input (choice a).execution (choice a).ρ (2 ^ 35)) :
    Rpm.Pr (Rpm.run do
        let a ← adversary
        let accepted ←
          proveAndVerify Rpm.queryPermutation (choice a).program (choice a).input (prover a)
        return (a, accepted)) (fun outcome ↦ V outcome.1 ∧ outcome.2 = false) ≤
      completenessBound Q := by
  rw [Rpm.Pr_run_le_iff _ _ (completenessBound_nonneg Q), ← completenessBound_eq]
  simp only [Rpm.toOracleComp_bind, toOracleComp_proveAndVerify, Rpm.toOracleComp_pure]
  exact completeness_of_choice_vcv (adaptiveCompleteness_iff_vcv.1 h)
    ((Rpm.queryCostAtMost_permutationCallCost_iff adversary Q).1 hQ) choice
    (fun a ↦ Rpm.toOracleComp (prover a)) V fun a ha ↦
      ⟨(hV a ha).1, by rw [(hV a ha).2, toOracleComp_prove]⟩

/-- **Completeness on a fixed statement, in VCVio**: the adversary that outputs the statement,
the execution and the rate without a query, at `Q = 0`, where the bound is at most `2^-256`. -/
theorem completeness_fixed_vcv (h : AdaptiveCompletenessVcv) {program : LeanIsaProgram}
    {input : PublicInput} {execution : Execution program} {ρ : ℕ}
    (hv : ValidExecution program input execution) (hcap : execution.committedSize ≤ 2 ^ 30)
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) :
    Pr{let v ← runWithRandomPermutation (proveAndVerify queryPermutation program input
        (Prover.prove queryPermutation program input execution ρ (2 ^ 35)))}[v = false] ≤
      (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  have hexp : adaptiveCompletenessExperimentVcv (pure ⟨program, input, execution, ρ⟩) =
      (fun v ↦ (⟨program, input, execution, ρ⟩, v)) <$> runWithRandomPermutation
        (proveAndVerify queryPermutation program input
          (Prover.prove queryPermutation program input execution ρ (2 ^ 35))) := by
    unfold adaptiveCompletenessExperimentVcv runWithRandomPermutation
    rw [pure_bind, bind_pure_comp, simulateQ_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map,
      Functor.map_map, Functor.map_map]
  have h0 := h (pure ⟨program, input, execution, ρ⟩) 0 trivial
  rw [hexp, prEvent_map] at h0
  refine le_trans (le_of_eq ?_) (h0.trans RpmVcv.completenessBound_zero_le)
  simp only [CompletenessChoice.Valid, hv, hcap, hρ.1, hρ.2, true_and]

/-- **Completeness on a fixed statement**: the adversary that outputs the statement, the execution
and the rate without a query, at `Q = 0`, where the bound is at most `2^-256`. -/
theorem completeness_fixed (h : AdaptiveCompleteness) {program : LeanIsaProgram}
    {input : PublicInput} {execution : Execution program} {ρ : ℕ}
    (hv : ValidExecution program input execution) (hcap : execution.committedSize ≤ 2 ^ 30)
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) :
    Rpm.Pr (Rpm.run (proveAndVerify Rpm.queryPermutation program input
        (Prover.prove Rpm.queryPermutation program input execution ρ (2 ^ 35)))) (· = false) ≤
      1 / 2 ^ 256 := by
  have hb : ENNReal.ofReal ((1 / 2 ^ 256 : Rat) : ℝ) = (2 : ℝ≥0∞)⁻¹ ^ 256 := by
    rw [Rpm.ofReal_ratCast_div_two_pow, Rpm.ofReal_ratCast_one, one_mul]
  rw [Rpm.Pr_run_le_iff (b := 1 / 2 ^ 256) _ _ (by positivity), hb, toOracleComp_proveAndVerify,
    toOracleComp_prove]
  exact completeness_fixed_vcv (adaptiveCompleteness_iff_vcv.1 h) hv hcap hρ

end LeanVM

end

module

public import Theory.Executable.AdaptiveCompleteness
public import Zkvm.EndToEnd.Complete.Fixed
import Common.QueryCost

@[expose] public section

/-!
# Adaptive completeness on a fixed statement, and through a choice map

`LeanVM.completeness_fixed`: `AdaptiveCompleteness` at the adversary that outputs the statement,
the execution and the rate without a query, at `Q = 0`, where `completenessBound` is at most
`2^-256` (`Rpm.completenessBound_zero_le`, `leanvm/Proofs/zkvm/Zkvm/EndToEnd/Complete/Fixed.lean`).
`LeanVM.completeness_of_choice`: `AdaptiveCompleteness` for an adversary whose output a map turns
into a choice, its prover the honest one where the output is in scope, as the guest's adversary's
(`Statement/LeanVmGuestProver.lean`).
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

/-- **Completeness through a choice map**: an adversary of at most `Q` queries outputs `a`, which
`choice` maps to a completeness choice; where `V a` holds, `choice a` is in scope and `prover a` is
the honest prover on it. Then `V a` holds and yet `prover a` makes no proof, or the verifier rejects
it, with probability at most `completenessBound Q`: `AdaptiveCompleteness` at
`choice <$> adversary`. -/
theorem completeness_of_choice (h : AdaptiveCompleteness) {α : Type}
    {adversary : OracleComp RandomPermutationOracles α} {Q : ℕ}
    (hQ : Common.QueryCostAtMost adversary Common.permutationCallCost Q)
    (choice : α → CompletenessChoice)
    (prover : α → OracleComp RandomPermutationOracles (Option Proof)) (V : α → Prop)
    (hV : ∀ a, V a → (choice a).Valid ∧ prover a = Prover.prove queryPermutation (choice a).program
      (choice a).input (choice a).execution (choice a).ρ (2 ^ 35)) :
    Pr{let outcome ← runWithRandomPermutation do
        let a ← adversary
        let accepted ← proveAndVerify (choice a).program (choice a).input (prover a)
        return (a, accepted)}[V outcome.1 ∧ outcome.2 = false] ≤ completenessBound Q := by
  refine le_trans ?_ (h (choice <$> adversary) Q (Common.isWeightBound_map choice hQ))
  rw [adaptiveCompletenessExperiment, bind_map_left, runWithRandomPermutation_bind,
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

/-- **Completeness on a fixed statement**: the adversary that outputs the statement, the execution
and the rate without a query, at `Q = 0`, where the bound is at most `2^-256`. -/
theorem completeness_fixed (h : AdaptiveCompleteness) {program : LeanIsaProgram}
    {input : PublicInput} {execution : Execution program} {ρ : ℕ}
    (hv : ValidExecution program input execution) (hcap : execution.committedSize ≤ 2 ^ 30)
    (hρ : 1 ≤ ρ ∧ ρ ≤ 4) :
    Pr{let v ← runWithRandomPermutation (proveAndVerify program input
        (Prover.prove queryPermutation program input execution ρ (2 ^ 35)))}[v = false] ≤
      (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  have hexp : adaptiveCompletenessExperiment (pure ⟨program, input, execution, ρ⟩) =
      (fun v ↦ (⟨program, input, execution, ρ⟩, v)) <$> runWithRandomPermutation
        (proveAndVerify program input
          (Prover.prove queryPermutation program input execution ρ (2 ^ 35))) := by
    unfold adaptiveCompletenessExperiment runWithRandomPermutation
    rw [pure_bind, bind_pure_comp, simulateQ_map, StateT.run'_eq, StateT.run'_eq, StateT.run_map,
      Functor.map_map, Functor.map_map]
  have h0 := h (pure ⟨program, input, execution, ρ⟩) 0 trivial
  rw [hexp, prEvent_map] at h0
  refine le_trans (le_of_eq ?_) (h0.trans Rpm.completenessBound_zero_le)
  simp only [CompletenessChoice.Valid, hv, hcap, hρ.1, hρ.2, true_and]

end LeanVM

end

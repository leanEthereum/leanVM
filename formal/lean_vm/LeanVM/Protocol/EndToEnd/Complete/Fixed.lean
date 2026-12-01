module

public import Statement.LeanVm
import Common.Linear
import Common.QueryCost

@[expose] public section

/-!
# Completeness on a fixed statement

`LeanVM.completeness_fixed`: `Completeness` at the adversary that outputs the statement, the
execution and the rate without a query, at `Q = 0`, where `completenessBound` is at most `2^-256`
(`Rpm.completenessBound_zero_le`). The bound is below `1` for `Q ≤ 2^252`
(`Rpm.completenessBound_lt_one`). `LeanVM.completeness_of_choice`: `Completeness` for an
adversary whose output a map turns into a choice, its prover the honest one where the output is in
scope, as the guest's adversary's (`Statement/Corollaries.lean`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanVM.Rpm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open Common (RandomPermutationOracles queryPermutation two_pow_mul_inv_pow inv_two_pow_le_of_le
  inv_two_pow_add_self)

/-- The experiment's body on a choice `c` is `(c, ·)` mapped over the verdict. -/
theorem bind_return_choice_eq (c : CompletenessChoice) :
    (do
      let accepted ← proveAndVerify c.program c.input
        (Prover.prove queryPermutation c.program c.input c.execution c.ρ (2 ^ 35))
      return (c, accepted) : OracleComp RandomPermutationOracles (CompletenessChoice × Bool)) =
    (fun v ↦ (c, v)) <$> proveAndVerify c.program c.input
      (Prover.prove queryPermutation c.program c.input c.execution c.ρ (2 ^ 35)) :=
  bind_pure_comp _ _

/-- The bound where `Q + 2^52 ≤ 2^a` and `Q + 2^82 ≤ 2^b`: at most
`2^-(320 - a) + 2^-(508 - 2b)`. -/
private theorem completenessBound_le_of {Q a b : ℕ} (ha : Q + 2 ^ 52 ≤ 2 ^ a)
    (ha' : a ≤ 320) (hb : Q + 2 ^ 82 ≤ 2 ^ b) (hb' : 2 * b ≤ 508) :
    completenessBound Q ≤ (2 : ℝ≥0∞)⁻¹ ^ (320 - a) + (2 : ℝ≥0∞)⁻¹ ^ (508 - 2 * b) := by
  have ha2 : (Q + 2 ^ 52 : ℝ≥0∞) ≤ 2 ^ a := by exact_mod_cast ha
  have hb2 : (Q + 2 ^ 82 : ℝ≥0∞) ≤ 2 ^ b := by exact_mod_cast hb
  calc completenessBound Q
      ≤ (2 : ℝ≥0∞) ^ a * (2 : ℝ≥0∞)⁻¹ ^ 320 + ((2 : ℝ≥0∞) ^ b) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508 := by
        unfold completenessBound
        gcongr
    _ = (2 : ℝ≥0∞)⁻¹ ^ (320 - a) + (2 : ℝ≥0∞)⁻¹ ^ (508 - 2 * b) := by
        rw [← pow_mul, mul_comm b 2, ← two_pow_mul_inv_pow a (320 - a), Nat.add_sub_cancel' ha',
          ← two_pow_mul_inv_pow (2 * b) (508 - 2 * b), Nat.add_sub_cancel' hb']

/-- **The bound is at most `2^-256` at `Q = 0`.** -/
theorem completenessBound_zero_le : completenessBound 0 ≤ (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  refine (completenessBound_le_of (a := 52) (b := 82) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)).trans ?_
  calc (2 : ℝ≥0∞)⁻¹ ^ (320 - 52) + (2 : ℝ≥0∞)⁻¹ ^ (508 - 2 * 82)
      ≤ (2 : ℝ≥0∞)⁻¹ ^ 257 + (2 : ℝ≥0∞)⁻¹ ^ 257 :=
        add_le_add (inv_two_pow_le_of_le (by norm_num)) (inv_two_pow_le_of_le (by norm_num))
    _ = (2 : ℝ≥0∞)⁻¹ ^ 256 := inv_two_pow_add_self 256

/-- **The bound is below `1` for `Q ≤ 2^252`.** -/
theorem completenessBound_lt_one {Q : ℕ} (hQ : Q ≤ 2 ^ 252) :
    completenessBound Q < 1 := by
  have h : ∀ k ≤ 252, Q + 2 ^ k ≤ 2 ^ 253 := fun k hk ↦ by
    rw [pow_succ, mul_two]
    exact Nat.add_le_add hQ (Nat.pow_le_pow_right two_pos hk)
  refine (completenessBound_le_of (h 52 (by norm_num)) (by norm_num) (h 82 (by norm_num))
    (by norm_num)).trans_lt ?_
  calc (2 : ℝ≥0∞)⁻¹ ^ (320 - 253) + (2 : ℝ≥0∞)⁻¹ ^ (508 - 2 * 253)
      ≤ (2 : ℝ≥0∞)⁻¹ ^ 2 + (2 : ℝ≥0∞)⁻¹ ^ 2 :=
        add_le_add (inv_two_pow_le_of_le (by norm_num)) (inv_two_pow_le_of_le (by norm_num))
    _ = (2 : ℝ≥0∞)⁻¹ := (inv_two_pow_add_self 1).trans (pow_one _)
    _ < 1 := ENNReal.inv_lt_one.2 ENNReal.one_lt_two

end LeanVM.Rpm

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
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
it, with probability at most `completenessBound Q`: `Completeness` at `choice <$> adversary`. -/
theorem completeness_of_choice (h : Completeness) {α : Type}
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
  rw [completenessExperiment, bind_map_left, runWithRandomPermutation_bind,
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
theorem completeness_fixed (h : Completeness) {program : LeanIsaProgram} {input : PublicInput}
    {execution : Execution program} {ρ : ℕ} (hv : ValidExecution program input execution)
    (hcap : execution.committedSize ≤ 2 ^ 30) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) :
    Pr{let v ← runWithRandomPermutation (proveAndVerify program input
        (Prover.prove queryPermutation program input execution ρ (2 ^ 35)))}[v = false] ≤
      (2 : ℝ≥0∞)⁻¹ ^ 256 := by
  have hexp : completenessExperiment (pure ⟨program, input, execution, ρ⟩) =
      (fun v ↦ (⟨program, input, execution, ρ⟩, v)) <$> runWithRandomPermutation
        (proveAndVerify program input
          (Prover.prove queryPermutation program input execution ρ (2 ^ 35))) := by
    unfold completenessExperiment runWithRandomPermutation
    rw [pure_bind, StateT.run'_eq, StateT.run'_eq, Functor.map_map]
    refine (congrArg (fun X ↦ (fun x ↦ x.1) <$> (simulateQ lazyRandomPermutationOracles X).run [])
      (Rpm.bind_return_choice_eq ⟨program, input, execution, ρ⟩)).trans ?_
    rw [simulateQ_map, StateT.run_map, Functor.map_map]
  have h0 := h (pure ⟨program, input, execution, ρ⟩) 0 trivial
  rw [hexp, prEvent_map] at h0
  refine le_trans (le_of_eq ?_) (h0.trans Rpm.completenessBound_zero_le)
  simp only [CompletenessChoice.Valid, hv, hcap, hρ.1, hρ.2, true_and]

end LeanVM

end

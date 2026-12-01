module

public import Statement.LeanVm
import Common.Linear

@[expose] public section

/-!
# Completeness on a fixed statement

`LeanVM.completeness_fixed`: `Completeness` at the adversary that outputs the statement, the
execution and the rate without a query, at `Q = 0`, where `completenessBound` is at most `2^-256`
(`Rpm.completenessBound_zero_le`). The bound is below `1` for `Q ≤ 2^252`
(`Rpm.completenessBound_lt_one`).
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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open Common (RandomPermutationOracles queryPermutation lazyRandomPermutationOracles
  runWithRandomPermutation)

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

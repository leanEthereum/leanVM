import Common.Linear
import LeanVM.Protocol.EndToEnd.Complete.Adaptive
import LeanVMTests.Protocol.EndToEnd.Complete.Small

/-!
# Adaptive completeness, exercised

* **An adaptive adversary**: `queryingAdversary` queries `π` once and chooses its rate from the
  answer; it meets the cost hypothesis at `Q = 1` and not at `Q = 0`, so its query is counted and
  `adaptiveCompleteness_holds` applies to it at `Q = 1`. `inverseAdversary` does the same with
  `π⁻¹`.
* **The relation is satisfiable**: every choice it makes is a valid execution within the cap at a
  valid rate (the one-step trace of `Completeness.Fixture`), so the win event is not empty by its
  hypotheses.
* **The bound**: its closed form, at most `2^-256` at `Q = 0`, at most `2^-255` at `Q = 2^64`,
  below `1` at `Q = 2^100` and `Q = 2^252`, and at least `1` from `Q = 2^254`.
* **The relation to `Completeness`**, and the axioms of the end theorems.
-/

namespace LeanVMTests.Protocol.EndToEnd.Complete.Adaptive

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Rpm
open LeanVMTests.Arithmetization.Completeness.Fixture
open LeanVMTests.Protocol.EndToEnd.Complete.Small
open Common (queryPermutation two_pow_mul_inv_pow inv_two_pow_le_of_le)
open scoped ENNReal

/-! ## An adversary that queries `π` before it chooses -/

/-- The fixture's statement and execution, at rate `1` or `2` by the parity of the answer's first
lane. -/
def choiceOf (y : KeccakState) : CompletenessChoice :=
  ⟨jumpProg, badInput, badTrace, if y[0] % 2 = 0 then 1 else 2⟩

/-- Query `π` at the zero state, then choose from the answer. -/
def queryingAdversary : CompletenessAdversary :=
  choiceOf <$> queryPermutation (Vector.replicate 25 0)

/-- **One query to `π`.** -/
theorem queryingAdversary_cost :
    Common.QueryCostAtMost queryingAdversary Common.permutationCallCost 1 :=
  Common.isWeightBound_map _ (Common.isWeightBound_query _ _)

/-- **The query is counted**: the adversary does not meet the cost hypothesis at `Q = 0`. -/
theorem not_queryingAdversary_cost_zero :
    ¬ Common.QueryCostAtMost queryingAdversary Common.permutationCallCost 0 := by
  intro h
  unfold queryingAdversary queryPermutation at h
  rw [← bind_pure_comp, Common.isWeightBound_query_bind_iff] at h
  exact absurd h.1 (by decide)

/-- **The choice depends on the answer**: two answers give two rates. -/
example : (choiceOf (Vector.replicate 25 0)).ρ ≠ (choiceOf (Vector.replicate 25 1)).ρ := by
  decide

/-- Query `π⁻¹` at the zero state, then choose from the answer. -/
def inverseAdversary : CompletenessAdversary :=
  choiceOf <$>
    liftM (Common.RandomPermutationOracles.query (.inr (.inverse (Vector.replicate 25 0))))

/-- **One query to `π⁻¹`.** -/
theorem inverseAdversary_cost :
    Common.QueryCostAtMost inverseAdversary Common.permutationCallCost 1 :=
  Common.isWeightBound_map _ (Common.isWeightBound_query _ _)

/-- **The query is counted**: the adversary does not meet the cost hypothesis at `Q = 0`. -/
theorem not_inverseAdversary_cost_zero :
    ¬ Common.QueryCostAtMost inverseAdversary Common.permutationCallCost 0 := by
  intro h
  unfold inverseAdversary at h
  rw [← bind_pure_comp, Common.isWeightBound_query_bind_iff] at h
  exact absurd h.1 (by decide)

/-- **Every choice is in the relation**: a valid execution within the cap, at a valid rate. -/
theorem choiceOf_valid (y : KeccakState) :
    ValidExecution (choiceOf y).program (choiceOf y).input (choiceOf y).execution ∧
      (choiceOf y).execution.committedSize ≤ 2 ^ 30 ∧ 1 ≤ (choiceOf y).ρ ∧ (choiceOf y).ρ ≤ 4 := by
  refine ⟨badTrace_valid, badTrace_budget, ?_, ?_⟩ <;>
    simp only [choiceOf] <;> split <;> decide

/-- The end theorem at the adaptive adversary. -/
example :
    Pr{let outcome ← adaptiveCompletenessExperiment queryingAdversary fun choice ↦
        Prover.prove queryPermutation choice.program choice.input choice.execution choice.ρ
          (2 ^ 35)}[
        ValidExecution outcome.1.program outcome.1.input outcome.1.execution ∧
          outcome.1.execution.committedSize ≤ 2 ^ 30 ∧ 1 ≤ outcome.1.ρ ∧ outcome.1.ρ ≤ 4 ∧
          outcome.2 = false] ≤
      adaptiveCompletenessBound 1 :=
  adaptiveCompleteness_holds queryingAdversary 1 queryingAdversary_cost

example :
    Pr{let outcome ← adaptiveCompletenessExperiment inverseAdversary fun choice ↦
        Prover.prove queryPermutation choice.program choice.input choice.execution choice.ρ
          (2 ^ 35)}[
        ValidExecution outcome.1.program outcome.1.input outcome.1.execution ∧
          outcome.1.execution.committedSize ≤ 2 ^ 30 ∧ 1 ≤ outcome.1.ρ ∧ outcome.1.ρ ≤ 4 ∧
          outcome.2 = false] ≤
      adaptiveCompletenessBound 1 :=
  adaptiveCompleteness_holds inverseAdversary 1 inverseAdversary_cost

/-! ## The bound -/

/-- The closed form. -/
example (Q : ℕ) : adaptiveCompletenessBound Q =
    (Q + 2 ^ 52 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 320 + (Q + 2 ^ 82 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508 :=
  rfl

example : adaptiveCompletenessBound 0 ≤ (2 : ℝ≥0∞)⁻¹ ^ 256 := adaptiveCompletenessBound_zero_le

/-- **At `2^64` queries the bound is at most `2^-255`**: `2^-256 + 2^-268` from the first
term, at most `2^-342` from the second. -/
theorem bound_two_pow_64 : adaptiveCompletenessBound (2 ^ 64) ≤ (2 : ℝ≥0∞)⁻¹ ^ 255 := by
  have h83 : ((2 ^ 64 : ℕ) + 2 ^ 82 : ℝ≥0∞) ≤ 2 ^ 83 := by exact_mod_cast (by norm_num : _ ≤ _)
  have e : ∀ a b c : ℕ, a + b = c → (2 : ℝ≥0∞) ^ a * (2 : ℝ≥0∞)⁻¹ ^ c = (2 : ℝ≥0∞)⁻¹ ^ b :=
    fun a b _ h ↦ h ▸ two_pow_mul_inv_pow a b
  calc adaptiveCompletenessBound (2 ^ 64)
      ≤ (2 : ℝ≥0∞) ^ 64 * (2 : ℝ≥0∞)⁻¹ ^ 320 + (2 : ℝ≥0∞) ^ 52 * (2 : ℝ≥0∞)⁻¹ ^ 320 +
          ((2 : ℝ≥0∞) ^ 83) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508 := by
        unfold adaptiveCompletenessBound
        rw [Nat.cast_pow, Nat.cast_ofNat, add_mul]
        gcongr
        exact_mod_cast h83
    _ = (2 : ℝ≥0∞)⁻¹ ^ 256 + (2 : ℝ≥0∞)⁻¹ ^ 268 + (2 : ℝ≥0∞)⁻¹ ^ 342 := by
        rw [e 64 256 320 (by norm_num), e 52 268 320 (by norm_num), ← pow_mul,
          e 166 342 508 (by norm_num)]
    _ ≤ (2 : ℝ≥0∞)⁻¹ ^ 256 + (2 : ℝ≥0∞)⁻¹ ^ 257 + (2 : ℝ≥0∞)⁻¹ ^ 257 :=
        add_le_add (add_le_add le_rfl (inv_two_pow_le_of_le (by norm_num)))
          (inv_two_pow_le_of_le (by norm_num))
    _ = (2 : ℝ≥0∞)⁻¹ ^ 255 := by
        rw [add_assoc, inv_two_pow_add_self, inv_two_pow_add_self]

example : adaptiveCompletenessBound (2 ^ 100) < 1 :=
  adaptiveCompletenessBound_lt_one (by norm_num)

example : adaptiveCompletenessBound (2 ^ 252) < 1 :=
  adaptiveCompletenessBound_lt_one le_rfl

/-- **From `2^254` queries the bound is at least `1`**: the stated range is within a factor of
`4` of where the bound stops saying anything. -/
theorem one_le_bound_of_two_pow_254_le {Q : ℕ} (hQ : 2 ^ 254 ≤ Q) :
    1 ≤ adaptiveCompletenessBound Q := by
  refine le_add_left (Common.one_le_mul_inv_two_pow ?_)
  calc (2 : ℝ≥0∞) ^ 508 = ((2 : ℝ≥0∞) ^ 254) ^ 2 := by rw [← pow_mul]
    _ ≤ ((Q : ℝ≥0∞) + 2 ^ 82) ^ 2 :=
        pow_le_pow_left₀ bot_le (le_trans (by exact_mod_cast hQ) le_self_add) 2

/-! ## The relation to `Completeness`, and the axioms -/

example : Completeness := completeness_of_adaptiveCompleteness adaptiveCompleteness_holds

/-- info: 'LeanVM.adaptiveCompleteness_holds' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.adaptiveCompleteness_holds

/-- info: 'LeanVM.completeness_of_adaptiveCompleteness' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.completeness_of_adaptiveCompleteness

end LeanVMTests.Protocol.EndToEnd.Complete.Adaptive

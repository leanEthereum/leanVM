import Common.Linear
import LeanVM.Protocol.EndToEnd.Complete.Rpm
import LeanVM.Protocol.EndToEnd.Complete.Fixed
import LeanVMTests.Protocol.EndToEnd.Complete.Small
import LeanVM.Protocol.ExperimentRpm

/-!
# Completeness, exercised

* **An adaptive adversary**: `oneQuery q` queries `π` or `π⁻¹` once and chooses its rate from the
  answer. It meets the cost hypothesis at `Q = 1` and not at `Q = 0`, so its query is counted, and
  `completeness_holds` applies to it at `Q = 1`.
* **The event is satisfiable**: every choice it makes is in scope (the one-step trace of
  `Completeness.Fixture`).
* **The bound**: its closed form, at most `2^-255` at `Q = 2^64`, below `1` at `Q = 2^252`, and at
  least `1` from `Q = 2^254`.
* **The statement's form**: the same adversary in the statement's model (`oneQueryRpm`) meets the
  statement's cost hypothesis at `Q = 1`, `Completeness` applies to it, and the statement's bound in
  `Rat` is below `1` at `Q = 2^252`.
-/

namespace LeanVMTests.Protocol.EndToEnd.Complete.Rpm

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Rpm
open LeanVMTests.Arithmetization.Completeness.Fixture
open LeanVMTests.Protocol.EndToEnd.Complete.Small
open Common (PermutationQuery two_pow_mul_inv_pow inv_two_pow_le_of_le inv_two_pow_add_self)
open scoped ENNReal

/-! ## An adversary that queries the permutation before it chooses -/

/-- The fixture's statement and execution, at rate `1` or `2` by the parity of the answer's first
lane. -/
def choiceOf (y : KeccakState) : CompletenessChoice :=
  ⟨jumpProg, badInput, badTrace, if y[0] % 2 = 0 then 1 else 2⟩

/-- Query `π` or `π⁻¹` once, at `q`, then choose from the answer. -/
def oneQuery (q : PermutationQuery KeccakState) : CompletenessAdversaryVcv :=
  choiceOf <$> liftM (Common.RandomPermutationOracles.query (.inr q))

/-- **One query.** -/
theorem oneQuery_cost (q : PermutationQuery KeccakState) :
    Common.QueryCostAtMost (oneQuery q) Common.permutationCallCost 1 :=
  Common.isWeightBound_map _ (Common.isWeightBound_query _ _)

/-- **The query is counted**: the adversary does not meet the cost hypothesis at `Q = 0`. -/
theorem not_oneQuery_cost_zero (q : PermutationQuery KeccakState) :
    ¬ Common.QueryCostAtMost (oneQuery q) Common.permutationCallCost 0 := by
  intro h
  unfold oneQuery at h
  rw [← bind_pure_comp, Common.isWeightBound_query_bind_iff] at h
  exact Nat.not_succ_le_zero 0 h.1

/-- **The choice depends on the answer**: two answers give two rates. -/
example : (choiceOf (Vector.replicate 25 0)).ρ ≠ (choiceOf (Vector.replicate 25 1)).ρ := by
  decide

/-- **Every choice is in scope.** -/
theorem choiceOf_valid (y : KeccakState) : (choiceOf y).Valid := by
  refine ⟨badTrace_valid, badTrace_budget, ?_, ?_⟩ <;>
    simp only [choiceOf] <;> split <;> decide

/-- The end theorem at the adversary, for a query to `π` or to `π⁻¹`. -/
example (q : PermutationQuery KeccakState) :
    Pr{let outcome ← completenessExperimentVcv (oneQuery q)}[outcome.1.Valid ∧ outcome.2 = false] ≤
      completenessBoundVcv 1 :=
  completeness_holds (oneQuery q) 1 (oneQuery_cost q)

/-! ## The bound -/

/-- The closed form. -/
example (Q : ℕ) : completenessBoundVcv Q =
    (Q + 2 ^ 52 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 320 + (Q + 2 ^ 82 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508 :=
  rfl

/-- **At `2^64` queries the bound is at most `2^-255`**: `2^-256 + 2^-268` from the first
term, at most `2^-342` from the second. -/
theorem bound_two_pow_64 : completenessBoundVcv (2 ^ 64) ≤ (2 : ℝ≥0∞)⁻¹ ^ 255 := by
  have h83 : ((2 ^ 64 : ℕ) + 2 ^ 82 : ℝ≥0∞) ≤ 2 ^ 83 := by exact_mod_cast (by norm_num : _ ≤ _)
  have e : ∀ a b c : ℕ, a + b = c → (2 : ℝ≥0∞) ^ a * (2 : ℝ≥0∞)⁻¹ ^ c = (2 : ℝ≥0∞)⁻¹ ^ b :=
    fun a b _ h ↦ h ▸ two_pow_mul_inv_pow a b
  calc completenessBoundVcv (2 ^ 64)
      ≤ (2 : ℝ≥0∞) ^ 64 * (2 : ℝ≥0∞)⁻¹ ^ 320 + (2 : ℝ≥0∞) ^ 52 * (2 : ℝ≥0∞)⁻¹ ^ 320 +
          ((2 : ℝ≥0∞) ^ 83) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 508 := by
        unfold completenessBoundVcv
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

example : completenessBoundVcv (2 ^ 252) < 1 :=
  completenessBound_lt_one le_rfl

/-- **From `2^254` queries the bound is at least `1`**: the stated range is within a factor of
`4` of where the bound stops saying anything. -/
theorem one_le_bound_of_two_pow_254_le {Q : ℕ} (hQ : 2 ^ 254 ≤ Q) :
    1 ≤ completenessBoundVcv Q := by
  refine le_add_left (Common.one_le_mul_inv_two_pow ?_)
  calc (2 : ℝ≥0∞) ^ 508 = ((2 : ℝ≥0∞) ^ 254) ^ 2 := by rw [← pow_mul]
    _ ≤ ((Q : ℝ≥0∞) + 2 ^ 82) ^ 2 :=
        pow_le_pow_left₀ bot_le (le_trans (by exact_mod_cast hQ) le_self_add) 2

/-! ## The statement's form -/

/-- `oneQuery` in the statement's model: query `π` at `x`, then choose from the answer. -/
def oneQueryRpm (x : KeccakState) : CompletenessAdversary :=
  choiceOf <$> (Rpm.Comp.ask (Rpm.Query.forward x) : Rpm.RpmComp KeccakState)

/-- **One query**, at the statement's cost. -/
theorem oneQueryRpm_cost (x : KeccakState) :
    (oneQueryRpm x).QueryCostAtMost Rpm.permutationCallCost 1 := by
  show Rpm.Comp.QueryCostAtMost _ (.query (Rpm.Query.forward x) fun r ↦ .pure (choiceOf r)) 1
  simp [Rpm.Comp.QueryCostAtMost, Rpm.permutationCallCost]

open Classical in
/-- The statement's end theorem at the adversary. -/
example (x : KeccakState) :
    Rpm.Pr (Rpm.run (completenessExperiment (oneQueryRpm x)))
        (fun outcome ↦ outcome.1.Valid ∧ outcome.2 = false) ≤ completenessBound 1 :=
  completeness_of_vcv completeness_holds (oneQueryRpm x) 1 (oneQueryRpm_cost x)

set_option exponentiation.threshold 512 in
/-- The statement's bound, below `1` at `2^252` queries. -/
example : completenessBound (2 ^ 252) < 1 := by
  unfold completenessBound
  norm_num

end LeanVMTests.Protocol.EndToEnd.Complete.Rpm

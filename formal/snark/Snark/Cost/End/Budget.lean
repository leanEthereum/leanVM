module

public import Cost.Output
public import Snark.Cost.InputBound
public import Snark.Statement.CostMachine
public import Snark.Cost.Lang

/-!
# The end budgets on the RAM

The algebra of the end budgets on the RAM: given its function `0`'s price bound, a compiled
program's whole RAM price (that run and `Price.io`) fits its budget (the statement's
`leanVmKnowledgeExtractorBudget` for the extractor, `guestWitnessDecoderBudget` (`decoderBudget`)
for the decoder), and its heap stays below `heapCap`.

* extractor: function `0` within `extractorPriceBound μ N` (the descent and the stack
  `135168·μ²·2^μ`, the run, the words and the seed `5242880·2^μ`, `147456` a permutation query),
  on an input of at most `inputBoundAt μ N` numbers (the program's `2^ℓ` instructions within the
  stack, `ℓ ≤ μ`) and an output of at most `2·2^μ + 2` (the memory within the stack);
* decoder: `Guest/Cost/End/Budget.lean`.
-/

namespace LeanVM.Ram.End

open LeanVM.Ram.Lang (MachineProgram)
open LeanVM.Semantics

@[expose] public section

/-! ## The budgets -/

/-- **The compiled extractor's price bound**: its function `0`, at a stack of `2^μ` and `N`
permutation queries. -/
def extractorPriceBound (μ N : ℕ) : ℕ :=
  2 ^ 34 + 135168 * (μ ^ 2 * 2 ^ μ) + 5242880 * 2 ^ μ + 147456 * N

/-! ## Arithmetic -/

/-- The prelude's price but per number: the static cells and `16A + 16`. -/
theorem preludePrice_eq (P : MachineProgram) :
    preludePrice (layoutOf P) A = (layoutOf P).heapBase + 16 * A := by
  simp only [preludePrice, layoutOf_heapBase, layoutOf_jtBase, layoutOf_tagBase,
    layoutOf_poolBase, regEnd]
  omega

/-- **The heap stays below `heapCap`** on an input and a price below `2^160`. -/
theorem heapBound_le {P : MachineProgram} {n c : ℕ}
    (hL : (layoutOf P).heapBase + (layoutOf P).maxFrame < 2 ^ 24) (hn : n ≤ 2 ^ 160)
    (hc : c ≤ 2 ^ 160) : heapBound P n c ≤ heapCap := by
  have h := Nat.mul_le_mul (show (layoutOf P).maxFrame + 2 ≤ 2 ^ 25 by omega)
    (show c + 1 ≤ 2 ^ 161 by omega)
  unfold heapBound
  rw [heapCap, A]
  omega

/-! ## The extractor -/

/-- `2^μ` is at most `μ²·2^μ / 49` past `μ = 6`, at most `64` before. -/
theorem two_pow_le_sq_mul (μ : ℕ) : 49 * 2 ^ μ ≤ μ ^ 2 * 2 ^ μ ∨ 2 ^ μ ≤ 64 := by
  rcases Nat.lt_or_ge μ 7 with h | h
  · exact .inr ((Nat.pow_le_pow_right (by norm_num) (by omega : μ ≤ 6)).trans (by norm_num))
  · exact .inl (Nat.mul_le_mul_right _ (by nlinarith))

/-- **The extractor's RAM price within its budget**: function `0`'s run within
`extractorPriceBound μ N`, and `Price.io`, on an input of at most `inputBoundAt μ N` numbers and an
output of at most `2·2^μ + 2`. -/
theorem extractor_total_le {P : MachineProgram} {μ N n o c : ℕ}
    (hL : (layoutOf P).heapBase < 2 ^ 24) (hc : c ≤ extractorPriceBound μ N)
    (hn : n ≤ inputBoundAt μ N) (ho : o ≤ 2 * 2 ^ μ + 2) :
    c + Price.io P n o ≤ CostMachine.leanVmKnowledgeExtractorBudget μ N := by
  have hM := two_pow_le_sq_mul μ
  have hq : μ ^ 2 * 2 ^ (μ + 18) = μ ^ 2 * 2 ^ μ * 262144 := by rw [pow_add]; ring
  unfold CostMachine.leanVmKnowledgeExtractorBudget extractorPriceBound Price.io inputBoundAt at *
  rw [hq, preludePrice_eq, A]
  generalize μ ^ 2 * 2 ^ μ = Q at *
  generalize 2 ^ μ = M at *
  omega

/-- The budget is below `2^160` at a stack of at most `2^30` and at most `2^128` queries. -/
theorem extractorBudget_lt {μ N : ℕ} (hμ : μ ≤ 30) (hN : N ≤ 2 ^ 128) :
    CostMachine.leanVmKnowledgeExtractorBudget μ N ≤ 2 ^ 160 := by
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left hμ 2)
    (Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show μ + 18 ≤ 48 by omega))
  unfold CostMachine.leanVmKnowledgeExtractorBudget
  omega

/-- **The extractor's heap stays below `heapCap`**: an input of at most `inputBoundAt μ N`
numbers, a price within the budget, `μ ≤ 30`, at most `2^128` queries. -/
theorem extractor_heap_le {P : MachineProgram} {μ N n c : ℕ}
    (hL : (layoutOf P).heapBase + (layoutOf P).maxFrame < 2 ^ 24) (hμ : μ ≤ 30)
    (hN : N ≤ 2 ^ 128) (hn : n ≤ inputBoundAt μ N)
    (hc : c ≤ CostMachine.leanVmKnowledgeExtractorBudget μ N) :
    heapBound P n c ≤ heapCap := by
  have hM : 2 ^ μ ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hμ
  unfold inputBoundAt at hn
  exact heapBound_le hL (by omega) (hc.trans (extractorBudget_lt hμ hN))

end

end LeanVM.Ram.End

module

public import LeanVM.Ram.Output
public import LeanVM.Ram.InputBound
public import Statement.LeanVmGuest

/-!
# The end budgets on the RAM

The algebra of the end budgets on the RAM: given its function `0`'s price bound, a compiled
program's whole RAM price (that run and `Price.io`) fits its budget (the statement's
`leanVmKnowledgeExtractorBudget` for the extractor, `decoderBudget`, within the statement's, for
the decoder), and its heap stays below `heapCap`.

* extractor: function `0` within `extractorPriceBound μ N` (the descent and the stack
  `135168·μ²·2^μ`, the run, the words and the seed `5242880·2^μ`, `147456` a permutation query),
  on an input of at most `inputBoundAt μ N` numbers (the program's `2^ℓ` instructions within the
  stack, `ℓ ≤ μ`) and an output of at most `2·2^μ + 2` (the memory within the stack);
* decoder: the parts' bounds `Dec.*` (`parse·n`, core `coreStep·S + coreWord·2^κ + coreConst`,
  `flat·o`), on an input of at most `6291459 + 2·2^κ` numbers and an output of at most
  `outBound` (`2189305 + 697·2^κ`).
-/

namespace LeanVM.Ram.End

open LeanVM.Cost (MachineProgram)
open LeanVM.Semantics

@[expose] public section

/-! ## The budgets -/

/-- **The guest decoder's budget** at `steps` steps and a memory of `2^κ` words. -/
def decoderBudget (steps κ : ℕ) : ℕ := (steps + 2 ^ κ + 2 ^ 22) * 2 ^ 18

/-- **The compiled extractor's price bound**: its function `0`, at a stack of `2^μ` and `N`
permutation queries. -/
def extractorPriceBound (μ N : ℕ) : ℕ :=
  2 ^ 34 + 135168 * (μ ^ 2 * 2 ^ μ) + 5242880 * 2 ^ μ + 147456 * N

/-! ## The decoder's parts -/

namespace Dec

/-- The flat reader, per input number. -/
abbrev parse : ℕ := 212
/-- The core, per step: the replay and the entries filed. -/
abbrev coreStep : ℕ := 2 ^ 17
/-- The core, per memory word: the address table and the witness read at counts `2^κ`. -/
abbrev coreWord : ℕ := 2 ^ 17
/-- The core's constant: the frame lookups, the program's parse, the tables, the entry. -/
abbrev coreConst : ℕ := 2 ^ 39
/-- The flattening, per output number. -/
abbrev flat : ℕ := 46

/-- The core's price bound. -/
def core (steps κ : ℕ) : ℕ := coreStep * steps + coreWord * 2 ^ κ + coreConst

end Dec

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
    c + Price.io P n o ≤ Machine.leanVmKnowledgeExtractorBudget μ N := by
  have hM := two_pow_le_sq_mul μ
  have hq : μ ^ 2 * 2 ^ (μ + 18) = μ ^ 2 * 2 ^ μ * 262144 := by rw [pow_add]; ring
  unfold Machine.leanVmKnowledgeExtractorBudget extractorPriceBound Price.io inputBoundAt at *
  rw [hq, preludePrice_eq, A]
  generalize μ ^ 2 * 2 ^ μ = Q at *
  generalize 2 ^ μ = M at *
  omega

/-- The budget is below `2^160` at a stack of at most `2^30` and at most `2^128` queries. -/
theorem extractorBudget_lt {μ N : ℕ} (hμ : μ ≤ 30) (hN : N ≤ 2 ^ 128) :
    Machine.leanVmKnowledgeExtractorBudget μ N ≤ 2 ^ 160 := by
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left hμ 2)
    (Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show μ + 18 ≤ 48 by omega))
  unfold Machine.leanVmKnowledgeExtractorBudget
  omega

/-- **The extractor's heap stays below `heapCap`**: an input of at most `inputBoundAt μ N`
numbers, a price within the budget, `μ ≤ 30`, at most `2^128` queries. -/
theorem extractor_heap_le {P : MachineProgram} {μ N n c : ℕ}
    (hL : (layoutOf P).heapBase + (layoutOf P).maxFrame < 2 ^ 24) (hμ : μ ≤ 30)
    (hN : N ≤ 2 ^ 128) (hn : n ≤ inputBoundAt μ N)
    (hc : c ≤ Machine.leanVmKnowledgeExtractorBudget μ N) :
    heapBound P n c ≤ heapCap := by
  have hM : 2 ^ μ ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hμ
  unfold inputBoundAt at hn
  exact heapBound_le hL (by omega) (hc.trans (extractorBudget_lt hμ hN))

/-! ## The decoder -/

/-- **The decoder's RAM price within its budget**: function `0`'s run within the parse's,
the core's and the flattening's prices, and `Price.io`, on an input of at most
`6291459 + 2·2^κ` numbers and an output of at most `2189305 + 697·2^κ` (`Flat.outBound`). -/
theorem decoder_total_le {P : MachineProgram} {steps κ n o c cp cc cf : ℕ}
    (hL : (layoutOf P).heapBase < 2 ^ 24) (hc : c ≤ cp + cc + cf) (hp : cp ≤ Dec.parse * n)
    (hcore : cc ≤ Dec.core steps κ) (hf : cf ≤ Dec.flat * o) (hn : n ≤ 6291459 + 2 * 2 ^ κ)
    (ho : o ≤ 2189305 + 697 * 2 ^ κ) :
    c + Price.io P n o ≤ decoderBudget steps κ := by
  unfold decoderBudget Price.io Dec.core Dec.parse Dec.flat Dec.coreStep Dec.coreWord
    Dec.coreConst at *
  rw [preludePrice_eq, A]
  generalize 2 ^ κ = M at *
  omega

/-- **The decoder's heap stays below `heapCap`**: a memory of at most `2^30` words, fewer than
`2^128` steps, a price within the budget. -/
theorem decoder_heap_le {P : MachineProgram} {steps κ n c : ℕ}
    (hL : (layoutOf P).heapBase + (layoutOf P).maxFrame < 2 ^ 24) (hκ : κ ≤ 30)
    (hs : steps < 2 ^ 128) (hn : n ≤ 6291459 + 2 * 2 ^ κ) (hc : c ≤ decoderBudget steps κ) :
    heapBound P n c ≤ heapCap := by
  have hM : 2 ^ κ ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  have hb : decoderBudget steps κ ≤ (2 ^ 128 + 2 ^ 30 + 2 ^ 22) * 2 ^ 18 :=
    Nat.mul_le_mul_right _ (by omega)
  exact heapBound_le hL (by omega) (hc.trans (hb.trans (by norm_num)))

/-- **The budget is within the statement's.** -/
theorem decoderBudget_le_statement {prog : Semantics.LeanIsaProgram} (t : Execution prog) :
    decoderBudget t.stepCount t.logMemorySize ≤ Node.guestWitnessDecoderBudget t := by
  unfold decoderBudget Node.guestWitnessDecoderBudget
  exact Nat.mul_le_mul_left _ (by omega)

end

end LeanVM.Ram.End

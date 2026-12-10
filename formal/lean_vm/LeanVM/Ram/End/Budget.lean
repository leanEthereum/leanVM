module

public import LeanVM.Ram.Output
public import LeanVM.Ram.InputBound
public import Statement.LeanVmGuest

/-!
# The end budgets on the RAM

The algebra of the end budgets on the RAM: given its function `0`'s price bound, a compiled
program's whole RAM price (that run and `Price.io`) fits its budget (the statement's
`leanVmKnowledgeExtractorBudget` for the extractor, `guestWitnessDecoderBudget` (`decoderBudget`)
for the decoder), and its heap stays below `heapCap`.

* extractor: function `0` within `extractorPriceBound μ N` (the descent and the stack
  `1742500·μ·2^μ` on the deployed table, the run, the words and the seed `5451724·2^μ`, `196608`
  a permutation query), at a stack of at least `2^16` (so `2^μ ≤ μ·2^μ / 16`), on an input of at
  most `inputBoundAt μ N` numbers (the program's `2^ℓ` instructions within the stack, `ℓ ≤ μ`) and
  an output of at most `22·2^μ + 3` (the memory and the hinted values, one a `KECCAK` table row, within the stack);
* decoder: the parts' bounds `Dec.*` (`parse·n`, core `coreStep·S + coreRow·R + coreWord·2^κ +
  coreConst`, `flat·o`), on an input of at most `6815748 + 2·2^κ + 20·R` numbers (`R` the hinted values,
  `20` numbers each) and an output of at most
  `outBound` (`11726491 + 12040·2^κ`); the constants are the proved ones
  (`Ram/Price/Decoder/LinkTotal.lean`), rounded up.
-/

namespace LeanVM.Ram.End

open LeanVM.Ram.Lang (MachineProgram)
open LeanVM.Semantics

@[expose] public section

/-! ## The budgets -/

/-- **The guest decoder's budget** at `steps` steps, `rows` hinted values of `KECCAK` steps and a
memory of `2^κ` words. -/
def decoderBudget (steps rows κ : ℕ) : ℕ := 2 ^ 18 * (steps + rows) + 2 ^ 24 * 2 ^ κ + 2 ^ 36

/-- **The compiled extractor's price bound**: its function `0`, at a stack of `2^μ` and `N`
permutation queries. -/
def extractorPriceBound (μ N : ℕ) : ℕ :=
  2 ^ 34 + 2 ^ 33 + 1742500 * (μ * 2 ^ μ) + 5451724 * 2 ^ μ + 196608 * N

/-! ## The decoder's parts -/

namespace Dec

/-- The flat reader, per input number. -/
abbrev parse : ℕ := 1100
/-- The core, per step: a state filed and stepped. -/
abbrev coreStep : ℕ := 2 ^ 18
/-- The core, per hinted value: filed in the values' index. -/
abbrev coreRow : ℕ := 30000
/-- The core, per memory word: the lane table and the readers at counts `2^κ`. -/
abbrev coreWord : ℕ := 7150000
/-- The core's constant: the baby-step tables, the children's proofs, the tables, the entry, the
program's `KECCAK` instructions read, the positions as `pc`s. -/
abbrev coreConst : ℕ := 46700000000
/-- The flattening, per output number. -/
abbrev flat : ℕ := 600

/-- The core's price bound. -/
def core (steps rows κ : ℕ) : ℕ := coreStep * steps + coreRow * rows + coreWord * 2 ^ κ + coreConst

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

/-- **The extractor's RAM price within its budget**: function `0`'s run within
`extractorPriceBound μ N`, and `Price.io`, at a stack of at least `2^16`, on an input of at most
`inputBoundAt μ N` numbers and an output of at most `22·2^μ + 3`. -/
theorem extractor_total_le {P : MachineProgram} {μ N n o c : ℕ}
    (hL : (layoutOf P).heapBase < 2 ^ 24) (hμ : 16 ≤ μ) (hc : c ≤ extractorPriceBound μ N)
    (hn : n ≤ inputBoundAt μ N) (ho : o ≤ 22 * 2 ^ μ + 3) :
    c + Price.io P n o ≤ CostMachine.leanVmKnowledgeExtractorBudget μ N := by
  have hM : 16 * 2 ^ μ ≤ μ * 2 ^ μ := Nat.mul_le_mul_right _ hμ
  have hq : μ * 2 ^ (μ + 21) = μ * 2 ^ μ * 2097152 := by rw [pow_add]; ring
  unfold CostMachine.leanVmKnowledgeExtractorBudget extractorPriceBound Price.io inputBoundAt at *
  rw [hq, preludePrice_eq, A]
  generalize μ * 2 ^ μ = Q at *
  generalize 2 ^ μ = M at *
  omega

/-- The budget is below `2^160` at a stack of at most `2^30` and at most `2^128` queries. -/
theorem extractorBudget_lt {μ N : ℕ} (hμ : μ ≤ 30) (hN : N ≤ 2 ^ 128) :
    CostMachine.leanVmKnowledgeExtractorBudget μ N ≤ 2 ^ 160 := by
  have h := Nat.mul_le_mul hμ
    (Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show μ + 21 ≤ 51 by omega))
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

/-! ## The decoder -/

/-- **The decoder's RAM price within its budget**: function `0`'s run within the parse's,
the core's and the flattening's prices, and `Price.io`, on an input of at most
`6815748 + 2·2^κ + 20·rows` numbers and an output of at most `11726491 + 12040·2^κ`
(`outBound`). -/
theorem decoder_total_le {P : MachineProgram} {steps rows κ n o c cp cc cf : ℕ}
    (hL : (layoutOf P).heapBase < 2 ^ 24) (hc : c ≤ cp + cc + cf) (hp : cp ≤ Dec.parse * n)
    (hcore : cc ≤ Dec.core steps rows κ) (hf : cf ≤ Dec.flat * o)
    (hn : n ≤ 6815748 + 2 * 2 ^ κ + 20 * rows) (ho : o ≤ 11726491 + 12040 * 2 ^ κ) :
    c + Price.io P n o ≤ decoderBudget steps rows κ := by
  unfold decoderBudget Price.io Dec.core Dec.parse Dec.flat Dec.coreStep Dec.coreRow Dec.coreWord
    Dec.coreConst at *
  rw [preludePrice_eq, A]
  generalize 2 ^ κ = M at *
  omega

/-- **The decoder's heap stays below `heapCap`**: a memory of at most `2^30` words, fewer than
`2^128` steps, at most `2^30` rows, a price within its budget. -/
theorem decoder_heap_le {P : MachineProgram} {steps rows κ n c : ℕ}
    (hL : (layoutOf P).heapBase + (layoutOf P).maxFrame < 2 ^ 24) (hκ : κ ≤ 30)
    (hs : steps < 2 ^ 128) (hr : rows ≤ 2 ^ 30) (hn : n ≤ 6815748 + 2 * 2 ^ κ + 20 * rows)
    (hc : c ≤ decoderBudget steps rows κ) :
    heapBound P n c ≤ heapCap := by
  have hM : 2 ^ κ ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  have hb : decoderBudget steps rows κ ≤ 2 ^ 160 := by
    unfold decoderBudget
    omega
  exact heapBound_le hL (by omega) (hc.trans hb)

/-- **The budget is the statement's.** -/
theorem decoderBudget_le_statement {prog : Semantics.LeanIsaProgram} (t : Execution prog) :
    decoderBudget t.stepCount t.keccakFree.length t.logMemorySize ≤
      Node.guestWitnessDecoderBudget t :=
  le_rfl

end

end LeanVM.Ram.End

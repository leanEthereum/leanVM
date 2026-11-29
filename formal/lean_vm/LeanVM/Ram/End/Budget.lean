module

public import LeanVM.Ram.Output
public import Statement.LeanVmGuest

/-!
# The end budgets on the RAM (draft)

**DRAFT** target budgets for the one-machine extractor and decoder, `extractorBudget` and
`decoderBudget`, kept here until the statement takes them (`Statement/` is unchanged), and their
algebra: given the components' price bounds, a compiled program's whole RAM price (its function
`0`'s run and `Price.io`) fits the draft budget, its heap stays below `heapCap`, and the draft
budget is within the statement's.

A compiled flat program's function `0` parses its input of `n` numbers, runs the core, flattens
its output of `o` numbers. Each part's price bound is a named constant below (`Ext.*`, `Dec.*`):
the components must prove theirs within them.

* extractor: `parse·n`, core `coreQuad·μ²·2^μ + coreQuery·N + coreConst`, `flat·o`, on an input
  of at most `inputBoundAt μ N` numbers (the program's `2^ℓ` instructions within the stack,
  `ℓ ≤ μ`) and an output of at most `2·2^μ + 2` (the memory within the stack);
* decoder: `parse·n`, core `coreStep·S + coreWord·2^κ + coreConst`, `flat·o`, on an input of at
  most `6291459 + 2·2^κ` numbers and an output of at most `outBound` (`2189305 + 697·2^κ`).
-/

namespace LeanVM.Ram.End

open LeanVM.Cost (MachineProgram)
open LeanVM.Semantics

@[expose] public section

/-! ## The draft budgets -/

/-- **DRAFT: the extractor's budget** at a stack of `2^μ` and `N` permutation queries. -/
def extractorBudget (μ N : ℕ) : ℕ := 2 ^ 32 + μ ^ 2 * 2 ^ (μ + 12) + 2 ^ 13 * N

/-- **DRAFT: the guest decoder's budget** at `steps` steps and a memory of `2^κ` words. -/
def decoderBudget (steps κ : ℕ) : ℕ := (steps + 2 ^ κ + 2 ^ 22) * 2 ^ 18

/-- The extractor's input bound at a program of at most `2^μ` instructions: `Ram.inputBound N`
with the program's `12·2^30` at `12·2^μ`. -/
def inputBoundAt (μ N : ℕ) : ℕ := 51 * N + 12 * 2 ^ μ + 509026

/-! ## The components' prices -/

namespace Ext

/-- The flat reader, per input number. -/
abbrev parse : ℕ := 64
/-- The core, per `μ²·2^μ`: the descent and everything in the stack's size. -/
abbrev coreQuad : ℕ := 2 ^ 11
/-- The core, per permutation query: the transcript's tables. -/
abbrev coreQuery : ℕ := 2 ^ 12
/-- The core's constant: the replay, the decoders' tables, the entry. -/
abbrev coreConst : ℕ := 2 ^ 31
/-- The flattening, per output number. -/
abbrev flat : ℕ := 17

/-- The core's price bound. -/
def core (μ N : ℕ) : ℕ := coreQuad * (μ ^ 2 * 2 ^ μ) + coreQuery * N + coreConst

end Ext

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

/-- `2^μ` is at most `μ²·2^μ + 1`. -/
theorem two_pow_le_sq_mul (μ : ℕ) : 2 ^ μ ≤ μ ^ 2 * 2 ^ μ + 1 := by
  rcases μ with _ | μ
  · simp
  · exact Nat.le_succ_of_le (Nat.le_mul_of_pos_left _ (by positivity))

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

/-- **The extractor's RAM price within the draft budget**: function `0`'s run within the parse's,
the core's and the flattening's prices, and `Price.io`, on an input of at most `inputBoundAt μ N`
numbers and an output of at most `2·2^μ + 2`. -/
theorem extractor_total_le {P : MachineProgram} {μ N n o c cp cc cf : ℕ}
    (hL : (layoutOf P).heapBase < 2 ^ 24) (hc : c ≤ cp + cc + cf) (hp : cp ≤ Ext.parse * n)
    (hcore : cc ≤ Ext.core μ N) (hf : cf ≤ Ext.flat * o) (hn : n ≤ inputBoundAt μ N)
    (ho : o ≤ 2 * 2 ^ μ + 2) :
    c + Price.io P n o ≤ extractorBudget μ N := by
  have hM := two_pow_le_sq_mul μ
  have hq : μ ^ 2 * 2 ^ (μ + 12) = μ ^ 2 * 2 ^ μ * 4096 := by rw [pow_add]; ring
  unfold extractorBudget Price.io Ext.core Ext.parse Ext.flat Ext.coreQuad Ext.coreQuery
    Ext.coreConst inputBoundAt at *
  rw [hq, preludePrice_eq, A]
  generalize μ ^ 2 * 2 ^ μ = Q at *
  generalize 2 ^ μ = M at *
  omega

/-- The draft budget is below `2^160` at a stack of at most `2^30` and at most `2^128` queries. -/
theorem extractorBudget_lt {μ N : ℕ} (hμ : μ ≤ 30) (hN : N ≤ 2 ^ 128) :
    extractorBudget μ N ≤ 2 ^ 160 := by
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left hμ 2)
    (Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show μ + 12 ≤ 42 by omega))
  unfold extractorBudget
  omega

/-- **The extractor's heap stays below `heapCap`**: an input of at most `inputBoundAt μ N`
numbers, a price within the draft budget, `μ ≤ 30`, at most `2^128` queries. -/
theorem extractor_heap_le {P : MachineProgram} {μ N n c : ℕ}
    (hL : (layoutOf P).heapBase + (layoutOf P).maxFrame < 2 ^ 24) (hμ : μ ≤ 30)
    (hN : N ≤ 2 ^ 128) (hn : n ≤ inputBoundAt μ N) (hc : c ≤ extractorBudget μ N) :
    heapBound P n c ≤ heapCap := by
  have hM : 2 ^ μ ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hμ
  unfold inputBoundAt at hn
  exact heapBound_le hL (by omega) (hc.trans (extractorBudget_lt hμ hN))

/-- **The draft budget is within the statement's** at a stack of at most `2^30`. -/
theorem extractorBudget_le_statement {μ N : ℕ} (hμ : μ ≤ 30) :
    extractorBudget μ N ≤ Machine.leanVmKnowledgeExtractorBudget μ N := by
  have h := Nat.mul_le_mul (Nat.pow_le_pow_left hμ 2)
    (Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show μ + 12 ≤ 42 by omega))
  have hN : N * 2 ^ 22 ≤ (N + 2 ^ 30) * (Nat.log2 (N + 2) + 3) ^ 2 *
      (2 ^ 22 + 256 * (Nat.log2 (N + 2) + 3)) :=
    Nat.mul_le_mul ((show N ≤ N + 2 ^ 30 by omega).trans
      (Nat.le_mul_of_pos_right _ (by positivity))) (by omega)
  unfold extractorBudget Machine.leanVmKnowledgeExtractorBudget
  dsimp only
  generalize 2 ^ (2 * μ + 16) = X
  omega

/-! ## The decoder -/

/-- **The decoder's RAM price within the draft budget**: function `0`'s run within the parse's,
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
`2^128` steps, a price within the draft budget. -/
theorem decoder_heap_le {P : MachineProgram} {steps κ n c : ℕ}
    (hL : (layoutOf P).heapBase + (layoutOf P).maxFrame < 2 ^ 24) (hκ : κ ≤ 30)
    (hs : steps < 2 ^ 128) (hn : n ≤ 6291459 + 2 * 2 ^ κ) (hc : c ≤ decoderBudget steps κ) :
    heapBound P n c ≤ heapCap := by
  have hM : 2 ^ κ ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  have hb : decoderBudget steps κ ≤ (2 ^ 128 + 2 ^ 30 + 2 ^ 22) * 2 ^ 18 :=
    Nat.mul_le_mul_right _ (by omega)
  exact heapBound_le hL (by omega) (hc.trans (hb.trans (by norm_num)))

/-- **The draft budget is within the statement's.** -/
theorem decoderBudget_le_statement {prog : Semantics.LeanIsaProgram} (t : Execution prog) :
    decoderBudget t.stepCount t.logMemorySize ≤ Node.guestWitnessDecoderBudget t := by
  unfold decoderBudget Node.guestWitnessDecoderBudget
  exact Nat.mul_le_mul_left _ (by omega)

end

end LeanVM.Ram.End

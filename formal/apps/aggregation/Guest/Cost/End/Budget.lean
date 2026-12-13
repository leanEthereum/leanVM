module

public import Zkvm.Cost.End.Budget
public import Guest.Statement.LeanVmGuest

/-!
# The decoder's budget on the RAM

The decoder's part of the end budgets (`Zkvm/Cost/End/Budget.lean`): the parts' bounds `Dec.*`
(`parse·n`, core `coreStep·S + coreWord·2^κ + coreConst`, `flat·o`), on an input of at most
`6815747 + 2·2^κ` numbers and an output of at most `outBound` (`11726491 + 12040·2^κ`), within
`guestWitnessDecoderBudget` (`decoderBudget`); the constants are the proved ones
(`Guest/Cost/Price/Decoder/LinkTotal.lean`), rounded up.
-/

namespace LeanVM.Ram.End

open Cost.Ram

open Cost.Ram.Lang
open Cost.Ram.Lang (MachineProgram)
open LeanVM.Semantics

@[expose] public section

/-! ## The budgets -/

/-- **The guest decoder's budget** at `steps` steps and a memory of `2^κ` words. -/
def decoderBudget (steps κ : ℕ) : ℕ := 2 ^ 18 * steps + 2 ^ 24 * 2 ^ κ + 2 ^ 36

/-! ## The decoder's parts -/

namespace Dec

/-- The flat reader, per input number. -/
abbrev parse : ℕ := 1100
/-- The core, per step: a state filed and stepped. -/
abbrev coreStep : ℕ := 2 ^ 18
/-- The core, per memory word: the lane table and the readers at counts `2^κ`. -/
abbrev coreWord : ℕ := 7910000
/-- The core's constant: the baby-step tables, the children's proofs, the tables, the entry. -/
abbrev coreConst : ℕ := 46700000000
/-- The flattening, per output number. -/
abbrev flat : ℕ := 600

/-- The core's price bound. -/
def core (steps κ : ℕ) : ℕ := coreStep * steps + coreWord * 2 ^ κ + coreConst

end Dec

/-! ## The decoder -/

/-- **The decoder's RAM price within its budget**: function `0`'s run within the parse's,
the core's and the flattening's prices, and `Price.io`, on an input of at most
`6815747 + 2·2^κ` numbers and an output of at most `11726491 + 12040·2^κ` (`outBound`). -/
theorem decoder_total_le {P : MachineProgram} {steps κ n o c cp cc cf : ℕ}
    (hL : (layoutOf P).heapBase < 2 ^ 24) (hc : c ≤ cp + cc + cf) (hp : cp ≤ Dec.parse * n)
    (hcore : cc ≤ Dec.core steps κ) (hf : cf ≤ Dec.flat * o) (hn : n ≤ 6815747 + 2 * 2 ^ κ)
    (ho : o ≤ 11726491 + 12040 * 2 ^ κ) :
    c + Price.io P n o ≤ decoderBudget steps κ := by
  unfold decoderBudget Price.io Dec.core Dec.parse Dec.flat Dec.coreStep Dec.coreWord
    Dec.coreConst at *
  rw [preludePrice_eq, A]
  generalize 2 ^ κ = M at *
  omega

/-- **The decoder's heap stays below `heapCap`**: a memory of at most `2^30` words, fewer than
`2^128` steps, a price within its budget. -/
theorem decoder_heap_le {P : MachineProgram} {steps κ n c : ℕ}
    (hL : (layoutOf P).heapBase + (layoutOf P).maxFrame < 2 ^ 24) (hκ : κ ≤ 30)
    (hs : steps < 2 ^ 128) (hn : n ≤ 6815747 + 2 * 2 ^ κ) (hc : c ≤ decoderBudget steps κ) :
    heapBound P n c ≤ heapCap := by
  have hM : 2 ^ κ ≤ 2 ^ 30 := Nat.pow_le_pow_right (by norm_num) hκ
  have hb : decoderBudget steps κ ≤ 2 ^ 160 := by
    unfold decoderBudget
    omega
  exact heapBound_le hL (by omega) (hc.trans hb)

/-- **The budget is the statement's.** -/
theorem decoderBudget_le_statement {prog : Semantics.LeanIsaProgram} (t : Execution prog) :
    decoderBudget t.stepCount t.logMemorySize ≤ Node.guestWitnessDecoderBudget t :=
  le_rfl

end

end LeanVM.Ram.End

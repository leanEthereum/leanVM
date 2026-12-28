module

public import LeanVM.Ram.Price.Extractor.AsmKit
import Mathlib.Tactic.Ring

/-!
# Price models: the candidate run

The models (`AsmKit.lean`) of `AS/Fast/Runner.lean` and of what a step calls (`Registers.next`,
`derefSource`, `memoryVec`, `stepCapLite`, the final registers).

The dearest instruction is `KECCAK`: its seventeen cells read, its input (the state cells' state and
the value slots), Keccak-f (`24` rounds of `80380`) and its output's cells or placed write, taken as
a cap (`execKeccakM`) that the link proves (`execD_price_le`).
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price

@[expose] public section

/-! ## Address tables -/

/-- `gLogD d t κ a`: the key, the entry, the bounds. -/
def gLogM : ℕ := call 4 + word + gTagKey + dget + letIn + 3 * num + pow2 + case + ctor 1 + body

/-- `readD d κ mem a`. -/
def readM : ℕ := call 4 + gLogM + opt + get + ctor 1 + body

/-! ## The step -/

/-- `Registers.next`. -/
def nextM : ℕ := call 1 + 2 * field + kmul + ctor 2 + body

/-- Every instruction but `KECCAK`, the dearest branch: three reads, a product, the tests, the
`DEREF` address and its source, computed once a limb of the comparison. -/
def execOtherM : ℕ :=
  3 * (kmul + readM + opt) + eMul + eEq + 3 * (field + word + case) + kmul + 2 * (kmul + kpow 2) +
    ctor 2 + case + nextM + ctor 1 + 2 * field

/-- `KECCAK`: its cells, its input, Keccak-f, its output's cells; a cap. -/
def execKeccakM : ℕ := 2790000

/-- `execD d kc κ mem r i`. -/
def execM : ℕ := call 6 + case + fields 8 + max execOtherM execKeccakM + body

/-- `stepD d kc prog κ mem r`. -/
def stepM : ℕ := call 6 + gLogM + opt + gInstr + call 6 + execM + body

/-- `r = fin`: both registers compared. -/
def regEqM : ℕ := 4 * field + 2 * word + case

/-! ## A stack's execution -/

/-- `stepCapLite layout`: the tables' sizes summed, two more. -/
def stepCapM : ℕ := call 1 + 2 * field + loop 6 pow2 + nth 6 + 2 * pow2 + 2 * num + body

/-! ## Closed forms -/

/-- A step of the halting loop. -/
def runStepM : ℕ := natCase + regEqM + case + call 6 + stepM + opt + num + call 9 + body

/-- A table entry. -/
def tableRoundM : ℕ := natCase + word + gTagKey + dset + num + call 5 + kmul + call 5 + body

/-- A memory word: its table entry, its three limbs read. -/
def memPerM : ℕ := tableRoundM + (3 * (num + get) + ctor 3) + step + (7 * A + 4)

/-- An instruction: its table entry, a product of the final `pc`. -/
def codePerM : ℕ := tableRoundM + (kmul + natCase + call 2 + body)

/-- The run's price but its steps', words' and instructions'. -/
def candBaseM : ℕ :=
  call 6 + num + case + gBoundary + case + 2 * pow2 + call 5 + (natCase + body) + call 5 +
    (natCase + body) + 3 * letIn + call 3 +
    (call 2 + 3 * (gPlacement + field) + 3 * letIn + stop + (10 * A + 4) + body) +
    (call 1 + pow2 + num + natCase + body + 3 * kpow 2 + 2 * ctor 2 + body) + stepCapM +
    call 9 + (natCase + regEqM + case + ctor 1 + body) + opt + ctor 3 + ctor 1 + ctor 2 + body

/-- The models at `A = 3`: a step `2^21.4`, Keccak-f `2^20.9` of it. -/
theorem runner_eq : stepM = 2791398 ∧ runStepM = 2791981 ∧ memPerM = 1671 ∧ codePerM = 1266 ∧
    candBaseM = 666479 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

end

end LeanVM.Ram.Price.Ext

module

public import Zkvm.Cost.Price.Extractor.AsmKit
import Mathlib.Tactic.Ring

/-!
# Price models: the candidate run

The models (`AsmKit.lean`) of `AgreementSet/Fast/Runner.lean` and of what a step calls (`Registers.next`,
`derefSource`, `memoryVec`, `stepCapLite`, the final registers).

The dearest instruction is `KECCAK`: its seventeen cells read, its input (the state cells' state
and the value slots), Keccak-f (`24` rounds of `80380`) and its output's cells or placed write,
taken as a cap (`execKeccakM`) that the link proves (`execD_price_le`). **`candidateM_le`**: for a
memory of `2^κ` words, a program of `2^ℓ` instructions and a step cap `S`, the run costs
`runStepM` per step, `memPerM` per word, `codePerM` per instruction and `candBaseM`
(`runner_eq`); the assembly bounds all three counts by `2^μ` (`stepCapLite_le_stack`,
`logMemory_lt_stackLog`, `logBytecode_lt_stackLog`).
-/

namespace LeanVM.Ram.Price.Ext

open Cost.Ram Cost.Ram.Price Cost.Ram.Price.Ext

open LeanVM.Ram.Price

@[expose] public section

/-! ## Address tables -/

/-- `powTableD t d n i x` over `n` entries: the key, the entry, the next power. -/
def powTableM : ℕ → ℕ
  | 0 => natCase + body
  | n + 1 => powTableM n +
      (natCase + word + gTagKey + dset + num + call 5 + kmul + call 5 + body)

/-- `gLogD d t κ a`: the key, the entry, the bounds. -/
def gLogM : ℕ := call 4 + word + gTagKey + dget + letIn + 3 * num + pow2 + case + ctor 1 + body

/-- `readD d κ mem a`. -/
def readM : ℕ := call 4 + gLogM + opt + get + ctor 1 + body

/-! ## The step -/

/-- `Registers.next`. -/
def nextM : ℕ := call 1 + 2 * Cost.Ram.Price.field + kmul + ctor 2 + body

/-- Every instruction but `KECCAK`, the dearest branch: three reads, a product, the tests, the
`DEREF` address and its source, computed once a limb of the comparison. -/
def execOtherM : ℕ :=
  3 * (kmul + readM + opt) + eMul + eEq + 3 * (Cost.Ram.Price.field + word + case) + kmul + 2 * (kmul + kpow 2) +
    ctor 2 + case + nextM + ctor 1 + 2 * Cost.Ram.Price.field

/-- `KECCAK`: its cells, its input, Keccak-f, its output's cells; a cap. -/
def execKeccakM : ℕ := 2660000

/-- `execD d kc κ mem r i`. -/
def execM : ℕ := call 6 + case + Cost.Ram.Price.fields 8 + max execOtherM execKeccakM + body

/-- `stepD d kc prog κ mem r`. -/
def stepM : ℕ := call 6 + gLogM + opt + gInstr + call 6 + execM + body

/-- `r = fin`: both registers compared. -/
def regEqM : ℕ := 4 * Cost.Ram.Price.field + 2 * word + case

/-- `haltLoopD d kc prog κ mem fin fuel n r`, `S` steps of fuel. -/
def haltLoopM : ℕ → ℕ
  | 0 => natCase + regEqM + case + ctor 1 + body
  | S + 1 => haltLoopM S +
      (natCase + regEqM + case + call 6 + stepM + opt + num + call 9 + body)

/-! ## A stack's execution -/

/-- `memoryVec layout q`: the two placements, then per word two entries. -/
def memoryVecM (κ : ℕ) : ℕ :=
  call 2 + 2 * (gPlacement + Cost.Ram.Price.field) + 2 * letIn + ofFn (2 ^ κ) (2 * (num + get) + ctor 2) + body

/-- `stepCapLite layout`: the tables' sizes summed, two more. -/
def stepCapM : ℕ := call 1 + 2 * Cost.Ram.Price.field + loop 6 pow2 + nth 6 + 2 * pow2 + 2 * num + body

/-- `Registers.final prog` and `Registers.initial`: `g^(2^ℓ - 1)` by products, the constants. -/
def regsM (ℓ : ℕ) : ℕ := call 1 + pow2 + num + kpow (2 ^ ℓ) + 3 * kpow 2 + 2 * ctor 2 + body

/-- `candidateD d kc prog input layout q`: the checks, the two tables, the memory, the loop. -/
def candidateM (κ ℓ S : ℕ) : ℕ :=
  call 6 + num + case + gBoundary + case + 2 * pow2 + call 5 + powTableM (2 ^ κ) + call 5 +
    powTableM (2 ^ ℓ) + 3 * letIn + call 3 + memoryVecM κ + regsM ℓ + stepCapM + call 9 +
    haltLoopM S + opt + ctor 3 + ctor 1 + ctor 2 + body

/-! ## Closed forms -/

theorem powTableM_eq (n : ℕ) : powTableM n =
    n * (natCase + word + gTagKey + dset + num + call 5 + kmul + call 5 + body) +
      (natCase + body) :=
  rec_eq (fun _ ↦ rfl) _

theorem haltLoopM_eq (S : ℕ) : haltLoopM S =
    S * (natCase + regEqM + case + call 6 + stepM + opt + num + call 9 + body) +
      (natCase + regEqM + case + ctor 1 + body) :=
  rec_eq (fun _ ↦ rfl) _

/-- A step of the halting loop. -/
def runStepM : ℕ := natCase + regEqM + case + call 6 + stepM + opt + num + call 9 + body

/-- A table entry. -/
def tableRoundM : ℕ := natCase + word + gTagKey + dset + num + call 5 + kmul + call 5 + body

/-- A memory word: its table entry, its two limbs read. -/
def memPerM : ℕ := tableRoundM + (2 * (num + get) + ctor 2) + step + (7 * A + 4)

/-- An instruction: its table entry, a product of the final `pc`. -/
def codePerM : ℕ := tableRoundM + (kmul + natCase + call 2 + body)

/-- The run's price but its steps', words' and instructions'. -/
def candBaseM : ℕ :=
  call 6 + num + case + gBoundary + case + 2 * pow2 + call 5 + (natCase + body) + call 5 +
    (natCase + body) + 3 * letIn + call 3 +
    (call 2 + 2 * (gPlacement + Cost.Ram.Price.field) + 2 * letIn + stop + (10 * A + 4) + body) +
    (call 1 + pow2 + num + natCase + body + 3 * kpow 2 + 2 * ctor 2 + body) + stepCapM +
    call 9 + (natCase + regEqM + case + ctor 1 + body) + opt + ctor 3 + ctor 1 + ctor 2 + body

/-- **The run**: `S` steps, `2^κ` memory words, `2^ℓ` instructions. -/
theorem candidateM_le (κ ℓ S : ℕ) :
    candidateM κ ℓ S ≤ S * runStepM + 2 ^ κ * memPerM + 2 ^ ℓ * codePerM + candBaseM := by
  unfold candidateM memoryVecM regsM candBaseM runStepM memPerM codePerM tableRoundM
  rw [powTableM_eq (2 ^ κ), powTableM_eq (2 ^ ℓ), haltLoopM_eq]
  simp only [ofFn, loop, arrOfList, kpow]
  generalize 2 ^ κ = x
  generalize 2 ^ ℓ = y
  ring_nf
  omega

/-- The models at `A = 3`: a step `2^21.3`, Keccak-f `2^21.1` of it. -/
theorem runner_eq : stepM = 2661398 ∧ runStepM = 2661981 ∧ memPerM = 1572 ∧ codePerM = 1266 ∧
    candBaseM = 535377 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

end

end LeanVM.Ram.Price.Ext

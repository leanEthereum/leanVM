module

public import LeanVM.Ram.Price.Extractor.AsmKit
import Mathlib.Tactic.Ring

/-!
# Price models: the candidate run

The models (`AsmKit.lean`) of `AS/Fast/Runner.lean` and of what a step calls (`Registers.next`,
`derefSource`, `memoryVec`, `stepCapLite`, the final registers, the `KECCAK` table's rows).

A `KECCAK` step moves on (its row's checks are the `KECCAK` table's); the dearest instruction is a
three-read one. The `KECCAK` table's rows are taken as caps (`rowPerM` a row, its `18` value bytes
read off the input lanes, and `rowsBaseM` for the columns' placements). **`candidateM_le`**: for a memory of `2^κ` words, a
program of `2^ℓ` instructions, a step cap `S` and `R` `KECCAK` rows, the run costs `runStepM` per
step, `memPerM` per word, `codePerM` per instruction, `rowPerM` per row and `candBaseM`
(`runner_eq`); the assembly bounds all four counts by `2^μ` (`stepCapLite_le_stack`,
`logMemory_lt_stackLog`, `logBytecode_lt_stackLog`, the rows by the step cap).
-/

namespace LeanVM.Ram.Price.Ext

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
def nextM : ℕ := call 1 + 2 * field + kmul + ctor 2 + body

/-- Every instruction but `KECCAK`, the dearest branch: three reads, a product, the tests, the
`DEREF` address and its source, computed once a limb of the comparison. -/
def execOtherM : ℕ :=
  3 * (kmul + readM + opt) + eMul + eEq + 3 * (field + word + case) + kmul + 2 * (kmul + kpow 2) +
    ctor 2 + case + nextM + ctor 1 + 2 * field

/-- `KECCAK`: the next registers. -/
def execKeccakM : ℕ := nextM + ctor 1

/-- `execD d κ mem r i`. -/
def execM : ℕ := call 5 + case + fields 8 + max execOtherM execKeccakM + body

/-- `stepD d prog κ mem r`. -/
def stepM : ℕ := call 5 + gLogM + opt + gInstr + call 5 + execM + body

/-- `r = fin`: both registers compared. -/
def regEqM : ℕ := 4 * field + 2 * word + case

/-- `haltLoopD d prog κ mem fin fuel n r`, `S` steps of fuel. -/
def haltLoopM : ℕ → ℕ
  | 0 => natCase + regEqM + case + ctor 1 + body
  | S + 1 => haltLoopM S +
      (natCase + regEqM + case + call 5 + stepM + opt + num + call 8 + body)

/-! ## A stack's execution -/

/-- `memoryVec layout q`: the two placements, then per word two entries. -/
def memoryVecM (κ : ℕ) : ℕ :=
  call 2 + 2 * (gPlacement + field) + 2 * letIn + ofFn (2 ^ κ) (2 * (num + get) + ctor 2) + body

/-- `stepCapLite layout`: the tables' sizes summed, two more. -/
def stepCapM : ℕ := call 1 + 2 * field + loop 6 pow2 + nth 6 + 2 * pow2 + 2 * num + body

/-- `Registers.final prog` and `Registers.initial`: `g^(2^ℓ - 1)` by products, the constants. -/
def regsM (ℓ : ℕ) : ℕ := call 1 + pow2 + num + kpow (2 ^ ℓ) + 3 * kpow 2 + 2 * ctor 2 + body

/-- A `KECCAK` row (`keccakRowD`): its three entries, its value's offset, its `18` bytes, the map's
step; a cap. -/
def rowPerM : ℕ := 2 ^ 15

/-- The `KECCAK` table's columns' placements (`keccakRowsD`): `28` placements, the lanes' array; a
cap. -/
def rowsBaseM : ℕ := 2 ^ 23

/-- `keccakRowsD layout q`: the placements, then `R` rows. -/
def keccakRowsM (R : ℕ) : ℕ := R * rowPerM + rowsBaseM

/-- `candidateD d prog input layout q`: the checks, the two tables, the memory, the loop, the
`KECCAK` table's `R` rows. -/
def candidateM (κ ℓ S R : ℕ) : ℕ :=
  call 5 + num + case + gBoundary + case + 2 * pow2 + call 5 + powTableM (2 ^ κ) + call 5 +
    powTableM (2 ^ ℓ) + 3 * letIn + call 2 + memoryVecM κ + regsM ℓ + stepCapM + call 8 +
    haltLoopM S + opt + keccakRowsM R + ctor 4 + ctor 1 + ctor 2 + body

/-! ## Closed forms -/

theorem powTableM_eq (n : ℕ) : powTableM n =
    n * (natCase + word + gTagKey + dset + num + call 5 + kmul + call 5 + body) +
      (natCase + body) :=
  rec_eq (fun _ ↦ rfl) _

theorem haltLoopM_eq (S : ℕ) : haltLoopM S =
    S * (natCase + regEqM + case + call 5 + stepM + opt + num + call 8 + body) +
      (natCase + regEqM + case + ctor 1 + body) :=
  rec_eq (fun _ ↦ rfl) _

/-- A step of the halting loop. -/
def runStepM : ℕ := natCase + regEqM + case + call 5 + stepM + opt + num + call 8 + body

/-- A table entry. -/
def tableRoundM : ℕ := natCase + word + gTagKey + dset + num + call 5 + kmul + call 5 + body

/-- A memory word: its table entry, its two limbs read. -/
def memPerM : ℕ := tableRoundM + (2 * (num + get) + ctor 2) + step + (7 * A + 4)

/-- An instruction: its table entry, a product of the final `pc`. -/
def codePerM : ℕ := tableRoundM + (kmul + natCase + call 2 + body)

/-- The run's price but its steps', words', instructions' and rows'. -/
def candBaseM : ℕ :=
  call 5 + num + case + gBoundary + case + 2 * pow2 + call 5 + (natCase + body) + call 5 +
    (natCase + body) + 3 * letIn + call 2 +
    (call 2 + 2 * (gPlacement + field) + 2 * letIn + stop + (10 * A + 4) + body) +
    (call 1 + pow2 + num + natCase + body + 3 * kpow 2 + 2 * ctor 2 + body) + stepCapM +
    call 8 + (natCase + regEqM + case + ctor 1 + body) + opt + rowsBaseM +
    ctor 4 + ctor 1 + ctor 2 + body

/-- **The run**: `S` steps, `2^κ` memory words, `2^ℓ` instructions, `R` rows. -/
theorem candidateM_le (κ ℓ S R : ℕ) :
    candidateM κ ℓ S R ≤
      S * runStepM + 2 ^ κ * memPerM + 2 ^ ℓ * codePerM + R * rowPerM + candBaseM := by
  unfold candidateM memoryVecM regsM candBaseM runStepM memPerM codePerM tableRoundM
    keccakRowsM
  rw [powTableM_eq (2 ^ κ), powTableM_eq (2 ^ ℓ), haltLoopM_eq]
  simp only [ofFn, loop, arrOfList, kpow]
  generalize 2 ^ κ = x
  generalize 2 ^ ℓ = y
  ring_nf
  omega

/-- The models at `A = 3`. -/
theorem runner_eq : stepM = 9262 ∧ runStepM = 9821 ∧ memPerM = 1572 ∧ codePerM = 1266 ∧
    rowPerM = 32768 ∧ candBaseM = 8923961 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end

end LeanVM.Ram.Price.Ext

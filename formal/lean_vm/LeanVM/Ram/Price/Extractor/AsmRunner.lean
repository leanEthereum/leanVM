module

public import LeanVM.Ram.Price.Extractor.AsmKeccak
import Mathlib.Tactic.Ring

/-!
# Price models: the candidate run

The models (`AsmKit.lean`) of `AS/Fast/Runner.lean` and of what a step calls (the cells' closures,
`cellOfLaneM`, `stateOfCellsD`, `cellLanes`, `cellsOfState`, `keccakInputCellOffset`,
`Registers.next`, `derefSource`, `memoryVec`, `stepCapLite`, the final registers).

A cell list `readCellsD` returns is a chain of up to `13` closures, so reading a cell walks it
(`cellM`). A step's dearest instruction is `KECCAK` (`stepM`, about `2^21.5`, Keccak-f `2^21.1`
of it). **`candidateM_le`**: for a memory of `2^κ` words, a program of `2^ℓ` instructions and a
step cap `S`, the run costs `2^21.5` per step, `2^10.6` per word, `2^10.3` per instruction and
`2^19` (`runner_eq`); the assembly bounds all three by `2^μ` (`stepCapLite_le_stack`,
`logMemory_lt_stackLog`, `logBytecode_lt_stackLog`).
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

/-! ## Cells -/

/-- A cell of a chain of `13` closures: each link applied, its key compared. -/
def cellM : ℕ := 13 * (apply 1 + capture 3 + word + case)

/-- An input cell's offset (`keccakInputCellOffset`, partially applied): the tests, the operand
`om` applied or a power of `g` times an offset. -/
def offInM : ℕ := apply 1 + capture 4 + call 5 + 3 * (word + case) + lam + kpow 12 + kmul + body

/-- An output cell's offset, `g ^ c * oout`. -/
def offOutM : ℕ := apply 1 + capture 1 + kpow 12 + kmul + body

/-- `readCellsD d κ mem fp offset count cs` on the `13` cells, `off` an offset's price. -/
def readCellsM (off : ℕ) : ℕ :=
  13 * (num + case + off + kmul + call 4 + readM + call 7 + opt + closure 3 + ctor 1 + body) +
    opt + closure 0 + ctor 1 + body

/-- `cellOfLane odd l`. -/
def cellOfLaneM : ℕ := call 2 + 6 * case + 10 * word + ctor 2 + body

/-- `stateOfCellsD cells odd`: per lane, its cell and limb. -/
def stateOfCellsM : ℕ :=
  call 2 + ofFn 25 (cellOfLaneM + letIn + 2 * word + cellM + case + field + word) + body

/-- `cellLanes odd c`. -/
def cellLanesM : ℕ := call 2 + 3 * case + 8 * word + 2 * ctor 1 + ctor 2 + body

/-- `cellsOfState s odd c`: the lanes of the cell, each read. -/
def cellsOfStateM : ℕ :=
  call 3 + cellLanesM + closure 1 + 2 * (apply 1 + capture 1 + case + laneM + word) +
    2 * field + ctor 2 + body

/-- `cellsAgree s outOdd output count cs` on the `13` cells. -/
def cellsAgreeM : ℕ :=
  13 * (num + case + cellM + cellsOfStateM + eEq + case + opt + call 5 + body) + opt + body

/-- `windowsAgree` on the `13` cells, a closed bound (`windowsAgree_price_le`). -/
def windowsAgreeM : ℕ := 13 * 33000 + 54

/-- `keccakCellsOK kc input output mode`: the state, Keccak-f, the check of the cells or the
windows. -/
def keccakCellsOKM : ℕ :=
  call 6 + 4 * field + call 2 + stateOfCellsM + call 4 + keccakFM + letIn + call 5 +
    max cellsAgreeM windowsAgreeM + 1000 + body

/-! ## The step -/

/-- `Registers.next`. -/
def nextM : ℕ := call 1 + 2 * field + kmul + ctor 2 + body

/-- Every instruction but `KECCAK`, the dearest branch: three reads, a product, the tests, the
`DEREF` address and source. -/
def execOtherM : ℕ :=
  3 * (kmul + readM + opt) + eMul + eEq + 3 * (field + word + case) + 2 * kmul + kpow 2 +
    ctor 2 + case + nextM + ctor 1 + 2 * field

/-- `KECCAK`: both cell lists read, the check. -/
def execKeccakM : ℕ :=
  2 * call 7 + readCellsM offInM + readCellsM offOutM + 2 * opt + call 6 + keccakCellsOKM +
    case + nextM + ctor 1

/-- `execD d kc κ mem r i`. -/
def execM : ℕ := call 6 + case + fields 8 + max execOtherM execKeccakM + body

/-- `stepD d kc prog κ mem r`. -/
def stepM : ℕ := call 6 + gLogM + opt + gInstr + call 6 + execM + body

/-- `r = fin`: both registers compared. -/
def regEqM : ℕ := 4 * field + 2 * word + case

/-- `haltLoopD d kc prog κ mem fin fuel n r`, `S` steps of fuel. -/
def haltLoopM : ℕ → ℕ
  | 0 => natCase + regEqM + case + ctor 1 + body
  | S + 1 => haltLoopM S +
      (natCase + regEqM + case + call 6 + stepM + opt + num + call 8 + body)

/-! ## A stack's execution -/

/-- `memoryVec layout q`: the two placements, then per word two entries. -/
def memoryVecM (κ : ℕ) : ℕ :=
  call 2 + 2 * (gPlacement + field) + 2 * letIn + ofFn (2 ^ κ) (2 * (num + get) + ctor 2) + body

/-- `stepCapLite layout`: the tables' sizes summed, two more. -/
def stepCapM : ℕ := call 1 + 2 * field + loop 6 pow2 + nth 6 + 2 * pow2 + 2 * num + body

/-- `Registers.final prog` and `Registers.initial`: `g^(2^ℓ - 1)` by products, the constants. -/
def regsM (ℓ : ℕ) : ℕ := call 1 + pow2 + num + kpow (2 ^ ℓ) + 3 * kpow 2 + 2 * ctor 2 + body

/-- `candidateD d kc prog input layout q`: the checks, the two tables, the memory, the loop. -/
def candidateM (κ ℓ S : ℕ) : ℕ :=
  call 6 + num + case + gBoundary + case + 2 * pow2 + call 5 + powTableM (2 ^ κ) + call 5 +
    powTableM (2 ^ ℓ) + 3 * letIn + call 2 + memoryVecM κ + regsM ℓ + stepCapM + call 8 +
    haltLoopM S + opt + ctor 3 + ctor 1 + ctor 2 + body

/-! ## Closed forms -/

theorem powTableM_eq (n : ℕ) : powTableM n =
    n * (natCase + word + gTagKey + dset + num + call 5 + kmul + call 5 + body) +
      (natCase + body) :=
  rec_eq (fun _ ↦ rfl) _

theorem haltLoopM_eq (S : ℕ) : haltLoopM S =
    S * (natCase + regEqM + case + call 6 + stepM + opt + num + call 8 + body) +
      (natCase + regEqM + case + ctor 1 + body) :=
  rec_eq (fun _ ↦ rfl) _

/-- A step of the halting loop. -/
def runStepM : ℕ := natCase + regEqM + case + call 6 + stepM + opt + num + call 8 + body

/-- A table entry. -/
def tableRoundM : ℕ := natCase + word + gTagKey + dset + num + call 5 + kmul + call 5 + body

/-- A memory word: its table entry, its two limbs read. -/
def memPerM : ℕ := tableRoundM + (2 * (num + get) + ctor 2) + step + (7 * A + 4)

/-- An instruction: its table entry, a product of the final `pc`. -/
def codePerM : ℕ := tableRoundM + (kmul + natCase + call 2 + body)

/-- The run's price but its steps', words' and instructions'. -/
def candBaseM : ℕ :=
  call 6 + num + case + gBoundary + case + 2 * pow2 + call 5 + (natCase + body) + call 5 +
    (natCase + body) + 3 * letIn + call 2 +
    (call 2 + 2 * (gPlacement + field) + 2 * letIn + stop + (10 * A + 4) + body) +
    (call 1 + pow2 + num + natCase + body + 3 * kpow 2 + 2 * ctor 2 + body) + stepCapM +
    call 8 + (natCase + regEqM + case + ctor 1 + body) + opt + ctor 3 + ctor 1 + ctor 2 + body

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

/-- The models at `A = 3`: a step `2^21.5` (Keccak-f `2^21.1`), a word `2^10.6`, an instruction
`2^10.3`. -/
theorem runner_eq : stepM = 2933899 ∧ runStepM = 2934470 ∧ memPerM = 1572 ∧ codePerM = 1266 ∧
    candBaseM = 535353 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

end

end LeanVM.Ram.Price.Ext

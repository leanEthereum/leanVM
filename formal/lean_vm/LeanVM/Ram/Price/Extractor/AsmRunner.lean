module

public import LeanVM.Ram.Price.Extractor.AsmKeccak

/-!
# Price models: the candidate run

The models (`AsmKit.lean`) of `AS/Fast/Runner.lean` and of what a step calls (`stateOfCellsD`,
`cellsAgree`, `keccakInputCellOffset`, `readCellsD`, `Registers.next`, `memoryVec`,
`stepCapLite`, the final registers).

Each term of a step is the bound that `LinkAsmRunner.lean` proves for it. A step's dearest
instruction is `KECCAK` (`stepM`, about `2^20.1`, Keccak-f `2^19.3` of it). **`candidateM_le`**:
for a memory of `2^κ` words, a program of `2^ℓ` instructions and a step cap `S`, the run costs
`2^20.1` per step, `2^10.6` per word, `2^10.3` per instruction and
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

/-- `gLogD d t κ a`, the bound of `gLogD_price_le`. -/
def gLogM : ℕ := 451

/-- `readD d κ mem a`, the bound of `readD_price_le`. -/
def readM : ℕ := 756

/-! ## Cells -/

/-- `stateOfCellsD cells odd`, the bound of `stateOfCells_price_le`: per lane its two reads. -/
def stateOfCellsM : ℕ := 72809

/-- An input cell's offset (`keccakInputCellOffset`), the bound of `inOffset_price_le`. -/
def offInM : ℕ := 3338

/-- An output cell's offset, `g ^ c * oout`, the bound of `outOffset_price_le`. -/
def offOutM : ℕ := 3006

/-- `readCellsD d κ mem fp offset count cs` on the `13` cells, `off` an offset's price: the bound
of `readCellsD_price_le`. -/
def readCellsM (off : ℕ) : ℕ := 13 * (off + 9392) + 7277

/-- A cell of `cellsAgree`: the bound of `cellsAgree_price_le`. -/
def cellAgreeM : ℕ := 4985

/-- `cellsAgree s outOdd output count cs` on the `13` cells. -/
def cellsAgreeM : ℕ := 13 * cellAgreeM + 54

/-- `keccakCellsOK kc input inOdd output outOdd outCells`: the state, Keccak-f, the check. -/
def keccakCellsOKM : ℕ :=
  call 6 + 4 * field + call 2 + stateOfCellsM + call 4 + keccakFM + letIn + call 5 +
    cellsAgreeM + body

/-! ## The step -/

/-- `Registers.next`. -/
def nextM : ℕ := call 1 + 2 * field + kmul + ctor 2 + body

/-- Every instruction but `KECCAK`, the dearest branch: three reads, a product, the tests, the
`DEREF` address and source. -/
def execOtherM : ℕ :=
  3 * (kmul + readM + opt) + eMul + eEq + 3 * (field + word + case) + 2 * kmul + kpow 2 +
    ctor 2 + case + nextM + ctor 1 + 2 * field

/-- `KECCAK`: both cell lists read at the offsets within `capture cap` of their bounds, the check,
the result's registers. -/
def execKeccakM : ℕ :=
  field + closure 4 + field + readCellsM (offInM + capture cap) + call 7 +
    (field + closure 1 + (case + body) + call 1 + field + readCellsM (offOutM + capture cap) +
      call 7) +
    (closure 1 + closure 1 + keccakCellsOKM + call 6 +
      (word + field + kmul + field + ctor 2 + ctor 1) + case + fields 1) +
    case + fields 1

/-- `execD d kc κ mem r i`: the dearest of the other instructions and `KECCAK`. -/
def execM : ℕ := case + fields 8 + case + body + max execOtherM execKeccakM

/-- `stepD d kc prog κ mem r`. -/
def stepM : ℕ :=
  field + field + gLogM + call 4 + (field + arrGet + execM + call 6 + fields 1) + case + body

/-- `r = fin`: both registers compared. -/
def regEqM : ℕ := 4 * field + 2 * word + case

/-- A step of the halting loop: the fuel and the registers tested, the step, the next round. -/
def runStepM : ℕ :=
  natCase + regEqM + case + call 6 + stepM + case + word + call 9 + fields 1 + body

/-- The halting loop's last round, no fuel left. -/
def haltBaseM : ℕ := natCase + regEqM + case + ctor 1 + body

/-- `haltLoopD d kc prog κ mem fin fuel n r`, `S` steps of fuel. -/
def haltLoopM : ℕ → ℕ
  | 0 => haltBaseM
  | S + 1 => haltLoopM S + runStepM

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

theorem haltLoopM_eq (S : ℕ) : haltLoopM S = S * runStepM + haltBaseM :=
  rec_eq (fun _ ↦ rfl) _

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
    call 8 + haltBaseM + opt + ctor 3 + ctor 1 + ctor 2 + body

/-- **The run**: `S` steps, `2^κ` memory words, `2^ℓ` instructions. -/
theorem candidateM_le (κ ℓ S : ℕ) :
    candidateM κ ℓ S ≤ S * runStepM + 2 ^ κ * memPerM + 2 ^ ℓ * codePerM + candBaseM := by
  unfold candidateM memoryVecM regsM candBaseM memPerM codePerM tableRoundM
  rw [powTableM_eq (2 ^ κ), powTableM_eq (2 ^ ℓ), haltLoopM_eq]
  simp only [ofFn, loop, arrOfList, kpow]
  generalize 2 ^ κ = x
  generalize 2 ^ ℓ = y
  ring_nf
  omega

/-- The models at `A = 3`: a step `2^20.1` (Keccak-f `2^19.3`), a word `2^10.6`, an instruction
`2^10.3`. -/
theorem runner_eq : stepM = 1139266 ∧ runStepM = 1139835 ∧ memPerM = 1572 ∧ codePerM = 1266 ∧
    candBaseM = 535353 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

end

end LeanVM.Ram.Price.Ext

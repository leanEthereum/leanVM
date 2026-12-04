/-
  Guest.Bytecode

  The compiled aggregation guest as a `Program`, and the fetch lemma at every pc of its
  functions.
-/

module

public import Guest.Data.Functions
import all Guest.Data.Functions
import all Guest.Statement.Data.Bytecode
import Guest.Fast.Assemble
import Guest.BytecodeLevel.KernelList
meta import Guest.KernelLit
public import Guest.Code
public import Guest.FunctionTable
public import Guest.Statement.LeanVmGuest

/-!
# The guest bytecode

`guestProgram` is `aggregation::unified_guest()`'s bytecode: the statement reads it as one list
of instructions (`Statement.Data.blocks`), and the proofs as the compiled functions of
`LeanVM.Guest.Data.functions` laid out from pc `0` and padded with `SET fp[0] = 0` to `2^19`
instructions (`guestProgram_eq`). `scripts/guest-export` writes the statement's blocks from
leanVM's sources and the function table over their offset forms (`offset_blocks`); the blocks are
the functions' chunks in layout order, mapped by `toLeanIsaInstruction` (`blocks_eq`), and its
`--check` fails when they are stale. A run starts at `(g^0, 1)` in `__jump_tables`, the
function at pc `0`, which falls through into `main`.

The layout and the chunking are decided once here, over the function table only (`consecutive`,
`chunked`); `guest_fetch` then gives the instruction at pc `entry + i` of any function by
evaluating that one instruction, never the program.
-/

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Semantics Common.Parameters

@[expose] public section

theorem guest_logSize : guestProgram.logSize = 19 := rfl

/-- `guest` with its slots computed once (`assembleArray`), for compiled code reading them all. -/
def guestArray : LeanIsaProgram := assembleArray Data.functions 19 (by decide)

/-- The functions lie one after another from pc `0` to `codeLen`. -/
theorem functions_consecutive : consecutive 0 Data.functions Data.codeLen = true := by
  decide +kernel

/-- `toLeanIsaInstruction` by the recursor, its operands and immediates in the statement's own
terms (`Data.a`, `Data.k`): the kernel's comparison of the blocks (`blocks_eq`) unfolds the
instruction once and meets the statement's terms as written. -/
private noncomputable def toIsaR (i : OffsetInstruction) : LeanIsaInstruction :=
  OffsetInstruction.casesOn (motive := fun _ ↦ LeanIsaInstruction) i
    (fun a b c ↦ .xor (Data.a a) (Data.a b) (Data.a c))
    (fun a b c ↦ .mulNative (Data.a a) (Data.a b) (Data.a c))
    (fun o k0 k1 ↦ .setConstant (Data.a o) (Data.k k0 k1))
    (fun a b c mode ↦ .deref (Data.a a) (Data.a b) (Data.a c) mode)
    (fun a b c ↦ .jump (Data.a a) (Data.a b) (Data.a c))
    (fun m0 m1 m2 m3 tail b8 cap out inOdd outOdd outCells ↦
      .keccak ![Data.a m0, Data.a m1, Data.a m2, Data.a m3] (Data.a tail) (Data.a b8) (Data.a cap)
        (Data.a out) inOdd outOdd outCells)

private theorem toIsaR_eq : toIsaR = OffsetInstruction.toLeanIsaInstruction := by
  funext i
  cases i <;> rfl

/-- The statement's blocks are the function table's chunks in layout order, in ISA form (by the
kernel alone: the elaborator's unifier recurses once per block; the kernel only unfolds the
statement's instructions, never a power of `g`). -/
private kernel_rfl blocks_eqR : Data.blocks =
    BytecodeLevel.mapR (BytecodeLevel.mapR toIsaR) (Data.functions.flatMap (·.chunks))

/-- **The statement's blocks are the function table's chunks in layout order**, each instruction in
ISA form. -/
theorem blocks_eq : Data.blocks =
    (Data.functions.flatMap (·.chunks)).map (·.map OffsetInstruction.toLeanIsaInstruction) := by
  rw [blocks_eqR, toIsaR_eq, BytecodeLevel.mapR_eq,
    show BytecodeLevel.mapR OffsetInstruction.toLeanIsaInstruction = (·.map OffsetInstruction.toLeanIsaInstruction) from
      funext (BytecodeLevel.mapR_eq _)]

private theorem toArray_getD {α : Type} (l : List α) (n : ℕ) (d : α) : l.toArray.getD n d = l.getD n d := by
  simp [Array.getD, List.getD_eq_getElem?_getD]
  split <;> simp_all

private theorem getD_map {α β : Type} (f : α → β) (l : List α) (n : ℕ) (d : α) :
    (l.map f).getD n (f d) = f (l.getD n d) := by
  simp [List.getD_eq_getElem?_getD]

/-- **The statement's guest is the function table's assembly**: the statement's instruction at
slot `i`, entry `i` of the blocks joined, is the functions' (`getD_flatten_chunks`). -/
theorem guestProgram_eq : guestProgram = assemble Data.functions 19 (by decide) := by
  simp only [guestProgram, assemble, LeanIsaProgram.mk.injEq, heq_eq_eq, true_and]
  funext i
  rw [guestCode, toArray_getD, blocks_eq, ← List.map_flatten,
    ← OffsetInstruction.padding_toLeanIsaInstruction, getD_map,
    getD_flatten_chunks functions_consecutive functions_wellChunked]

theorem guestArray_eq : guestArray = guestProgram :=
  (assembleArray_eq _ _ _).trans guestProgram_eq.symm

theorem codeLen_lt : Data.codeLen < 2 ^ 19 - 1 := by decide

theorem CompiledFunction.wellChunked_of_mem {f : CompiledFunction} (hf : f ∈ Data.functions) :
    f.WellChunked :=
  List.all_eq_true.mp functions_wellChunked f hf

/-- **The fetch lemma**: pc `entry + i` of a guest function holds its instruction `i`. -/
theorem guest_fetch {f : CompiledFunction} (hf : f ∈ Data.functions) {i : ℕ} (hi : i <
    f.instructionCount) :
    guestProgram.fetch (addressOfIndex (f.entryPc + i)) = some (f.instructionAt
        i).toLeanIsaInstruction :=
  guestProgram_eq ▸ assemble_fetch functions_consecutive (by have := codeLen_lt; omega) hf hi

/-- `guest_fetch` at a pc and an instruction given as literals: each side condition is one
small evaluation (`decide +kernel`). -/
theorem guest_fetch_of {f : CompiledFunction} (hf : f ∈ Data.functions) {i pc : ℕ} {ins :
    OffsetInstruction}
    (hi : i < f.instructionCount) (hpc : f.entryPc + i = pc) (hins : f.instructionAt i = ins) :
    guestProgram.fetch (addressOfIndex pc) = some ins.toLeanIsaInstruction :=
  guestProgram_eq ▸ assemble_fetch_of functions_consecutive (by have := codeLen_lt; omega) hf hi hpc hins

/-- Function `j` of the table is a guest function. -/
theorem mem_functions {j : ℕ} {f : CompiledFunction} (h : Data.functions[j]? = some f) :
    f ∈ Data.functions :=
  List.mem_of_getElem? h

/-- Every pc of a guest function is before the last slot. -/
theorem guest_pc_lt {f : CompiledFunction} (hf : f ∈ Data.functions) {i : ℕ} (hi : i <
    f.instructionCount) :
    f.entryPc + i < 2 ^ guestProgram.logSize - 1 :=
  Nat.lt_of_lt_of_le (lookup_of_mem functions_consecutive hf hi).2.2 (Nat.le_of_lt codeLen_lt)

/-- Past the functions, the guest holds the padding. -/
theorem guest_fetch_pad {pc : ℕ} (hpc : Data.codeLen ≤ pc) (hpc' : pc < 2 ^ 19) :
    guestProgram.fetch (addressOfIndex pc) = some OffsetInstruction.padding.toLeanIsaInstruction :=
  guestProgram_eq ▸ assemble_fetch_pad functions_consecutive hpc hpc'

end
end LeanVM.Guest

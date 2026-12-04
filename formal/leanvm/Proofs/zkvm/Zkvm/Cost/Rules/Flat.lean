module

public import Cost.Rules.CoreArrays
public import Cost.Rules.CoreCall
public import Cost.Rules.CoreData
public import Zkvm.Cost.Lang

/-!
# Functions compiled by hand, for `ram_given`

* `memoryVector L` has the encoding of `L`, the array of its words (`encodeValue_memoryVector`),
  so its code is its argument (`memoryVectorBody`), where the compiler would build the vector by
  a loop over its `2^κ` words: `memoryVector_ramRuns`;
* a leanSPHINCS signature's layer: `Guest/Cost/Rules/Flat.lean`.
-/

namespace LeanVM.Ram.Lang.Flat

open Cost.Ram.Lang

open LeanVM.Parameters LeanVM.Semantics Common.Parameters

@[expose] public section

/-- **An execution's memory as a vector**: its encoding is the memory's own
(`encodeValue_memoryVector`), the array of its words. -/
def memoryVector {κ : ℕ} (L : MemoryImage κ) : Vector E (2 ^ κ) := Vector.ofFn L

/-- The vector of the memory is encoded as the memory (`encodeFiniteFunction`). -/
theorem encodeValue_memoryVector {κ : ℕ} (L : MemoryImage κ) :
    encodeValue (memoryVector L) = encodeValue L := by
  show MachineValue.array ((Vector.ofFn L).toArray.map encodeValue) =
    MachineValue.array (Array.ofFn fun i ↦ encodeValue (L i))
  congr 1
  apply Array.ext
  · simp
  · intro i h1 h2; simp

/-- `memoryVector`'s code: its argument, the memory's array. -/
def memoryVectorBody : Term := .position 1

end

end LeanVM.Ram.Lang.Flat

namespace LeanVM.Ram

open Cost.Ram

open Cost.Ram.Lang
open Cost.Ram.Lang (MachineProgram Includes encodeValue)
open LeanVM.Ram.Lang.Flat LeanVM.Semantics

public section

variable (P : MachineProgram) (j : ℕ)

/-- **`memoryVector`'s run**: its argument. -/
theorem memoryVector_ramRuns (hP : Includes P [(j, memoryVectorBody)]) {κ : ℕ}
    (L : MemoryImage κ) :
    RunsBody P j [encodeValue κ, encodeValue L] (encodeValue (memoryVector L)) Price.body := by
  rw [encodeValue_memoryVector]
  exact (RunsBody.intro (hP.get (List.mem_singleton_self _)) (Runs.var rfl)).of_eq (by simp)

end

end LeanVM.Ram

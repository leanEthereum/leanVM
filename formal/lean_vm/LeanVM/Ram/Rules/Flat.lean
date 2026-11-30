module

public import LeanVM.Ram.Rules.CoreArrays
public import LeanVM.Ram.Rules.CoreCall
public import LeanVM.Ram.Rules.CoreData

/-!
# Two functions compiled by hand, for `ram_given`

* `memoryVector L` has the encoding of `L`, the array of its words (`encodeValue_memoryVector`),
  so its code is its argument (`memoryVectorBody`), where the compiler would build the vector by
  a loop over its `2^κ` words: `memoryVector_ramRuns`;
* a leanSPHINCS signature's layers are a dependent function of the layer, encoded as the array of
  their values, which the compiler reads at an index only when the values' type does not depend
  on it (`Rule.finFunApp`): `layerAt σ i` reads entry `i` (`layerAtBody`), `layerAt_ramRuns`, and
  `layers_eq_layerAt` sends `σ.layers i` there.
-/

namespace LeanVM.Ram.Lang.Decoder

open LeanVM.Parameters LeanVM.Semantics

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

end

end LeanVM.Ram.Lang.Decoder

namespace LeanVM.Ram.Lang.Flat

@[expose] public section

/-- `memoryVector`'s code: its argument, the memory's array. -/
def memoryVectorBody : Term := .position 1

/-- Layer `i` of a leanSPHINCS signature. -/
def layerAt (σ : Sphincs.Signature) (i : Sphincs.Layer) : Sphincs.LayerSignature i := σ.layers i

theorem layers_eq_layerAt (σ : Sphincs.Signature) (i : Sphincs.Layer) :
    σ.layers i = layerAt σ i := rfl

/-- `layerAt`'s code: entry `i` of the signature's layers, its field `2`. -/
def layerAtBody : Term :=
  .primitive .arrayGet [.field 2 (.position 0), .position 1, .literal (.constructor 0 [])]

end

end LeanVM.Ram.Lang.Flat

namespace LeanVM.Ram

open LeanVM.Ram.Lang (MachineProgram Includes encodeValue)
open LeanVM.Ram.Lang.Flat LeanVM.Ram.Lang.Decoder LeanVM.Semantics

public section

variable (P : MachineProgram) (j : ℕ)

/-- **`memoryVector`'s run**: its argument. -/
theorem memoryVector_ramRuns (hP : Includes P [(j, memoryVectorBody)]) {κ : ℕ}
    (L : MemoryImage κ) :
    RunsBody P j [encodeValue κ, encodeValue L] (encodeValue (memoryVector L)) Price.body := by
  rw [encodeValue_memoryVector]
  exact (RunsBody.intro (hP.get (List.mem_singleton_self _)) (Runs.var rfl)).of_eq (by simp)

/-- **`layerAt`'s run**: the signature's field `2`, its entry `i`. -/
theorem layerAt_ramRuns (hP : Includes P [(j, layerAtBody)]) (σ : Sphincs.Signature)
    (i : Sphincs.Layer) :
    RunsBody P j [encodeValue σ, encodeValue i] (encodeValue (layerAt σ i))
      (Price.field + Price.arrGet + Price.body) := by
  have h0 : Runs P [encodeValue σ, encodeValue i] (.field 2 (.position 0))
      (.array (Array.ofFn fun l ↦ encodeValue (σ.layers l))) (0 + Price.field) :=
    Runs.field (Runs.var rfl) rfl
  have h := Runs.arrGet (RunsList.cons h0 (RunsList.cons (Runs.var (i := 1) (v := .nat i.val) rfl)
    (RunsList.cons (Runs.val (.constructor 0 [])) RunsList.nil)))
  rw [show (Array.ofFn fun l ↦ encodeValue (σ.layers l)).getD i.val (.constructor 0 []) =
    encodeValue (layerAt σ i) by simp [layerAt, Array.getD_eq_getD_getElem?]] at h
  exact (RunsBody.intro (hP.get (List.mem_singleton_self _)) h).of_eq (by simp)

end

end LeanVM.Ram

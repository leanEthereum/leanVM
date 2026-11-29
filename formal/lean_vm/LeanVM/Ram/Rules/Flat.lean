module

public import LeanVM.Ram.Rules.CoreArrays
public import LeanVM.Ram.Rules.CoreCall
public import LeanVM.Ram.Rules.CoreData
public import LeanVM.Cost.Flat.Entry
public import LeanVM.Cost.Flat.Rules

/-!
# Two functions compiled by hand, for `ram_given`

* `memoryVector L` (`Cost/Decoder/Ends.lean`) has the encoding of `L`, the array of its words, so
  its code is its argument (`memoryVectorBody`), where the compiler would build the vector by a
  loop over its `2^κ` words: `memoryVector_ramRuns`;
* a leanSPHINCS signature's layers are a dependent function of the layer, encoded as the array of
  their values, which the compiler reads at an index only when the values' type does not depend
  on it (`Rule.finFunApp`): `layerAt σ i` (`Cost/Flat/Rules.lean`) reads entry `i`
  (`layerAtBody`), `layerAt_ramRuns`, and `layers_eq_layerAt` sends `σ.layers i` there.
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineProgram Includes encodeValue)
open LeanVM.Cost.Flat LeanVM.Cost.Decoder LeanVM.Semantics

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

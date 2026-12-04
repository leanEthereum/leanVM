module

public import Zkvm.Cost.Rules.Flat
public import Guest.Cost.Lang

/-!
# A leanSPHINCS signature's layer, compiled by hand, for `ram_given`

A leanSPHINCS signature's layers are a dependent function of the layer, encoded as the array of
their values, which the compiler reads at an index only when the values' type does not depend on it
(`Rule.finFunApp`): `layerAt σ i` reads entry `i` (`layerAtBody`), `layerAt_ramRuns`, and
`layers_eq_layerAt` sends `σ.layers i` there.
-/

namespace LeanVM.Ram.Lang.Flat

open Cost.Ram.Lang

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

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

open Cost.Ram

open Cost.Ram.Lang
open Cost.Ram.Lang (MachineProgram Includes encodeValue)
open LeanVM.Ram.Lang.Flat LeanVM.Semantics

public section

variable (P : MachineProgram) (j : ℕ)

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

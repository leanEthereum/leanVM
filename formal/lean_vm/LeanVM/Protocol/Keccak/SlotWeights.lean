/-
  LeanVM.Protocol.Keccak.SlotWeights

  `keccakSlotWeights` in closed form: the weight a claim puts on each (slot, slice), and its
  multilinear extension at the slot point.
-/

module

public import LeanVM.Protocol.Keccak.Multilinear
import LeanVM.Protocol.Keccak.Linear
import LeanVM.ToMathlib.Finset

/-!
# The slot weights

The inputs' opening weighs slot `o < 25` (lane `o` of a step's input) and slice `z` by the
claim's position weight `w_{64o + z}`, and the slots `25 … 31`, which carry `KECCAK` columns, by
nothing (`slotW`). `keccakSlotWeights slot w` (`crates/verifier/src/keccak.rs`) is, slice by
slice, the multilinear extension of these weights over the five slot bits at `slot`
(`keccakSlotWeights_getD`).
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier Finset

@[expose] public section

/-- The weight the inputs' opening puts at slot `o`, slice `z`. -/
def slotW (w : List E) (o z : ℕ) : E := if o < 25 ∧ z < 64 then w.getD (64 * o + z) 0 else 0

theorem keccakSlotWeights_length (slot w : List E) : (keccakSlotWeights slot w).length = 64 := by
  simp [keccakSlotWeights]

/-- **The verifier's slot weights** at the slot point `slot` are the weights' multilinear
extension over the slot bits, slice by slice. -/
theorem keccakSlotWeights_getD {slot : List E} (hslot : slot.length = 5) (w : List E) {z : ℕ}
    (hz : z < 64) :
    (keccakSlotWeights slot w).getD z 0 = ∑ o ∈ range (2 ^ 5), eqAt slot o * slotW w o z := by
  rw [keccakSlotWeights, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hz]
  simp only [Option.map_some, Option.getD_some]
  rw [sumE_eq_sum, ← Finset.sum_range_eq_sum_map_range, show 2 ^ 5 = 25 + 7 from rfl,
    Finset.sum_range_add]
  have h7 : ∑ x ∈ range 7, eqAt slot (25 + x) * slotW w (25 + x) z = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by rw [slotW, ite_eq_right (by omega), mul_zero]
  rw [h7, add_zero]
  refine Finset.sum_congr rfl fun o ho ↦ ?_
  have ho' := Finset.mem_range.1 ho
  rw [eqKernel_getD, hslot, ite_eq_left (by omega), slotW, ite_eq_left ⟨ho', hz⟩]

end
end LeanVM.Protocol.KeccakGkr

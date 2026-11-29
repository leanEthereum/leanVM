module

public import LeanVM.Ram.Size
public import LeanVM.Cost.FlatDecoderProgram
public import LeanVM.Cost.DecoderSize

/-!
# The flat decoder's RAM program, evaluated

A firewall (`AGENTS.md`), as `Ram/ExtractorSize.lean`: the program is `MachineProgram.ofList` of its
bodies (`flatDecoderBodies`, `Cost/FlatDecoderProgram.lean`), its bodies in order
`densify 0 flatDecoderBodies` (`ofList_toList`). One body, at index `517`, is the guest's frame
cells' table, a literal of about `190,000` numbers (`Decoder.guestLocsTableC`,
`Cost/DecoderSize.lean`): no evaluation walks it (`eval_ofList_table`).

* `decoderRam_eval`, one `decide +kernel`: the size and the length but the static data's
  (`sizeCore`, `lengthCore`), the other bodies' static data (its length, its limbs, no literal
  holding a closure), the pool's and tag records' sizes, the largest frame. These read a literal
  only to its head, and the filters test the index alone.
* The table's body is found by unfolding (`decoderRam_filter`); its cells are `1 + 247` and its
  rows' `guestLanesRowSize` (`guestLanes_rowSize`), one limb each (its numbers packed below `2^64`,
  `Cost/DecoderSize.lean`).

The index is a numeral: stated as `guestLocsTableC.costIdx`, the elaborator unfolds the index's
definition when it checks a filter on it.
-/

namespace LeanVM.Ram

open LeanVM.Cost (MachineProgram Term MachineValue flatDecoderBodies compiledFlatDecoder)
open LeanVM.Cost.Decoder

@[expose] public section

/-- **The evaluation** of all but the table. -/
theorem decoderRam_eval :
    incrFromB 0 flatDecoderBodies = true ∧
      sizeCore (densify 0 flatDecoderBodies) = 399119 ∧
      lengthCore (densify 0 flatDecoderBodies) = 166230 ∧
      ((flatDecoderBodies.filter fun p ↦ !(p.1 == 517)).map
        fun p ↦ ((termLits p.2).map litCells).sum).sum = 3940 ∧
      ((flatDecoderBodies.filter fun p ↦ !(p.1 == 517)).map
        fun p ↦ ((termLits p.2).map litLimbs).sum).sum = 3940 ∧
      (flatDecoderBodies.filter fun p ↦ !(p.1 == 517)).all
        (fun p ↦ termMax badLiteral p.2 == 0) = true ∧
      (layoutOf ⟨densify 0 flatDecoderBodies⟩).poolSize = 2667 ∧
      (layoutOf ⟨densify 0 flatDecoderBodies⟩).tagCount = 4 ∧
      (layoutOf ⟨densify 0 flatDecoderBodies⟩).maxFrame = 2654 ∧
      guestLanesList.length = 247 := by
  decide +kernel

-- The table's index, hard-coded in `decoderRam_eval` and `decoderRam_filter`.
example : guestLocsTableC.costIdx = 517 := by decide

set_option maxRecDepth 100000 in
/-- The table's body, by unfolding (no body is evaluated). -/
theorem decoderRam_filter :
    flatDecoderBodies.filter (fun p ↦ p.1 == 517) =
      [(517, .literal (natTable guestLanesList))] := by
  rfl

theorem decoderRam_ne : flatDecoderBodies ≠ [] := List.cons_ne_nil _ _

/-! ## The table -/

/-- The table's numbers are below `2^64`: the slots, and the groups' packed rows. -/
theorem guestLanes_lt : ∀ r ∈ guestLanesList, ∀ x ∈ r, x < 2 ^ 64 := by
  intro r hr x hx
  rcases List.mem_cons.1 hr with rfl | hr
  · exact of_decide_eq_true (List.all_eq_true.1 guestSlotsList_lt x hx)
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have h := packLanes_lt _ (group_rows_lt g)
      (by
        rw [List.length_map]
        exact of_decide_eq_true (List.all_eq_true.1 guestLaneGroups_le g hg))
      i
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h

/-- The table's rows' lengths and headers: `guestLanesRowSize`. -/
theorem guestLanes_rows_sum :
    (guestLanesList.map fun r ↦ r.length + 1).sum = guestLanesRowSize := by
  have hs : rowSize guestSlotsList = guestSlotsList.length + 1 :=
    Cost.rowSize_of_lt _ fun x hx ↦ of_decide_eq_true (List.all_eq_true.1 guestSlotsList_lt x hx)
  have hg : ∀ g ∈ guestLaneGroups, ((fun r : List ℕ ↦ r.length + 1) ∘
      fun g ↦ packLanes (g.map fun j ↦ guestLocsList.getD j [])) g = groupLen g + 1 := by
    intro g _
    simp only [Function.comp_apply, packLanes_length]
    unfold maxLength groupLen
    rw [List.map_map]
    rfl
  rw [← guestLanes_rowSize, guestLanesList, List.map_cons, List.sum_cons, hs, List.map_map]
  exact congrArg (guestSlotsList.length + 1 + ·) (congrArg List.sum (List.map_congr_left hg))

theorem guestLanes_row_lt : ∀ r ∈ guestLanesList, r.length < 2 ^ 64 := by
  intro r hr
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun r : List ℕ ↦ r.length + 1) hr)
  have hs := guestLanes_rows_sum
  simp only [guestLanesRowSize] at hs
  omega

theorem guestLanes_cells : litCells (natTable guestLanesList) = 189906 := by
  rw [litCells_natTable, guestLanes_rows_sum, decoderRam_eval.2.2.2.2.2.2.2.2.2]
  rfl

/-! ## The program -/

theorem decoderRam_all :
    RamSupported compiledFlatDecoder = true ∧
      (compile compiledFlatDecoder).size = 399119 + 3940 + 3940 + 2 * 189906 ∧
      jtSizeOf (densify 0 flatDecoderBodies) = 3940 + 189906 := by
  have e := eval_ofList_table decoderRam_eval.1 decoderRam_ne decoderRam_filter guestLanes_lt
    guestLanes_row_lt (by rw [decoderRam_eval.2.2.2.2.2.2.2.2.2]; decide) decoderRam_eval.2.1
    decoderRam_eval.2.2.1 decoderRam_eval.2.2.2.1 decoderRam_eval.2.2.2.2.1
    decoderRam_eval.2.2.2.2.2.1 (by rw [guestLanes_cells]; decide)
  rw [guestLanes_cells] at e
  exact e

/-- The compilation covers the flat decoder. -/
theorem decoderRam_supported : RamSupported compiledFlatDecoder = true := decoderRam_all.1

/-- **The size of the flat decoder's compilation.** -/
theorem decoderRam_size : (compile compiledFlatDecoder).size = 786811 := decoderRam_all.2.1

/-- The heap's base and the largest frame. -/
theorem decoderRam_layout :
    (layoutOf compiledFlatDecoder).heapBase + (layoutOf compiledFlatDecoder).maxFrame =
      199187 := by
  rw [show compiledFlatDecoder = MachineProgram.ofList flatDecoderBodies from rfl,
    layoutOf_ofList (IncrFrom.of_incrFromB decoderRam_eval.1) decoderRam_ne, heapBase_mk,
    decoderRam_all.2.2, decoderRam_eval.2.2.2.2.2.2.1, decoderRam_eval.2.2.2.2.2.2.2.1,
    decoderRam_eval.2.2.2.2.2.2.2.2.1]

end

end LeanVM.Ram

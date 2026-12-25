/-
  LeanVM.Guest.B1.Pcs.ShakeBody

  The deployed `shake_window` and `shake_part` are their template: one kernel check a family.
-/

module

public import LeanVM.Guest.B1.Pcs.ShakeT
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Family
meta import LeanVM.KernelRfl

/-!
# The bodies of `shake_window` and `shake_part`

`shake_window_fn`, `shake_part_fn`: each specialization is found by its index in `coreProgram`,
with the template's parameter and body (`shakeLevelsT`): a window is six levels of order bits its
constant, a part `partLevels a` levels of bits `partBits a`. One kernel evaluation a family reads
each function once (`coreRunB`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Core LeanVM.Guest LeanVM.Guest.B1 LeanVM.Guest.Memory

@[expose] public section

/-- The deployed `shake_window__L{k}`, `k < 64`, are the template at six levels. -/
private theorem shake_window_found :
    coreRunB (idxs% «shake_window__L» 0 64) (shakeWindowNames.getD · 0)
      (shapeB shakeParams fun k ↦ shakeLevelsT k 6) = true := by
  decide +kernel

/-- The deployed `shake_part__L{a}`, `a < 62`, are the template at the part's levels and bits. -/
private theorem shake_part_found :
    coreRunB (idxs% «shake_part__L» 0 62) (shakePartNames.getD · 0)
      (shapeB shakeParams fun a ↦ shakeLevelsT (partBits a) (partLevels a)) = true := by
  decide +kernel

/-- **`shake_window__L{k}` is found, with the template's body.** -/
theorem shake_window_fn {k : ℕ} (hk : k < 64) :
    ∃ f, coreProgram.find? (shakeWindowNames.getD k 0) = some f ∧ f.params = shakeParams ∧
      f.body = shakeLevelsT k 6 :=
  coreRunB_shape shake_window_found hk

/-- **`shake_part__L{a}` is found, with the template's body.** -/
theorem shake_part_fn {a : ℕ} (ha : a < 62) :
    ∃ f, coreProgram.find? (shakePartNames.getD a 0) = some f ∧ f.params = shakeParams ∧
      f.body = shakeLevelsT (partBits a) (partLevels a) :=
  coreRunB_shape shake_part_found ha

end
end LeanVM.Guest.B1.Pcs

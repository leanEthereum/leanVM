/-
  LeanVM.Guest.B1.Pcs.LeafBody

  The deployed `pcs_leaf0` and `pcs_leaf1` are their templates: one kernel check.
-/

module

public import LeanVM.Guest.B1.Pcs.LeafT
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Family
meta import LeanVM.KernelRfl

/-!
# The bodies of `pcs_leaf0` and `pcs_leaf1`

`pcs_leaf_fn`: each function is found by its index in `coreProgram`, with the templates' parameters
and its body (`pcsLeaf0T`, `pcsLeaf1T`), by one kernel evaluation (`coreRunB`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1

@[expose] public section

/-- The deployed `pcs_leaf0` and `pcs_leaf1` are the templates. -/
private theorem pcs_leaf_found :
    coreRunB [idx% «pcs_leaf0», idx% «pcs_leaf1»] (pcsLeafNames.getD · 0)
      (shapeB pcsLeafParams pcsLeafT) = true := by
  decide +kernel

/-- **The leaf function at place `i` is found, with its template's body.** -/
theorem pcs_leaf_fn {i : ℕ} (hi : i < 2) :
    ∃ f, coreProgram.find? (pcsLeafNames.getD i 0) = some f ∧ f.params = pcsLeafParams ∧
      f.body = pcsLeafT i :=
  coreRunB_shape pcs_leaf_found hi

end
end LeanVM.Guest.B1.Pcs

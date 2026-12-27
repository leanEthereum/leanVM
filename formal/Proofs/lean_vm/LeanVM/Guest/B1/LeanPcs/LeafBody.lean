/-
  LeanVM.Guest.B1.LeanPcs.LeafBody

  The deployed `lean_pcs_leaf0` and `lean_pcs_leaf1` are their templates: one kernel check.
-/

module

public import LeanVM.Guest.B1.LeanPcs.LeafT
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Family
meta import LeanVM.KernelRfl

/-!
# The bodies of `lean_pcs_leaf0` and `lean_pcs_leaf1`

`lean_pcs_leaf_fn`: each function is found by its index in `coreProgram`, with the templates' parameters
and its body (`leanPcsLeaf0T`, `leanPcsLeaf1T`), by one kernel evaluation (`coreRunB`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Core LeanVM.Guest LeanVM.Guest.B1

@[expose] public section

/-- The deployed `lean_pcs_leaf0` and `lean_pcs_leaf1` are the templates. -/
private theorem lean_pcs_leaf_found :
    coreRunB [idx% «lean_pcs_leaf0», idx% «lean_pcs_leaf1»] (leanPcsLeafNames.getD · 0)
      (shapeB leanPcsLeafParams leanPcsLeafT) = true := by
  decide +kernel

/-- **The leaf function at place `i` is found, with its template's body.** -/
theorem lean_pcs_leaf_fn {i : ℕ} (hi : i < 2) :
    ∃ f, coreProgram.find? (leanPcsLeafNames.getD i 0) = some f ∧ f.params = leanPcsLeafParams ∧
      f.body = leanPcsLeafT i :=
  coreRunB_shape lean_pcs_leaf_found hi

end
end LeanVM.Guest.B1.LeanPcs

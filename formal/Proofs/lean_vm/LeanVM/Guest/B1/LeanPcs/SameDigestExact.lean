/-
  LeanVM.Guest.B1.LeanPcs.SameDigestExact

  `lean_pcs_same_digest` has no witness hint and exact hints, by the kernel.
-/

module

public import LeanVM.Guest.Exact.Ok
public import LeanVM.Guest.Memory.NoWitness
public import LeanVM.Guest.B1.Common.NoWitMute
import LeanVM.Guest.CoreRef

/-!
# `lean_pcs_same_digest`'s hints

`lean_pcs_same_digest` is a callee of `lean_pcs_path` at a tie below the cap. Its two `limbs` hints are
pinned by the atoms around them (`Exact/Pins.lean`), so each of its valid trees is exact, and it
pops nothing.

* `lean_pcs_same_digest_noWit`: it has no witness hint;
* `lean_pcs_same_digest_exactOk`: it is exact on every valid tree.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.B1

@[expose] public section

/-- **`lean_pcs_same_digest` has no witness hint.** -/
theorem lean_pcs_same_digest_noWit : NoWitG fn_idx% «lean_pcs_same_digest» :=
  noWitG_of_callee (j := idx% «lean_pcs_path__L3_L1») (by decide +kernel)

/-- **`lean_pcs_same_digest` is exact on every valid tree.** -/
theorem lean_pcs_same_digest_exactOk : ExactOk fn_idx% «lean_pcs_same_digest» :=
  .free (exactFreeG_of_callee (j := idx% «lean_pcs_path__L3_L1») (by decide +kernel))

end
end LeanVM.Guest.B1.LeanPcs

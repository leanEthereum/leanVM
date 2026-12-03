/-
  Rv64mcFaithful.ProofF.Drop.DropGlueBusImage

  The three drops of `DropGlueBusDefs.lean` at the faithful image: each function in `liftProg fns` is its template at
  the image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008`, so its `total` applies with
  `HoleList::deallocate`'s proved contract at the image (`Deallocate.total_image`), for every stack of at least the
  generated need.

  ## Main results

  * `busLayout_image`, `columnClaims_image`, `sides_image`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueBusLayout
import Rv64mcFaithful.ProofF.Drop.DropGlueVecColumnClaim
import Rv64mcFaithful.ProofF.Drop.DropGlueSides
import Rv64mc.GenF.Link.Core
import Rv64mc.GenF.Needs
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage

namespace Rv64mc.ProofF.Drop.Bus

open MachineChecked.RiscV.Lift Rv64mc.ProofF.Alloc.Hyps

/-- **`drop_glue::<BusLayout>` of the faithful image never stops and frees the layout's two buffers.** -/
theorem busLayout_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Core.Ptr.DropGlueBusLayout ≤ need) :
    DropBusLayoutC env (liftProg GenF.fns) GenF.Idx.Core.Ptr.DropGlueBusLayout need := fun live own τ =>
  (total hae GenF.Core.Ptr.DropGlueBusLayout.tmpl_eq GenF.Core.Ptr.DropGlueBusLayout.wf
    (GenF.Core.Ptr.DropGlueBusLayout.wf.d_ALLOCATOR.trans rfl)
    (Rv64mc.ProofF.Alloc.Deallocate.total_image env le_rfl) live own τ).mono_need hn

/-- **`drop_glue::<Vec<ColumnClaim>>` of the faithful image never stops and frees the claims' point buffers, then
the claims' buffer.** -/
theorem columnClaims_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Core.Ptr.DropGlueVecColumnClaim ≤ need) :
    DropVecColumnClaimC env (liftProg GenF.fns) GenF.Idx.Core.Ptr.DropGlueVecColumnClaim need := fun live own τ =>
  (ColumnClaims.total hae GenF.Core.Ptr.DropGlueVecColumnClaim.tmpl_eq GenF.Core.Ptr.DropGlueVecColumnClaim.wf
    (GenF.Core.Ptr.DropGlueVecColumnClaim.wf.d_ALLOCATOR.trans rfl)
    (Rv64mc.ProofF.Alloc.Deallocate.total_image env le_rfl) live own τ).mono_need hn

/-- **`drop_glue::<Enumerate<IntoIter<Side, 3>>>` of the faithful image never stops and frees the remaining
tuples' buffers.** -/
theorem sides_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Core.Ptr.DropGlueEnumerateIntoIteHf1b15719 ≤ need) :
    DropSidesC env (liftProg GenF.fns) GenF.Idx.Core.Ptr.DropGlueEnumerateIntoIteHf1b15719 need := fun live own τ =>
  (Sides.total hae GenF.Core.Ptr.DropGlueEnumerateIntoIteHf1b15719.tmpl_eq
    GenF.Core.Ptr.DropGlueEnumerateIntoIteHf1b15719.wf
    (GenF.Core.Ptr.DropGlueEnumerateIntoIteHf1b15719.wf.d_ALLOCATOR.trans rfl)
    (Rv64mc.ProofF.Alloc.Deallocate.total_image env le_rfl) live own τ).mono_need hn

end Rv64mc.ProofF.Drop.Bus

/--
info: 'Rv64mc.ProofF.Drop.Bus.busLayout_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Drop.Bus.busLayout_image

/--
info: 'Rv64mc.ProofF.Drop.Bus.columnClaims_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Drop.Bus.columnClaims_image

/--
info: 'Rv64mc.ProofF.Drop.Bus.sides_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Drop.Bus.sides_image

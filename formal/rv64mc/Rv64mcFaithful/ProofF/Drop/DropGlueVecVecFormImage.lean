/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecVecFormImage

  `drop_glue::<Vec<Vec<Form>>>`'s total contract at the faithful image: its function in `liftProg fns` is the
  template at the image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008`, so `total` applies with
  `HoleList::deallocate`'s proved contract at the image (`Deallocate.total_image`, its 80 bytes of stack).

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm
import Rv64mc.GenF.Link.Core
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage

namespace Rv64mc.ProofF.Drop.VecVecForm

open MachineChecked.RiscV.Lift Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate

/-- **`drop_glue::<Vec<Vec<Form>>>` of the faithful image is total**, on the image's allocator, with
`deallocate`'s proved contract at the image. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) :
    DropSpecT env (liftProg GenF.fns) GenF.Idx.Core.Ptr.DropGlueVecVecForm (128 + 80) :=
  total hae GenF.Core.Ptr.DropGlueVecVecForm.tmpl_eq GenF.Core.Ptr.DropGlueVecVecForm.wf
    (GenF.Core.Ptr.DropGlueVecVecForm.wf.d_ALLOCATOR.trans rfl)
    (Rv64mc.ProofF.Alloc.Deallocate.total_image env le_rfl)

end Rv64mc.ProofF.Drop.VecVecForm

/--
info: 'Rv64mc.ProofF.Drop.VecVecForm.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Drop.VecVecForm.total_image

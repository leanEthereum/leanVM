/-
  Rv64mc.Proof.Drop.DropGlueVecVecFormImage

  `drop_glue::<Vec<Vec<Form>>>`'s total contract at the faithful image: its function in `liftProg fns` is the
  template at the image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008`, so `total` applies with
  `HoleList::deallocate`'s proved contract at the image (`Deallocate.total_image`, its 80 bytes of stack).

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Drop.DropGlueVecVecForm
import Rv64mc.Gen.Link.Core
import Rv64mc.Proof.Alloc.DeallocateImage

namespace Rv64mc.Proof.Drop.VecVecForm

open MachineChecked.RiscV.Lift Rv64mc.Proof.Alloc.Hyps Rv64mc.Proof.Alloc.Deallocate

/-- **`drop_glue::<Vec<Vec<Form>>>` of the faithful image is total**, on the image's allocator, with
`deallocate`'s proved contract at the image. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) :
    DropSpecT env (liftProg Gen.fns) Gen.Idx.Core.Ptr.DropGlueVecVecForm (128 + 80) :=
  total hae Gen.Core.Ptr.DropGlueVecVecForm.tmpl_eq Gen.Core.Ptr.DropGlueVecVecForm.wf
    (Gen.Core.Ptr.DropGlueVecVecForm.wf.d_ALLOCATOR.trans rfl)
    (Rv64mc.Proof.Alloc.Deallocate.total_image env le_rfl)

end Rv64mc.Proof.Drop.VecVecForm

/--
info: 'Rv64mc.Proof.Drop.VecVecForm.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Drop.VecVecForm.total_image

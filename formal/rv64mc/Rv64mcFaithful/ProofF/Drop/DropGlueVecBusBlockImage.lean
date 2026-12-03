/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecBusBlockImage

  `drop_glue::<Vec<BusBlock>>`'s total contract at the faithful image: its function in `liftProg fns` is the template
  at the image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008`, so `bb_total` applies with
  `HoleList::deallocate`'s proved contract at the image (`Deallocate.total_image`, its 80 bytes of stack), for every
  stack at least `GenF.Needs`' (`128 + 80`).

  ## Main results

  * `bb_total_image`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecBusBlock
import Rv64mc.GenF.Link.Core
import Rv64mc.GenF.Needs
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage

namespace Rv64mc.ProofF.Drop.VecVecForm

open MachineChecked.RiscV.Lift Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate

/-- **`drop_glue::<Vec<BusBlock>>` of the faithful image is total**, on the image's allocator, with `deallocate`'s
proved contract at the image, for every `need` at least its generated stack need. -/
theorem bb_total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Core.Ptr.DropGlueVecBusBlock ≤ need) :
    DropBBSpecT env (liftProg GenF.fns) GenF.Idx.Core.Ptr.DropGlueVecBusBlock need := fun live own τ =>
  (bb_total hae GenF.Core.Ptr.DropGlueVecBusBlock.tmpl_eq GenF.Core.Ptr.DropGlueVecBusBlock.wf
    (GenF.Core.Ptr.DropGlueVecBusBlock.wf.d_ALLOCATOR.trans rfl)
    (Rv64mc.ProofF.Alloc.Deallocate.total_image env le_rfl) live own τ).mono_need
    (by unfold GenF.Needs.Core.Ptr.DropGlueVecBusBlock at hn; omega)

end Rv64mc.ProofF.Drop.VecVecForm

/--
info: 'Rv64mc.ProofF.Drop.VecVecForm.bb_total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Drop.VecVecForm.bb_total_image

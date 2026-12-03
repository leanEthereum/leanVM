/-
  Rv64mcFaithful.ProofF.Drop.DropGlueLayoutImage

  `drop_glue::<Layout>`'s total contract at the faithful image: its function in `liftProg fns` is the template at the
  image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008`, so `layout_total` applies with its callees'
  proved contracts at the image, each at 208 bytes of stack: `HoleList::deallocate` (`Deallocate.total_image`),
  `drop_glue::<Vec<Vec<Form>>>` (`total_image`) and `drop_glue::<Vec<BusBlock>>` (`bb_total_image`); for every stack
  at least `GenF.Needs`' (`64 + 208`).

  ## Main results

  * `layout_total_image`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueLayout
import Rv64mcFaithful.ProofF.Drop.DropGlueVecBusBlockImage
import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecFormImage

namespace Rv64mc.ProofF.Drop.VecVecForm

open MachineChecked.RiscV.Lift Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate

/-- **`drop_glue::<Layout>` of the faithful image is total**, on the image's allocator, with its callees' proved
contracts at the image, for every `need` at least its generated stack need. -/
theorem layout_total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Core.Ptr.DropGlueLayout ≤ need) :
    DropLayoutSpecT env (liftProg GenF.fns) GenF.Idx.Core.Ptr.DropGlueLayout need := fun live own τ =>
  (layout_total hae GenF.Core.Ptr.DropGlueLayout.tmpl_eq GenF.Core.Ptr.DropGlueLayout.wf
    (GenF.Core.Ptr.DropGlueLayout.wf.d_ALLOCATOR.trans rfl)
    (Rv64mc.ProofF.Alloc.Deallocate.total_image env (by decide)) (total_image env hae)
    (bb_total_image env hae le_rfl) live own τ).mono_need
    (by unfold GenF.Needs.Core.Ptr.DropGlueLayout at hn; omega)

end Rv64mc.ProofF.Drop.VecVecForm

/--
info: 'Rv64mc.ProofF.Drop.VecVecForm.layout_total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Drop.VecVecForm.layout_total_image

/-
  Rv64mc.Proof.Drop.DropGlueLayoutImage

  `drop_glue::<Layout>`'s total contract at the faithful image: its function in `liftProg fns` is the template at the
  image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008`, so `layout_total` applies with its callees'
  proved contracts at the image, each at 208 bytes of stack: `HoleList::deallocate` (`Deallocate.total_image`),
  `drop_glue::<Vec<Vec<Form>>>` (`total_image`) and `drop_glue::<Vec<BusBlock>>` (`bb_total_image`); for every stack
  at least `Gen.Needs`' (`64 + 208`).

  ## Main results

  * `layout_total_image`
-/

import Rv64mc.Proof.Drop.DropGlueLayout
import Rv64mc.Proof.Drop.DropGlueVecBusBlockImage
import Rv64mc.Proof.Drop.DropGlueVecVecFormImage

namespace Rv64mc.Proof.Drop.VecVecForm

open MachineChecked.RiscV.Lift Rv64mc.Proof.Alloc.Hyps Rv64mc.Proof.Alloc.Deallocate

/-- **`drop_glue::<Layout>` of the faithful image is total**, on the image's allocator, with its callees' proved
contracts at the image, for every `need` at least its generated stack need. -/
theorem layout_total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : Gen.Needs.Core.Ptr.DropGlueLayout ≤ need) :
    DropLayoutSpecT env (liftProg Gen.fns) Gen.Idx.Core.Ptr.DropGlueLayout need := fun live own τ =>
  (layout_total hae Gen.Core.Ptr.DropGlueLayout.tmpl_eq Gen.Core.Ptr.DropGlueLayout.wf
    (Gen.Core.Ptr.DropGlueLayout.wf.d_ALLOCATOR.trans rfl)
    (Rv64mc.Proof.Alloc.Deallocate.total_image env (by decide)) (total_image env hae)
    (bb_total_image env hae le_rfl) live own τ).mono_need
    (by unfold Gen.Needs.Core.Ptr.DropGlueLayout at hn; omega)

end Rv64mc.Proof.Drop.VecVecForm

/--
info: 'Rv64mc.Proof.Drop.VecVecForm.layout_total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Drop.VecVecForm.layout_total_image

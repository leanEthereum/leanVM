/-
  Rv64mc.Proof.Drop.DropGlueVecStackClaimsImage

  `drop_glue::<Vec<(StackWeight, E)>>`'s total contract at the faithful image: its function in `liftProg fns` is the
  template at the image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008`, so `total` applies with
  `HoleList::deallocate`'s proved contract at the image (`Deallocate.total_image`, its 80 bytes of stack), for every
  stack of at least `Gen.Needs.Core.Ptr.DropGlueVecTStackWeightEE` bytes (its 80-byte frame and `deallocate`'s).

  ## Main results

  * `total_image`, `contract_image`
-/

import Rv64mc.Proof.Drop.DropGlueVecStackClaims
import Rv64mc.Gen.Link.Core
import Rv64mc.Gen.Needs
import Rv64mc.Proof.Alloc.DeallocateImage

namespace Rv64mc.Proof.Drop.StackClaims

open MachineChecked.RiscV.Lift Rv64mc.Proof.Alloc.Hyps

/-- **`drop_glue::<Vec<(StackWeight, E)>>` of the faithful image never stops and frees every block the vector
owns**, on the image's allocator, with `deallocate`'s proved contract at the image. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : Gen.Needs.Core.Ptr.DropGlueVecTStackWeightEE ≤ need) :
    StackClaimsDropT env (liftProg Gen.fns) Gen.Idx.Core.Ptr.DropGlueVecTStackWeightEE need :=
  fun cs bs live own τ =>
    (total hae Gen.Core.Ptr.DropGlueVecTStackWeightEE.tmpl_eq Gen.Core.Ptr.DropGlueVecTStackWeightEE.wf
      (Gen.Core.Ptr.DropGlueVecTStackWeightEE.wf.d_ALLOCATOR.trans rfl)
      (Rv64mc.Proof.Alloc.Deallocate.total_image env le_rfl) cs bs live own τ).mono_need hn

/-- **`drop_glue::<Vec<(StackWeight, E)>>` of the faithful image meets `StackClaimsDropC`** (`ContractTH`, consume,
`P = D = 0`). -/
theorem contract_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : Gen.Needs.Core.Ptr.DropGlueVecTStackWeightEE ≤ need) :
    StackClaimsDropC env (liftProg Gen.fns) Gen.Idx.Core.Ptr.DropGlueVecTStackWeightEE need :=
  (total_image env hae hn).toC

end Rv64mc.Proof.Drop.StackClaims

/--
info: 'Rv64mc.Proof.Drop.StackClaims.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Drop.StackClaims.total_image

/--
info: 'Rv64mc.Proof.Drop.StackClaims.contract_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Drop.StackClaims.contract_image

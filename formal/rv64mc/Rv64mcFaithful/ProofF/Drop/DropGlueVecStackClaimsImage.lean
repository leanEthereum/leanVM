/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecStackClaimsImage

  `drop_glue::<Vec<(StackWeight, E)>>`'s total contract at the faithful image: its function in `liftProg fns` is the
  template at the image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008`, so `total` applies with
  `HoleList::deallocate`'s proved contract at the image (`Deallocate.total_image`, its 80 bytes of stack), for every
  stack of at least `GenF.Needs.Core.Ptr.DropGlueVecTStackWeightEE` bytes (its 80-byte frame and `deallocate`'s).

  ## Main results

  * `total_image`, `contract_image`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecStackClaims
import Rv64mc.GenF.Link.Core
import Rv64mc.GenF.Needs
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage

namespace Rv64mc.ProofF.Drop.StackClaims

open MachineChecked.RiscV.Lift Rv64mc.ProofF.Alloc.Hyps

/-- **`drop_glue::<Vec<(StackWeight, E)>>` of the faithful image never stops and frees every block the vector
owns**, on the image's allocator, with `deallocate`'s proved contract at the image. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Core.Ptr.DropGlueVecTStackWeightEE ≤ need) :
    StackClaimsDropT env (liftProg GenF.fns) GenF.Idx.Core.Ptr.DropGlueVecTStackWeightEE need :=
  fun cs bs live own τ =>
    (total hae GenF.Core.Ptr.DropGlueVecTStackWeightEE.tmpl_eq GenF.Core.Ptr.DropGlueVecTStackWeightEE.wf
      (GenF.Core.Ptr.DropGlueVecTStackWeightEE.wf.d_ALLOCATOR.trans rfl)
      (Rv64mc.ProofF.Alloc.Deallocate.total_image env le_rfl) cs bs live own τ).mono_need hn

/-- **`drop_glue::<Vec<(StackWeight, E)>>` of the faithful image meets `StackClaimsDropC`** (`ContractTH`, consume,
`P = D = 0`). -/
theorem contract_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Core.Ptr.DropGlueVecTStackWeightEE ≤ need) :
    StackClaimsDropC env (liftProg GenF.fns) GenF.Idx.Core.Ptr.DropGlueVecTStackWeightEE need :=
  (total_image env hae hn).toC

end Rv64mc.ProofF.Drop.StackClaims

/--
info: 'Rv64mc.ProofF.Drop.StackClaims.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Drop.StackClaims.total_image

/--
info: 'Rv64mc.ProofF.Drop.StackClaims.contract_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Drop.StackClaims.contract_image

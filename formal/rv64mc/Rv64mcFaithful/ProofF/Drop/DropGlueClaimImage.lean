/-
  Rv64mcFaithful.ProofF.Drop.DropGlueClaimImage

  `drop_glue::<keccak::Claim>`'s total contract at the faithful image: its function in `liftProg fns` is the template
  at the image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008`, so `total` applies with
  `HoleList::deallocate`'s proved contract at the image (`Deallocate.total_image`, its 80 bytes of stack), for every
  stack of at least `GenF.Needs.Core.Ptr.DropGlueClaim` bytes (its 32-byte frame and `deallocate`'s).

  ## Main results

  * `total_image`, `contract_image`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueClaim
import Rv64mc.GenF.Link.Core
import Rv64mc.GenF.Needs
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage

namespace Rv64mc.ProofF.Drop.Claim

open MachineChecked.RiscV.Lift Rv64mc.ProofF.Alloc.Hyps

/-- **`drop_glue::<keccak::Claim>` of the faithful image never stops and frees the claim's buffers**, on the image's
allocator, with `deallocate`'s proved contract at the image. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Core.Ptr.DropGlueClaim ≤ need) :
    ClaimDropT env (liftProg GenF.fns) GenF.Idx.Core.Ptr.DropGlueClaim need := fun c bs live own τ =>
  (total hae GenF.Core.Ptr.DropGlueClaim.tmpl_eq GenF.Core.Ptr.DropGlueClaim.wf
    (GenF.Core.Ptr.DropGlueClaim.wf.d_ALLOCATOR.trans rfl)
    (Rv64mc.ProofF.Alloc.Deallocate.total_image env le_rfl) c bs live own τ).mono_need hn

/-- **`drop_glue::<keccak::Claim>` of the faithful image meets `ClaimDropC`** (`ContractTH`, consume, `P = D = 0`). -/
theorem contract_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Core.Ptr.DropGlueClaim ≤ need) :
    ClaimDropC env (liftProg GenF.fns) GenF.Idx.Core.Ptr.DropGlueClaim need :=
  (total_image env hae hn).toC

end Rv64mc.ProofF.Drop.Claim

/--
info: 'Rv64mc.ProofF.Drop.Claim.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Drop.Claim.total_image

/--
info: 'Rv64mc.ProofF.Drop.Claim.contract_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Drop.Claim.contract_image

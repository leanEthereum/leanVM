/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecPairsImage

  `drop_glue::<Vec<(Vec<E>, Vec<E>)>>`'s total contract at the faithful image: its function in `liftProg fns` is the
  template at the image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008`, so `total` applies with
  `HoleList::deallocate`'s proved contract at the image (`Deallocate.total_image`, its 80 bytes of stack), for every
  stack of at least `GenF.Needs.Core.Ptr.DropGlueVecTVecEVecEE` bytes (its 64-byte frame and `deallocate`'s).

  ## Main results

  * `total_image`, `contract_image`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecPairs
import Rv64mc.GenF.Link.Core
import Rv64mc.GenF.Needs
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage

namespace Rv64mc.ProofF.Drop.VecPairs

open MachineChecked.RiscV.Lift Rv64mc.ProofF.Alloc.Hyps

/-- **`drop_glue::<Vec<(Vec<E>, Vec<E>)>>` of the faithful image never stops and frees every block the vector
owns**, on the image's allocator, with `deallocate`'s proved contract at the image. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Core.Ptr.DropGlueVecTVecEVecEE ≤ need) :
    VecPairsDropT env (liftProg GenF.fns) GenF.Idx.Core.Ptr.DropGlueVecTVecEVecEE need := fun ps bs live own τ =>
  (total hae GenF.Core.Ptr.DropGlueVecTVecEVecEE.tmpl_eq GenF.Core.Ptr.DropGlueVecTVecEVecEE.wf
    (GenF.Core.Ptr.DropGlueVecTVecEVecEE.wf.d_ALLOCATOR.trans rfl)
    (Rv64mc.ProofF.Alloc.Deallocate.total_image env le_rfl) ps bs live own τ).mono_need hn

/-- **`drop_glue::<Vec<(Vec<E>, Vec<E>)>>` of the faithful image meets `VecPairsDropC`** (`ContractTH`, consume,
`P = D = 0`). -/
theorem contract_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Core.Ptr.DropGlueVecTVecEVecEE ≤ need) :
    VecPairsDropC env (liftProg GenF.fns) GenF.Idx.Core.Ptr.DropGlueVecTVecEVecEE need :=
  (total_image env hae hn).toC

end Rv64mc.ProofF.Drop.VecPairs

/--
info: 'Rv64mc.ProofF.Drop.VecPairs.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Drop.VecPairs.total_image

/--
info: 'Rv64mc.ProofF.Drop.VecPairs.contract_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Drop.VecPairs.contract_image

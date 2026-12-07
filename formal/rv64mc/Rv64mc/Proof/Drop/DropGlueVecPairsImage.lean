/-
  Rv64mc.Proof.Drop.DropGlueVecPairsImage

  `drop_glue::<Vec<(Vec<E>, Vec<E>)>>`'s total contract at the faithful image: its function in `liftProg fns` is the
  template at the image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008`, so `total` applies with
  `HoleList::deallocate`'s proved contract at the image (`Deallocate.total_image`, its 80 bytes of stack), for every
  stack of at least `Gen.Needs.Core.Ptr.DropGlueVecTVecEVecEE` bytes (its 64-byte frame and `deallocate`'s).

  ## Main results

  * `total_image`, `contract_image`
-/

import Rv64mc.Proof.Drop.DropGlueVecPairs
import Rv64mc.Gen.Link.Core
import Rv64mc.Gen.Needs
import Rv64mc.Proof.Alloc.DeallocateImage

namespace Rv64mc.Proof.Drop.VecPairs

open MachineChecked.RiscV.Lift Rv64mc.Proof.Alloc.Hyps

/-- **`drop_glue::<Vec<(Vec<E>, Vec<E>)>>` of the faithful image never stops and frees every block the vector
owns**, on the image's allocator, with `deallocate`'s proved contract at the image. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : Gen.Needs.Core.Ptr.DropGlueVecTVecEVecEE ≤ need) :
    VecPairsDropT env (liftProg Gen.fns) Gen.Idx.Core.Ptr.DropGlueVecTVecEVecEE need := fun ps bs live own τ =>
  (total hae Gen.Core.Ptr.DropGlueVecTVecEVecEE.tmpl_eq Gen.Core.Ptr.DropGlueVecTVecEVecEE.wf
    (Gen.Core.Ptr.DropGlueVecTVecEVecEE.wf.d_ALLOCATOR.trans rfl)
    (Rv64mc.Proof.Alloc.Deallocate.total_image env le_rfl) ps bs live own τ).mono_need hn

/-- **`drop_glue::<Vec<(Vec<E>, Vec<E>)>>` of the faithful image meets `VecPairsDropC`** (`ContractTH`, consume,
`P = D = 0`). -/
theorem contract_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : Gen.Needs.Core.Ptr.DropGlueVecTVecEVecEE ≤ need) :
    VecPairsDropC env (liftProg Gen.fns) Gen.Idx.Core.Ptr.DropGlueVecTVecEVecEE need :=
  (total_image env hae hn).toC

end Rv64mc.Proof.Drop.VecPairs

/--
info: 'Rv64mc.Proof.Drop.VecPairs.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Drop.VecPairs.total_image

/--
info: 'Rv64mc.Proof.Drop.VecPairs.contract_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Drop.VecPairs.contract_image

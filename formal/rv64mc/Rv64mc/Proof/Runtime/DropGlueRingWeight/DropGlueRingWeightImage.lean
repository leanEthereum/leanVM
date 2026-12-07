/-
  Rv64mc.Proof.Runtime.DropGlueRingWeight.DropGlueRingWeightImage

  **`drop_glue::<RingWeight>` of the faithful image meets `RingWeightDropC`** (`total_image`), on the image's
  allocator, with `deallocate`'s proved contract at the image.

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Runtime.DropGlueRingWeight.DropGlueRingWeight
import Rv64mc.Gen.Link.Core
import Rv64mc.Gen.Needs
import Rv64mc.Proof.Alloc.DeallocateImage

namespace Rv64mc.Proof.Runtime.DropGlueRingWeight

open MachineChecked.RiscV.Lift Rv64mc.Heap

/-- **`drop_glue::<RingWeight>` of the faithful image meets `RingWeightDropC`**, on the image's allocator, for every
`need` at least its generated need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : Gen.Needs.Core.Ptr.DropGlueRingWeight ≤ need) :
    Shared.RingWeightDropC env (liftProg Gen.fns) Gen.Idx.Core.Ptr.DropGlueRingWeight need :=
  fun pt cs bp bc live own τ =>
    (total hae Gen.Core.Ptr.DropGlueRingWeight.tmpl_eq Gen.Core.Ptr.DropGlueRingWeight.wf
      (Gen.Core.Ptr.DropGlueRingWeight.wf.d_ALLOCATOR.trans rfl)
      (Rv64mc.Proof.Alloc.Deallocate.total_image env le_rfl) pt cs bp bc live own τ).mono_need hn

end Rv64mc.Proof.Runtime.DropGlueRingWeight

/-- info: 'Rv64mc.Proof.Runtime.DropGlueRingWeight.total_image' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Runtime.DropGlueRingWeight.total_image

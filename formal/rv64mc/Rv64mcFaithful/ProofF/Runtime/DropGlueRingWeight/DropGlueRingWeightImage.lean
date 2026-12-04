/-
  Rv64mcFaithful.ProofF.Runtime.DropGlueRingWeight.DropGlueRingWeightImage

  **`drop_glue::<RingWeight>` of the faithful image meets `RingWeightDropC`** (`total_image`), on the image's
  allocator, with `deallocate`'s proved contract at the image.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Runtime.DropGlueRingWeight.DropGlueRingWeight
import Rv64mc.GenF.Link.Core
import Rv64mc.GenF.Needs
import Rv64mcFaithful.ProofF.Alloc.DeallocateImage

namespace Rv64mc.ProofF.Runtime.DropGlueRingWeight

open MachineChecked.RiscV.Lift Rv64mc.Heap

/-- **`drop_glue::<RingWeight>` of the faithful image meets `RingWeightDropC`**, on the image's allocator, for every
`need` at least its generated need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Core.Ptr.DropGlueRingWeight ≤ need) :
    Shared.RingWeightDropC env (liftProg GenF.fns) GenF.Idx.Core.Ptr.DropGlueRingWeight need :=
  fun pt cs bp bc live own τ =>
    (total hae GenF.Core.Ptr.DropGlueRingWeight.tmpl_eq GenF.Core.Ptr.DropGlueRingWeight.wf
      (GenF.Core.Ptr.DropGlueRingWeight.wf.d_ALLOCATOR.trans rfl)
      (Rv64mc.ProofF.Alloc.Deallocate.total_image env le_rfl) pt cs bp bc live own τ).mono_need hn

end Rv64mc.ProofF.Runtime.DropGlueRingWeight

/-- info: 'Rv64mc.ProofF.Runtime.DropGlueRingWeight.total_image' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Runtime.DropGlueRingWeight.total_image

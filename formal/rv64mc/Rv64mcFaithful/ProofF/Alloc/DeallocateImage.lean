/-
  Rv64mcFaithful.ProofF.Alloc.DeallocateImage

  `HoleList::deallocate`'s corrected total contract at the faithful image: its function in `liftProg fns` is the
  template at the image's link (`tmpl_eq`), so `total` applies, with its 80 bytes of frame.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Alloc.Deallocate
import Rv64mc.GenF.Link.Misc

namespace Rv64mc.ProofF.Alloc.Deallocate

open MachineChecked.RiscV.Lift

/-- **`HoleList::deallocate` of the faithful image is total** (`DeallocSpecTC`), in every environment, with at least
its 80 bytes of stack. -/
theorem total_image (env : EnvH) {need : Nat} (hn : 80 ≤ need) :
    DeallocSpecTC env (liftProg GenF.fns) GenF.Idx.LinkedListAllocator.Hole.HoleList.Deallocate need :=
  total GenF.LinkedListAllocator.Hole.HoleList.Deallocate.tmpl_eq hn

end Rv64mc.ProofF.Alloc.Deallocate

/--
info: 'Rv64mc.ProofF.Alloc.Deallocate.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Alloc.Deallocate.total_image

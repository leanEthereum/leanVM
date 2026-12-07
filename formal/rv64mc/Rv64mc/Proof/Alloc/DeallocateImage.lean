/-
  Rv64mc.Proof.Alloc.DeallocateImage

  `HoleList::deallocate`'s corrected total contract at the faithful image: its function in `liftProg fns` is the
  template at the image's link (`tmpl_eq`), so `total` applies, with its 80 bytes of frame.

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Alloc.Deallocate
import Rv64mc.Gen.Link.Misc

namespace Rv64mc.Proof.Alloc.Deallocate

open MachineChecked.RiscV.Lift

/-- **`HoleList::deallocate` of the faithful image is total** (`DeallocSpecTC`), in every environment, with at least
its 80 bytes of stack. -/
theorem total_image (env : EnvH) {need : Nat} (hn : 80 ≤ need) :
    DeallocSpecTC env (liftProg Gen.fns) Gen.Idx.LinkedListAllocator.Hole.HoleList.Deallocate need :=
  total Gen.LinkedListAllocator.Hole.HoleList.Deallocate.tmpl_eq hn

end Rv64mc.Proof.Alloc.Deallocate

/--
info: 'Rv64mc.Proof.Alloc.Deallocate.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Alloc.Deallocate.total_image

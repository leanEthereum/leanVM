/-
  Rv64mc.Proof.Alloc.AllocateFirstFitImage

  `allocate_first_fit`'s total contract at the faithful image: its function in `liftProg fns` is the template at the
  image's link (`tmpl_eq`), so `total` applies.

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Alloc.AllocateFirstFit
import Rv64mc.Gen.Link.Misc

namespace Rv64mc.Proof.Alloc.AllocateFirstFit

open MachineChecked.RiscV.Lift

/-- **`allocate_first_fit` of the faithful image is total**, in every environment. -/
theorem total_image (env : EnvH) :
    AffSpecT env (liftProg Gen.fns) Gen.Idx.LinkedListAllocator.Hole.HoleList.AllocateFirstFit :=
  total Gen.LinkedListAllocator.Hole.HoleList.AllocateFirstFit.tmpl_eq

end Rv64mc.Proof.Alloc.AllocateFirstFit

/--
info: 'Rv64mc.Proof.Alloc.AllocateFirstFit.total_image' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Alloc.AllocateFirstFit.total_image

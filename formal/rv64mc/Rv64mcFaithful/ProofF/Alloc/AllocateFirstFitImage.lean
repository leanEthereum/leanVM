/-
  Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage

  `allocate_first_fit`'s total contract at the faithful image: its function in `liftProg fns` is the template at the
  image's link (`tmpl_eq`), so `total` applies.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFit
import Rv64mc.GenF.Link.Misc

namespace Rv64mc.ProofF.Alloc.AllocateFirstFit

open MachineChecked.RiscV.Lift

/-- **`allocate_first_fit` of the faithful image is total**, in every environment. -/
theorem total_image (env : EnvH) :
    AffSpecT env (liftProg GenF.fns) GenF.Idx.LinkedListAllocator.Hole.HoleList.AllocateFirstFit :=
  total GenF.LinkedListAllocator.Hole.HoleList.AllocateFirstFit.tmpl_eq

end Rv64mc.ProofF.Alloc.AllocateFirstFit

/--
info: 'Rv64mc.ProofF.Alloc.AllocateFirstFit.total_image' depends on axioms: [propext, Classical.choice,
  Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Alloc.AllocateFirstFit.total_image

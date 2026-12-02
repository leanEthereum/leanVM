/-
  Rv64mcFaithful.ProofF.Whir.LanesOfImage

  **`lanes_of` at the faithful image** (`verify_whir::<verify_stacked_opening::{closure#1}>::{closure#0}`): its
  function in `liftProg fns` is the template at the image's link (`tmpl_eq`, `wf`), whose two `ALLOCATOR` references
  are at `0xa0002008`, so `total` applies with `allocate_first_fit`'s and `halt`'s proved contracts at the image.
  No hypothesis but the image's allocator.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Whir.LanesOf
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.Halt
import Rv64mc.GenF.Link.Verifier.Whir
import Rv64mc.GenF.Needs

namespace Rv64mc.ProofF.Whir.LanesOf

open MachineChecked.RiscV.Lift

/-- **`lanes_of` of the faithful image meets `LanesOfC`**, on the image's allocator, at every stack of at least its
generated need. -/
theorem total_image {env : EnvH} (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hneed : GenF.Needs.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0 ≤ need) :
    LanesOfC env (liftProg GenF.fns) GenF.Idx.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0 need :=
  total GenF.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0.tmpl_eq
    GenF.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1.Closure0.wf hae rfl rfl
    (Alloc.AllocateFirstFit.total_image env) (Alloc.Halt.halt_image env) hneed

end Rv64mc.ProofF.Whir.LanesOf

/--
info: 'Rv64mc.ProofF.Whir.LanesOf.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Rv64mc.ProofF.Whir.LanesOf.total_image

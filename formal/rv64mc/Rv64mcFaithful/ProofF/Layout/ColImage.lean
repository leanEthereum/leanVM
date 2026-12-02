/-
  Rv64mcFaithful.ProofF.Layout.ColImage

  `verifier::layout::col`'s total contract at the faithful image: its function in `liftProg fns` is the template at
  the image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008`, so `total` applies with
  `allocate_first_fit`'s and `halt`'s proved contracts at the image and `E::pow`'s frozen contract (`EPowC`, track
  F's, transcribed in `Layout/Callees.lean`) as the hypothesis `hP`.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Layout.Col
import Rv64mc.GenF.Link.Verifier.Layout
import Rv64mc.GenF.Needs
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.Halt

namespace Rv64mc.ProofF.Layout.Col

open MachineChecked.RiscV.Lift Rv64mc.ProofF.Layout.Hyp

/-- **`col` of the faithful image is total** (`ColC`), on the image's allocator, for every `need` at least its
generated stack need, given `E::pow`'s frozen contract at its own need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Verifier.Layout.Col ≤ need)
    (hP : EPowC env (liftProg GenF.fns) GenF.Idx.Verifier.Field.E.Pow GenF.Needs.Verifier.Field.E.Pow) :
    ColC env (liftProg GenF.fns) GenF.Idx.Verifier.Layout.Col need :=
  total hae GenF.Verifier.Layout.Col.tmpl_eq GenF.Verifier.Layout.Col.wf rfl
    (by simp only [GenF.Needs.Verifier.Layout.Col, GenF.Needs.Verifier.Field.E.Pow] at hn ⊢; omega)
    (Alloc.AllocateFirstFit.total_image env) hP (Alloc.Halt.halt_image env)

end Rv64mc.ProofF.Layout.Col

/--
info: 'Rv64mc.ProofF.Layout.Col.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Col.total_image

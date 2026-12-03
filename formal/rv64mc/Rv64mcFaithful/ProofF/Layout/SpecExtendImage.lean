/-
  Rv64mcFaithful.ProofF.Layout.SpecExtendImage

  `<Vec<Form> as SpecExtend<&Form, slice::Iter<Form>>>::spec_extend`'s total contract at the faithful image: its
  function in `liftProg fns` is the template at the image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at
  `0xa0002008`, so `total` applies with the proved contracts at the image of `allocate_first_fit` and
  `do_reserve_and_handle` (`alloc_image_c`, on the image's heap, whose end is 8-aligned), `memcpy` and `halt`.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Layout.SpecExtend
import Rv64mc.GenF.Link.Alloc.Vec
import Rv64mc.GenF.Needs
import Rv64mcFaithful.ProofF.Mem.Closure
import Rv64mcFaithful.ProofF.Alloc.Halt

namespace Rv64mc.ProofF.Layout.SpecExtend

open MachineChecked.RiscV.Lift

/-- **`spec_extend` of the faithful image is total** (`SpecExtendFormC`), on the image's allocator, for every `need`
at least its generated stack need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend ≤ need) :
    SpecExtendFormC env (liftProg GenF.fns) GenF.Idx.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend
      need := by
  obtain ⟨hF, -, -, -, hG⟩ := Mem.Closure.alloc_image_c env (by rw [hae]; decide)
  exact total hae GenF.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.tmpl_eq
    GenF.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.wf rfl
    (needM := 16) (needR := 224)
    (by simp only [GenF.Needs.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend] at hn; omega)
    hF (Mem.Closure.memcpy_image env (le_refl 16)) (hG 224 (le_refl 224)).2.2.2.2.2.2.2.2
    (Alloc.Halt.halt_image env)

end Rv64mc.ProofF.Layout.SpecExtend

/--
info: 'Rv64mc.ProofF.Layout.SpecExtend.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.SpecExtend.total_image

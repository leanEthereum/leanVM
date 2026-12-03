/-
  Rv64mcFaithful.ProofF.Layout.ConcatImage

  `<[&[Form]] as Concat<Form>>::concat`'s total contract at the faithful image: its function in `liftProg fns` is the
  template at the image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008`, so `total` applies with
  `allocate_first_fit`'s and `halt`'s proved contracts at the image, the bound's constant `isize::MAX / 24` at
  `0xa0000388` among the static data (`hd`), and `spec_extend`'s contract (`SpecExtendFormC`) as the hypothesis `hS`.

  ## Main results

  * `total_image`
-/

import Rv64mcFaithful.ProofF.Layout.Concat
import Rv64mc.GenF.Link.Alloc
import Rv64mc.GenF.Needs
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitImage
import Rv64mcFaithful.ProofF.Alloc.Halt

namespace Rv64mc.ProofF.Layout.Concat

open MachineChecked.RiscV.Lift

/-- **`concat` of the faithful image is total** (`ConcatFormC`), on the image's allocator, for every `need` at least
its generated stack need, given the bound's constant in the static data and `spec_extend`'s contract at its own
need. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : GenF.Needs.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat ≤ need)
    (hd : (0xa0000388#64, 0x0555555555555555#64) ∈ env.data)
    (hS : SpecExtendFormC env (liftProg GenF.fns)
      GenF.Idx.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend
      GenF.Needs.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend) :
    ConcatFormC env (liftProg GenF.fns) GenF.Idx.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat need :=
  total hae GenF.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.tmpl_eq
    GenF.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.wf rfl hd
    (by
      simp only [GenF.Needs.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat,
        GenF.Needs.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend] at hn ⊢
      omega)
    (Alloc.AllocateFirstFit.total_image env) hS (Alloc.Halt.halt_image env)

end Rv64mc.ProofF.Layout.Concat

/--
info: 'Rv64mc.ProofF.Layout.Concat.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Concat.total_image

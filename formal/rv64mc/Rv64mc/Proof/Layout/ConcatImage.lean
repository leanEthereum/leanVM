/-
  Rv64mc.Proof.Layout.ConcatImage

  `<[&[Form]] as Concat<Form>>::concat`'s total contract at the faithful image: its function in `liftProg fns` is the
  template at the image's link (`tmpl_eq`, `wf`), whose `ALLOCATOR` is at `0xa0002008`, so `total` applies with
  `allocate_first_fit`'s and `halt`'s proved contracts at the image, the bound's constant `isize::MAX / 24` at
  `0xa0000388` among the static data (`hd`), and `spec_extend`'s contract at the image (`SpecExtend.total_image`).

  ## Main results

  * `total_image`
-/

import Rv64mc.Proof.Layout.Concat
import Rv64mc.Proof.Layout.SpecExtendImage
import Rv64mc.Gen.Link.Alloc
import Rv64mc.Gen.Needs
import Rv64mc.Proof.Alloc.AllocateFirstFitImage
import Rv64mc.Proof.Alloc.Halt

namespace Rv64mc.Proof.Layout.Concat

open MachineChecked.RiscV.Lift

/-- **`concat` of the faithful image is total** (`ConcatFormC`), on the image's allocator, for every `need` at least
its generated stack need, given the bound's constant in the static data. -/
theorem total_image (env : EnvH) (hae : env.alloc = AllocEnv.image) {need : Nat}
    (hn : Gen.Needs.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat ≤ need)
    (hd : (0xa0000388#64, 0x0555555555555555#64) ∈ env.data) :
    ConcatFormC env (liftProg Gen.fns) Gen.Idx.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat need :=
  total hae Gen.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.tmpl_eq
    Gen.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.wf rfl hd
    (by
      simp only [Gen.Needs.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat,
        Gen.Needs.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend] at hn ⊢
      omega)
    (Alloc.AllocateFirstFit.total_image env) (SpecExtend.total_image env hae le_rfl)
    (Alloc.Halt.halt_image env)

end Rv64mc.Proof.Layout.Concat

/--
info: 'Rv64mc.Proof.Layout.Concat.total_image' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.Proof.Layout.Concat.total_image

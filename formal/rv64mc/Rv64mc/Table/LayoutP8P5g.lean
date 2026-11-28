/-
  Rv64mc.Table.LayoutP8P5g

  Functional contracts at the image (wave 8, track P5, batch 7): each a total contract whose postcondition states
  the values (`…F`), and the windowed partial contract it gives (`…W`).

  ## Main results

  * `specExtendFormF`, `specExtendFormW`: `Vec<Form>::spec_extend` from a slice clones its source's `Form`s (given
    its bound's word in the static data)
  * `concatFormF`, `concatFormW`: `<[&[Form]] as Concat<Form>>::concat` concatenates its three slices (given its
    bound's word and `spec_extend`'s in the static data)
-/

import Rv64mc.Table.FormT6c
import Rv64mc.Table.LayoutP8P5c
import Rv64mc.Proof.Layout.SpecExtendFormF
import Rv64mc.Proof.Layout.ConcatFormF

namespace Rv64mc.Table.LayoutP8P5g

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `<Vec<Form> as SpecExtend<&Form, slice::Iter<Form>>>::spec_extend` (function 202) clones its source, total,
    given its bound's word in the static data. -/
theorem specExtendFormF (hd : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    SpecExtendFormF.SpecF env (liftProg fns) Idx.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend
      Needs.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend :=
  SpecExtendFormF.totalF env _ _ Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link
    Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.tmpl_eq
    Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.wf hd (by decide) (by decide) (by decide)
    (by decide) (Table.AllocT.reserveForm env hnext hend) (Table.RuntimeT.alloc env hnext hend)
    (Table.LayoutP8P5c.cloneUsizeF env hnext hend) (Table.RuntimeT.handleError env)

/-- **Its windowed partial contract.** -/
theorem specExtendFormW (hd : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    SpecExtendFormF.specW env (liftProg fns) Idx.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend
      Needs.Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend :=
  SpecExtendFormF.ofF (specExtendFormF env hnext hend hd)

/-- `<[&[Form]] as Concat<Form>>::concat` (function 199) concatenates its slices, total, given its bound's word and
    `spec_extend`'s in the static data. -/
theorem concatFormF
    (hd : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    ConcatFormF.SpecF env (liftProg fns) Idx.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat
      Needs.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat :=
  ConcatFormF.totalF env _ _ Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link
    Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.tmpl_eq Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.wf hd
    (by decide) (by decide) (by decide) (Table.RuntimeT.alloc env hnext hend) (specExtendFormF env hnext hend hds)
    (Table.RuntimeT.handleError env)

/-- **Its windowed partial contract.** -/
theorem concatFormW
    (hd : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    ConcatFormF.specW env (liftProg fns) Idx.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat
      Needs.Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat :=
  ConcatFormF.ofF (concatFormF env hnext hend hd hds)

end Rv64mc.Table.LayoutP8P5g

/-- info: 'Rv64mc.Table.LayoutP8P5g.specExtendFormF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5g.specExtendFormF

/-- info: 'Rv64mc.Table.LayoutP8P5g.specExtendFormW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5g.specExtendFormW

/-- info: 'Rv64mc.Table.LayoutP8P5g.concatFormF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5g.concatFormF

/-- info: 'Rv64mc.Table.LayoutP8P5g.concatFormW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5g.concatFormW

/-
  Rv64mc.Table.LayoutP8P5g

  Functional contracts at the image (wave 8, track P5, batch 7): each a total contract whose postcondition states
  the values (`…F`), and the windowed partial contract it gives (`…W`).

  ## Main results

  * `specExtendFormF`, `specExtendFormW`: `Vec<Form>::spec_extend` from a slice clones its source's `Form`s (given
    its bound's word in the static data)
  * `concatFormF`, `concatFormW`: `<[&[Form]] as Concat<Form>>::concat` concatenates its three slices (given its
    bound's word and `spec_extend`'s in the static data)
  * `countedF`, `countedW`: `Flushes::counted` returns `Model.FlushesRust.counted` (given `clmul_low`'s constant and
    `concat`'s and `spec_extend`'s bounds' words)
  * `memoryF`, `memoryW`: `Flushes::memory` returns `Model.FlushesRust.memory` (the same hypotheses)
  * `memoryColsF`, `memoryColsW`: `Flushes::memory_cols` returns `Model.FlushesRust.memoryCols` (the same
    hypotheses)
-/

import Rv64mc.Table.FormT6c
import Rv64mc.Table.LayoutP8P5c
import Rv64mc.Proof.Layout.SpecExtendFormF
import Rv64mc.Proof.Layout.ConcatFormF
import Rv64mc.Proof.Layout.CountedF
import Rv64mc.Proof.Layout.MemoryF
import Rv64mc.Proof.Layout.MemoryColsF
import Rv64mc.Table.FlushesT6e
import Rv64mc.Table.LayoutP8P5b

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

/-- `Flushes::counted` (function 198) returns `Model.FlushesRust.counted`, total, given `clmul_low`'s constant and
    `concat`'s and `spec_extend`'s bounds' words in the static data. -/
theorem countedF (hd : FieldT.ClmulTable env)
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    CountedF.SpecF env (liftProg fns) Idx.Verifier.Layout.Flushes.Counted Needs.Verifier.Layout.Flushes.Counted :=
  CountedF.totalF env _ _ _ Verifier.Layout.Flushes.Counted.tmpl_eq Verifier.Layout.Flushes.Counted.wf
    (by decide) (by decide) (by decide) (concatFormF env hnext hend hdc hds) (Table.FormT6e.colAl env hnext hend hd)
    (Table.FlushesT6e.pairForm env hnext hend) (Table.LayoutP8P5b.pairF env hnext hend)

/-- **Its windowed partial contract.** -/
theorem countedW (hd : FieldT.ClmulTable env)
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    CountedF.specW env (liftProg fns) Idx.Verifier.Layout.Flushes.Counted Needs.Verifier.Layout.Flushes.Counted :=
  CountedF.ofF (countedF env hnext hend hd hdc hds)

/-- `Flushes::memory` (function 197) returns `Model.FlushesRust.memory`, total, given `clmul_low`'s constant and
    `concat`'s and `spec_extend`'s bounds' words in the static data. -/
theorem memoryF (hd : FieldT.ClmulTable env)
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    MemoryF.SpecF env (liftProg fns) Idx.Verifier.Layout.Flushes.Memory Needs.Verifier.Layout.Flushes.Memory :=
  MemoryF.totalF env _ _ _ Verifier.Layout.Flushes.Memory.tmpl_eq Verifier.Layout.Flushes.Memory.wf
    (by decide) (by decide) (by decide) (Table.FormT6e.constantAl env hnext hend)
    (Table.FormT6e.colAl env hnext hend hd) (countedF env hnext hend hd hdc hds)

/-- **Its windowed partial contract.** -/
theorem memoryW (hd : FieldT.ClmulTable env)
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    MemoryF.specW env (liftProg fns) Idx.Verifier.Layout.Flushes.Memory Needs.Verifier.Layout.Flushes.Memory :=
  MemoryF.ofF (memoryF env hnext hend hd hdc hds)

/-- `Flushes::memory_cols` (function 196) returns `Model.FlushesRust.memoryCols`, total, given `clmul_low`'s
    constant and `concat`'s and `spec_extend`'s bounds' words in the static data. -/
theorem memoryColsF (hd : FieldT.ClmulTable env)
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    MemoryColsF.SpecF env (liftProg fns) Idx.Verifier.Layout.Flushes.MemoryCols
      Needs.Verifier.Layout.Flushes.MemoryCols :=
  MemoryColsF.totalF env _ _ _ Verifier.Layout.Flushes.MemoryCols.tmpl_eq Verifier.Layout.Flushes.MemoryCols.wf
    (by decide) (by decide) (by decide) (Table.FormT6e.constantAl env hnext hend)
    (Table.FormT6e.colAl env hnext hend hd) (memoryF env hnext hend hd hdc hds)

/-- **Its windowed partial contract.** -/
theorem memoryColsW (hd : FieldT.ClmulTable env)
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    MemoryColsF.specW env (liftProg fns) Idx.Verifier.Layout.Flushes.MemoryCols
      Needs.Verifier.Layout.Flushes.MemoryCols :=
  MemoryColsF.ofF (memoryColsF env hnext hend hd hdc hds)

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

/-- info: 'Rv64mc.Table.LayoutP8P5g.countedF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5g.countedF

/-- info: 'Rv64mc.Table.LayoutP8P5g.countedW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5g.countedW

/-- info: 'Rv64mc.Table.LayoutP8P5g.memoryF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5g.memoryF

/-- info: 'Rv64mc.Table.LayoutP8P5g.memoryW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5g.memoryW

/-- info: 'Rv64mc.Table.LayoutP8P5g.memoryColsF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5g.memoryColsF

/-- info: 'Rv64mc.Table.LayoutP8P5g.memoryColsW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5g.memoryColsW

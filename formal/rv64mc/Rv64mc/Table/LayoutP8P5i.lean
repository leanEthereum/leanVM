/-
  Rv64mc.Table.LayoutP8P5i

  Functional contracts at the image (wave 8, track P5, batch 9): each a total contract whose postcondition states
  the values (`…F`), and the windowed partial contract it gives (`…W`).

  ## Main results

  * `flushesSetF`, `flushesSetW`: `flushes_set` returns `Model.flushesSetRust` (given `clmul_low`'s constant, its two
    columns and its callees' bounds in the static data)
  * `flushesJumpF`, `flushesJumpW`: `flushes_jump` returns `Model.flushesJumpRust` (given `clmul_low`'s constant,
    its three columns and its callees' bounds in the static data)
-/

import Rv64mc.Table.LayoutP8P5h
import Rv64mc.Table.LayoutP8P5f
import Rv64mc.Proof.Layout.FlushesSetF
import Rv64mc.Proof.Layout.FlushesJumpF

namespace Rv64mc.Table.LayoutP8P5i

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `flushes_set` (function 189) returns `Model.flushesSetRust`, total, given `clmul_low`'s constant, its two
    columns and its callees' bounds in the static data. -/
theorem flushesSetF (hd : FieldT.ClmulTable env)
    (hdf : DataRef.InData env [(Verifier.Layout.FlushesSet.link.d_c16_fd223b85,
      Verifier.Layout.FlushesSet.d_c16_fd223b85_words)])
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    FlushesSetF.SpecF env (liftProg fns) Idx.Verifier.Layout.FlushesSet Needs.Verifier.Layout.FlushesSet :=
  FlushesSetF.totalF env _ _ _ Verifier.Layout.FlushesSet.tmpl_eq Verifier.Layout.FlushesSet.wf hdf
    (by rw [hend, ← hnext]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (LayoutP8P5f.stateStepF env hnext hend hd) (FlushesT7a.stateStepFoot env hnext hend hd)
    (RuntimeT.alloc env hnext hend) (FormT6e.constantAl env hnext hend) (FormT6e.colAl env hnext hend hd)
    (LayoutP8P5h.bytecodeF env hnext hend hd hdb hdc hds) (FormT6e.prodAl env hnext hend hd)
    (LayoutP8P5g.memoryColsF env hnext hend hd hdc hds) (FlushesT7a.memoryColsFoot env hnext hend hd hdc hds)
    (RuntimeT.panicNounwindFmt env)

/-- **Its windowed partial contract.** -/
theorem flushesSetW (hd : FieldT.ClmulTable env)
    (hdf : DataRef.InData env [(Verifier.Layout.FlushesSet.link.d_c16_fd223b85,
      Verifier.Layout.FlushesSet.d_c16_fd223b85_words)])
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    FlushesSetF.specW env (liftProg fns) Idx.Verifier.Layout.FlushesSet Needs.Verifier.Layout.FlushesSet :=
  FlushesSetF.ofF (flushesSetF env hnext hend hd hdf hdb hdc hds)

/-- `flushes_jump` (function 191) returns `Model.flushesJumpRust`, total, given `clmul_low`'s constant, its three
    columns and its callees' bounds in the static data. -/
theorem flushesJumpF (hd : FieldT.ClmulTable env)
    (hd1 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_f13ee6ed,
      Verifier.Layout.FlushesJump.d_c8_f13ee6ed_words)])
    (hd2 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_23d7f42b,
      Verifier.Layout.FlushesJump.d_c8_23d7f42b_words)])
    (hd3 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_aae89fc0,
      Verifier.Layout.FlushesJump.d_c8_aae89fc0_words)])
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    FlushesJumpF.SpecF env (liftProg fns) Idx.Verifier.Layout.FlushesJump Needs.Verifier.Layout.FlushesJump :=
  FlushesJumpF.totalF env _ _ _ Verifier.Layout.FlushesJump.tmpl_eq Verifier.Layout.FlushesJump.wf hd1 hd2 hd3
    (by rw [hend, ← hnext]; decide) (by rw [hend, ← hnext]; decide) (by rw [hend, ← hnext]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (FormT6e.prodAl env hnext hend hd) (LayoutP8P5d.prodSelfF env hnext hend hd)
    (FormAddG.specG_of (LayoutP8P5c.formAddF env hnext hend hd)) (FormT6e.colAl env hnext hend hd)
    (LayoutP8P5d.colSelfF env hnext hend hd) (LayoutP8P5f.stateDerivedF env hnext hend hd)
    (FlushesT7a.stateDerivedFoot env hnext hend hd) (RuntimeT.alloc env hnext hend)
    (FormT6e.constantAl env hnext hend) (LayoutP8P5h.bytecodeF env hnext hend hd hdb hdc hds)
    (LayoutP8P5g.memoryColsF env hnext hend hd hdc hds) (FlushesT7a.memoryColsFoot env hnext hend hd hdc hds)
    (RuntimeT.panicNounwindFmt env)

/-- **Its windowed partial contract.** -/
theorem flushesJumpW (hd : FieldT.ClmulTable env)
    (hd1 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_f13ee6ed,
      Verifier.Layout.FlushesJump.d_c8_f13ee6ed_words)])
    (hd2 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_23d7f42b,
      Verifier.Layout.FlushesJump.d_c8_23d7f42b_words)])
    (hd3 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_aae89fc0,
      Verifier.Layout.FlushesJump.d_c8_aae89fc0_words)])
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    FlushesJumpF.specW env (liftProg fns) Idx.Verifier.Layout.FlushesJump Needs.Verifier.Layout.FlushesJump :=
  FlushesJumpF.ofF (flushesJumpF env hnext hend hd hd1 hd2 hd3 hdb hdc hds)

end Rv64mc.Table.LayoutP8P5i

/-- info: 'Rv64mc.Table.LayoutP8P5i.flushesSetF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5i.flushesSetF

/-- info: 'Rv64mc.Table.LayoutP8P5i.flushesSetW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5i.flushesSetW

/-- info: 'Rv64mc.Table.LayoutP8P5i.flushesJumpF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5i.flushesJumpF

/-- info: 'Rv64mc.Table.LayoutP8P5i.flushesJumpW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5i.flushesJumpW

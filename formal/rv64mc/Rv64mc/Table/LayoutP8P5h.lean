/-
  Rv64mc.Table.LayoutP8P5h

  Functional contracts at the image (wave 8, track P5, batch 8): each a total contract whose postcondition states
  the values (`…F`), and the windowed partial contract it gives (`…W`).

  ## Main results

  * `memoryIfF`, `memoryIfW`: `Flushes::memory_if` returns `Model.FlushesRust.memoryIf` (given `clmul_low`'s constant
    and `concat`'s and `spec_extend`'s bounds' words in the static data)
  * `bytecodeF`, `bytecodeW`: `Flushes::bytecode` returns `Model.FlushesRust.bytecode` at `pc = 0` (the same
    hypotheses and its own bound's word)
-/

import Rv64mc.Table.LayoutP8P5g
import Rv64mc.Table.LayoutP8P5d
import Rv64mc.Proof.Layout.MemoryIfF
import Rv64mc.Proof.Layout.BytecodeF
import Rv64mc.Table.FlushesT7a

namespace Rv64mc.Table.LayoutP8P5h

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `Flushes::memory_if` (function 210) returns `Model.FlushesRust.memoryIf`, total, given `clmul_low`'s constant
    and `concat`'s and `spec_extend`'s bounds' words in the static data. -/
theorem memoryIfF (hd : FieldT.ClmulTable env)
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    MemoryIfF.SpecF env (liftProg fns) Idx.Verifier.Layout.Flushes.MemoryIf Needs.Verifier.Layout.Flushes.MemoryIf :=
  MemoryIfF.totalF env _ _ _ Verifier.Layout.Flushes.MemoryIf.tmpl_eq Verifier.Layout.Flushes.MemoryIf.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (Table.FormT6e.constantAl env hnext hend)
    (LayoutLimbF.colAF_of (Table.FormT6e.colAl env hnext hend hd) (Table.LayoutP8P5d.colSelfF env hnext hend hd))
    (LayoutLimbF.prodAF_of (Table.FormT6e.prodAl env hnext hend hd) (Table.LayoutP8P5d.prodSelfF env hnext hend hd))
    (FormAddG.specG_of (Table.LayoutP8P5c.formAddF env hnext hend hd))
    (Table.LayoutP8P5g.countedF env hnext hend hd hdc hds)

/-- **Its windowed partial contract.** -/
theorem memoryIfW (hd : FieldT.ClmulTable env)
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    MemoryIfF.specW env (liftProg fns) Idx.Verifier.Layout.Flushes.MemoryIf Needs.Verifier.Layout.Flushes.MemoryIf :=
  MemoryIfF.ofF (memoryIfF env hnext hend hd hdc hds)

/-- `Flushes::bytecode` (function 195) returns `Model.FlushesRust.bytecode` at `pc = 0`, total, given `clmul_low`'s
    constant and its own, `concat`'s and `spec_extend`'s bounds' words in the static data. -/
theorem bytecodeF (hd : FieldT.ClmulTable env)
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    BytecodeF.SpecF env (liftProg fns) Idx.Verifier.Layout.Flushes.Bytecode Needs.Verifier.Layout.Flushes.Bytecode :=
  BytecodeF.totalF env _ _ _ Verifier.Layout.Flushes.Bytecode.tmpl_eq Verifier.Layout.Flushes.Bytecode.wf hdb
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Table.RuntimeT.alloc env hnext hend) (Table.LayoutT.gpow env hd) (Table.FormT6e.constantAl env hnext hend)
    (Table.RuntimeT.handleError env) (Table.LayoutP8P5g.specExtendFormF env hnext hend hds)
    (Proof.Runtime.DropT.vecForm_total env _ _ _ Core.Ptr.DropGlueVecForm.tmpl_eq 0)
    (Table.FormT6e.colAl env hnext hend hd) (Table.FlushesT7a.countedFoot env hnext hend hd hdc hds)
    (Table.LayoutP8P5g.countedF env hnext hend hd hdc hds) (Table.RuntimeT.panicNounwindFmt env)

/-- **Its windowed partial contract.** -/
theorem bytecodeW (hd : FieldT.ClmulTable env)
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    BytecodeF.specW env (liftProg fns) Idx.Verifier.Layout.Flushes.Bytecode Needs.Verifier.Layout.Flushes.Bytecode :=
  BytecodeF.ofF (bytecodeF env hnext hend hd hdb hdc hds)

end Rv64mc.Table.LayoutP8P5h

/-- info: 'Rv64mc.Table.LayoutP8P5h.memoryIfF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5h.memoryIfF

/-- info: 'Rv64mc.Table.LayoutP8P5h.memoryIfW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5h.memoryIfW

/-- info: 'Rv64mc.Table.LayoutP8P5h.bytecodeF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5h.bytecodeF

/-- info: 'Rv64mc.Table.LayoutP8P5h.bytecodeW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5h.bytecodeW

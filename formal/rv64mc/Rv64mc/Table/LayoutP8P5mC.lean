/-
  Rv64mc.Table.LayoutP8P5mC

  The `Flushes` callees' functional contracts at a lower bound, at the image (wave 8, track P5, batch 13): each
  `SpecN`, its value's regions at or above any `N` at most `NEXT` (`FlushesAbove.FlushesAb`), kept so by the call.
  They serve the four builders' contracts at their entry `NEXT` (`LayoutP8P5m`).

  ## Main results

  * `pairN`, `countedN`, `stateDerivedN`, `stateStepN`, `bytecodeN`, `memoryN`, `memoryIfN`, `memoryColsN`
-/

import Rv64mc.Table.LayoutP8P5h
import Rv64mc.Table.LayoutP8P5f
import Rv64mc.Proof.Layout.StateStepAb
import Rv64mc.Proof.Layout.BytecodeAb
import Rv64mc.Proof.Layout.MemoryIfAb
import Rv64mc.Proof.Layout.MemoryColsAb

namespace Rv64mc.Table.LayoutP8P5mC

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `Flushes::pair` at a bound. -/
theorem pairN :
    PairAb.SpecN env (liftProg fns) Idx.Verifier.Layout.Flushes.Pair Needs.Verifier.Layout.Flushes.Pair :=
  PairAb.SpecN.of_pairT (Table.FlushesT.pair env hnext hend)

/-- `Flushes::counted` (198) at a bound. -/
theorem countedN (hd : FieldT.ClmulTable env)
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    CountedAb.SpecN env (liftProg fns) Idx.Verifier.Layout.Flushes.Counted Needs.Verifier.Layout.Flushes.Counted :=
  CountedAb.totalN env _ _ _ Verifier.Layout.Flushes.Counted.tmpl_eq Verifier.Layout.Flushes.Counted.wf
    (by decide) (by decide) (by decide) (Table.LayoutP8P5g.concatFormF env hnext hend hdc hds)
    (Table.FormT6e.colAl env hnext hend hd) (Table.FlushesT6e.pairForm env hnext hend) (pairN env hnext hend)

/-- `Flushes::state_derived` at a bound, its moved arguments' region at or above it. -/
theorem stateDerivedN (hd : FieldT.ClmulTable env) :
    StateDerivedAb.SpecN env (liftProg fns) Idx.Verifier.Layout.Flushes.StateDerived
      Needs.Verifier.Layout.Flushes.StateDerived :=
  StateDerivedAb.totalN env _ _ _ Verifier.Layout.Flushes.StateDerived.tmpl_eq
    Verifier.Layout.Flushes.StateDerived.wf (by decide) (by decide) (by decide) (Table.RuntimeT.alloc env hnext hend)
    (Table.FormT6e.constantAl env hnext hend) (Table.FormT6e.colAl env hnext hend hd)
    (Table.FlushesT6e.pairForm env hnext hend) (pairN env hnext hend) (Table.RuntimeT.panicNounwindFmt env)

/-- `Flushes::state_step` (205) at a bound. -/
theorem stateStepN (hd : FieldT.ClmulTable env) :
    StateStepAb.SpecN env (liftProg fns) Idx.Verifier.Layout.Flushes.StateStep
      Needs.Verifier.Layout.Flushes.StateStep :=
  StateStepAb.totalN env _ _ _ Verifier.Layout.Flushes.StateStep.tmpl_eq Verifier.Layout.Flushes.StateStep.wf
    (by decide) (by decide) (Table.FormT6e.colAl env hnext hend hd) (stateDerivedN env hnext hend hd)

/-- `Flushes::memory` (197) at a bound. -/
theorem memoryN (hd : FieldT.ClmulTable env)
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    MemoryAb.SpecN env (liftProg fns) Idx.Verifier.Layout.Flushes.Memory Needs.Verifier.Layout.Flushes.Memory :=
  MemoryAb.totalN env _ _ _ Verifier.Layout.Flushes.Memory.tmpl_eq Verifier.Layout.Flushes.Memory.wf
    (by decide) (by decide) (by decide) (Table.FormT6e.constantAl env hnext hend)
    (Table.FormT6e.colAl env hnext hend hd) (countedN env hnext hend hd hdc hds)

/-- `Flushes::memory_cols` (196) at a bound. -/
theorem memoryColsN (hd : FieldT.ClmulTable env)
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    MemoryColsAb.SpecN env (liftProg fns) Idx.Verifier.Layout.Flushes.MemoryCols
      Needs.Verifier.Layout.Flushes.MemoryCols :=
  MemoryColsAb.totalN env _ _ _ Verifier.Layout.Flushes.MemoryCols.tmpl_eq Verifier.Layout.Flushes.MemoryCols.wf
    (by decide) (by decide) (by decide) (Table.FormT6e.constantAl env hnext hend)
    (Table.FormT6e.colAl env hnext hend hd) (memoryN env hnext hend hd hdc hds)

/-- `Flushes::memory_if` (210) at a bound. -/
theorem memoryIfN (hd : FieldT.ClmulTable env)
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    MemoryIfAb.SpecN env (liftProg fns) Idx.Verifier.Layout.Flushes.MemoryIf Needs.Verifier.Layout.Flushes.MemoryIf :=
  MemoryIfAb.totalN env _ _ _ Verifier.Layout.Flushes.MemoryIf.tmpl_eq Verifier.Layout.Flushes.MemoryIf.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (Table.FormT6e.constantAl env hnext hend)
    (LayoutLimbF.colAF_of (Table.FormT6e.colAl env hnext hend hd) (Table.LayoutP8P5d.colSelfF env hnext hend hd))
    (LayoutLimbF.prodAF_of (Table.FormT6e.prodAl env hnext hend hd) (Table.LayoutP8P5d.prodSelfF env hnext hend hd))
    (FormAddG.specG_of (Table.LayoutP8P5c.formAddF env hnext hend hd)) (countedN env hnext hend hd hdc hds)

/-- `Flushes::bytecode` (195) at a bound. -/
theorem bytecodeN (hd : FieldT.ClmulTable env)
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    BytecodeAb.SpecN env (liftProg fns) Idx.Verifier.Layout.Flushes.Bytecode Needs.Verifier.Layout.Flushes.Bytecode :=
  BytecodeAb.totalN env _ _ _ Verifier.Layout.Flushes.Bytecode.tmpl_eq Verifier.Layout.Flushes.Bytecode.wf hdb
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Table.RuntimeT.alloc env hnext hend) (Table.LayoutT.gpow env hd) (Table.FormT6e.constantAl env hnext hend)
    (Table.RuntimeT.handleError env) (Table.LayoutP8P5g.specExtendFormF env hnext hend hds)
    (Proof.Runtime.DropT.vecForm_total env _ _ _ Core.Ptr.DropGlueVecForm.tmpl_eq 0)
    (Table.FormT6e.colAl env hnext hend hd) (Table.FlushesT7a.countedFoot env hnext hend hd hdc hds)
    (countedN env hnext hend hd hdc hds) (Table.RuntimeT.panicNounwindFmt env)

end Rv64mc.Table.LayoutP8P5mC

/-- info: 'Rv64mc.Table.LayoutP8P5mC.bytecodeN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5mC.bytecodeN

/-- info: 'Rv64mc.Table.LayoutP8P5mC.memoryIfN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5mC.memoryIfN

/-- info: 'Rv64mc.Table.LayoutP8P5mC.memoryColsN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5mC.memoryColsN

/-- info: 'Rv64mc.Table.LayoutP8P5mC.stateStepN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5mC.stateStepN

/-- info: 'Rv64mc.Table.LayoutP8P5mC.pairN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5mC.pairN

/-- info: 'Rv64mc.Table.LayoutP8P5mC.countedN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5mC.countedN

/-- info: 'Rv64mc.Table.LayoutP8P5mC.stateDerivedN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5mC.stateDerivedN

/-- info: 'Rv64mc.Table.LayoutP8P5mC.memoryN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5mC.memoryN

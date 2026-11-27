/-
  Rv64mc.Table.FlushesT7a

  The `Flushes` builders' second contracts at the image (`liftProg Gen.fns`), each stating where its result lies
  (`PairFootT.Grows`, what `tables` needs to copy every `Flushes` into its `Vec<Table>`'s buffer): `Flushes::pair`
  (`PairFootT`, from `FlushesT6e.pairForm`), `Flushes::state_derived` (`StateDerivedFootT`), `Flushes::state_step`
  (`StateStepFootT`), `Flushes::counted` (`CountedFootT`), `Flushes::memory` (`MemoryFootT`), `Flushes::memory_cols`
  (`MemoryColsFootT`); and `Flushes::bytecode` (`BytecodeT`), first proved here, over `counted`'s second contract.
  Left as hypotheses, environment facts: `alloc`'s two (`RuntimeT.alloc`) and, from `state_derived` on, `clmul_low`'s
  constant (`FieldT.ClmulTable`, through `col`); from `counted` on, `concat`'s and `spec_extend`'s bounds' words in
  the static data (`DataRef.InData`); for `bytecode`, also its own bound's word (`DataRef.InData`).

  ## Main results

  * `pairFoot`, `stateDerivedFoot`, `stateStepFoot`, `countedFoot`, `memoryFoot`, `memoryColsFoot`, `bytecode`
-/

import Rv64mc.Table.FlushesT6g
import Rv64mc.Proof.Layout.PairFootT
import Rv64mc.Proof.Layout.StateDerivedFootT
import Rv64mc.Proof.Layout.StateStepFootT
import Rv64mc.Proof.Layout.CountedFootT
import Rv64mc.Proof.Layout.MemoryFootT
import Rv64mc.Proof.Layout.MemoryColsFootT
import Rv64mc.Proof.Layout.BytecodeT

namespace Rv64mc.Table.FlushesT7a

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- **`Flushes::pair` at the image** (function 200), growing a `Flushes` of `Form`s by its two pushed vectors. -/
theorem pairFoot :
    PairFootT.SpecF env (liftProg fns) Idx.Verifier.Layout.Flushes.Pair Needs.Verifier.Layout.Flushes.Pair :=
  PairFootT.SpecF.of_pairFormT (FlushesT6e.pairForm env hnext hend)

/-- **`Flushes::state_derived` at the image** (function 194), with where its result lies. -/
theorem stateDerivedFoot (hd : FieldT.ClmulTable env) :
    StateDerivedFootT.SpecF env (liftProg fns) Idx.Verifier.Layout.Flushes.StateDerived
      Needs.Verifier.Layout.Flushes.StateDerived :=
  StateDerivedFootT.totalF env _ _ _ Verifier.Layout.Flushes.StateDerived.tmpl_eq
    Verifier.Layout.Flushes.StateDerived.wf (by decide) (by decide) (by decide) (RuntimeT.alloc env hnext hend)
    (FormT6e.constantAl env hnext hend) (FormT6e.colAl env hnext hend hd) (pairFoot env hnext hend)
    (RuntimeT.panicNounwindFmt env)

/-- **`Flushes::state_step` at the image** (function 205), with where its result lies. -/
theorem stateStepFoot (hd : FieldT.ClmulTable env) :
    StateStepFootT.SpecF env (liftProg fns) Idx.Verifier.Layout.Flushes.StateStep
      Needs.Verifier.Layout.Flushes.StateStep :=
  StateStepFootT.totalF env _ _ _ Verifier.Layout.Flushes.StateStep.tmpl_eq Verifier.Layout.Flushes.StateStep.wf
    (by decide) (by decide) (FormT6e.colAl env hnext hend hd) (stateDerivedFoot env hnext hend hd)

/-- **`Flushes::counted` at the image** (function 198), with where its result lies. -/
theorem countedFoot (hd : FieldT.ClmulTable env)
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    CountedFootT.SpecF env (liftProg fns) Idx.Verifier.Layout.Flushes.Counted Needs.Verifier.Layout.Flushes.Counted :=
  CountedFootT.totalF env _ _ _ Verifier.Layout.Flushes.Counted.tmpl_eq Verifier.Layout.Flushes.Counted.wf
    (by decide) (by decide) (by decide) (FormT6e.concatForm env hnext hend hdc hds) (FormT6e.colAl env hnext hend hd)
    (pairFoot env hnext hend)

/-- **`Flushes::memory` at the image** (function 197), with where its result lies. -/
theorem memoryFoot (hd : FieldT.ClmulTable env)
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    MemoryFootT.SpecF env (liftProg fns) Idx.Verifier.Layout.Flushes.Memory Needs.Verifier.Layout.Flushes.Memory :=
  MemoryFootT.totalF env _ _ _ Verifier.Layout.Flushes.Memory.tmpl_eq Verifier.Layout.Flushes.Memory.wf
    (by decide) (by decide) (by decide) (FormT6e.constantAl env hnext hend) (FormT6e.colAl env hnext hend hd)
    (countedFoot env hnext hend hd hdc hds)

/-- **`Flushes::memory_cols` at the image** (function 196), with where its result lies. -/
theorem memoryColsFoot (hd : FieldT.ClmulTable env)
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    MemoryColsFootT.SpecF env (liftProg fns) Idx.Verifier.Layout.Flushes.MemoryCols
      Needs.Verifier.Layout.Flushes.MemoryCols :=
  MemoryColsFootT.totalF env _ _ _ Verifier.Layout.Flushes.MemoryCols.tmpl_eq Verifier.Layout.Flushes.MemoryCols.wf
    (by decide) (by decide) (by decide) (FormT6e.constantAl env hnext hend) (FormT6e.colAl env hnext hend hd)
    (memoryFoot env hnext hend hd hdc hds)

/-- **`Flushes::bytecode` at the image** (function 195), given its bound's word in the static data. -/
theorem bytecode (hd : FieldT.ClmulTable env)
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    BytecodeT.SpecT env (liftProg fns) Idx.Verifier.Layout.Flushes.Bytecode Needs.Verifier.Layout.Flushes.Bytecode :=
  BytecodeT.total env _ _ _ Verifier.Layout.Flushes.Bytecode.tmpl_eq Verifier.Layout.Flushes.Bytecode.wf hdb
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (RuntimeT.alloc env hnext hend) (LayoutT.gpow env hd) (FormT6e.constantAl env hnext hend)
    (RuntimeT.handleError env) (FormT6c.specExtendForm env hnext hend hds)
    (Proof.Runtime.DropT.vecForm_total env _ _ _ Core.Ptr.DropGlueVecForm.tmpl_eq 0) (FormT6e.colAl env hnext hend hd)
    (countedFoot env hnext hend hd hdc hds) (RuntimeT.panicNounwindFmt env)

end Rv64mc.Table.FlushesT7a

/-- info: 'Rv64mc.Table.FlushesT7a.pairFoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FlushesT7a.pairFoot

/-- info: 'Rv64mc.Table.FlushesT7a.stateDerivedFoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FlushesT7a.stateDerivedFoot

/-- info: 'Rv64mc.Table.FlushesT7a.stateStepFoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FlushesT7a.stateStepFoot

/-- info: 'Rv64mc.Table.FlushesT7a.countedFoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FlushesT7a.countedFoot

/-- info: 'Rv64mc.Table.FlushesT7a.memoryFoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FlushesT7a.memoryFoot

/-- info: 'Rv64mc.Table.FlushesT7a.memoryColsFoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FlushesT7a.memoryColsFoot

/-- info: 'Rv64mc.Table.FlushesT7a.bytecode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.FlushesT7a.bytecode

/-
  Rv64mc.Table.LayoutP8P5m

  Functional contracts at the image (wave 8, track P5, batch 13). The four builders' functional contracts at their
  entry `NEXT` (`…N`: every region of the returned value at or above `NEXT` at the entry, `FlushesAbove.FlushesAb`),
  their robust contracts derived from them (`…R`, `FlushesRobust.SpecR` by `FlushesAbove.SpecR.of`), and `tables`'
  functional contract with no builder hypothesis (`tablesF`, `tablesW`), which `LayoutP8P5l.tablesF` took them as.

  ## Main results

  * `flushesSetN`, `flushesSetR`, `flushesJumpN`, `flushesJumpR`, `flushesDerefN`, `flushesDerefR`, `flushesArithN`,
    `flushesArithR`
  * `tablesF`, `tablesW`: `tables` returns `Model.tablesRust` (given `clmul_low`'s constant, `keccak_f`'s tables and
    the static data `flushes_keccak` and the four builders read)
-/

import Rv64mc.Table.LayoutP8P5l
import Rv64mc.Table.LayoutP8P5mC
import Rv64mc.Proof.Layout.FlushesSetAb
import Rv64mc.Proof.Layout.FlushesJumpAb
import Rv64mc.Proof.Layout.FlushesDerefAb
import Rv64mc.Proof.Layout.FlushesArithAb

namespace Rv64mc.Table.LayoutP8P5m

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout
open Rv64mc.Proof.Layout.FlushesRobust (SpecR)

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `flushes_set` (189) at its entry `NEXT`. -/
theorem flushesSetN (hd : FieldT.ClmulTable env)
    (hdf : DataRef.InData env [(Verifier.Layout.FlushesSet.link.d_c16_fd223b85,
      Verifier.Layout.FlushesSet.d_c16_fd223b85_words)])
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    FlushesSetAb.SpecN env (liftProg fns) Idx.Verifier.Layout.FlushesSet Needs.Verifier.Layout.FlushesSet :=
  FlushesSetAb.totalN env _ _ _ Verifier.Layout.FlushesSet.tmpl_eq Verifier.Layout.FlushesSet.wf hdf
    (by rw [hend, ← hnext]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (LayoutP8P5mC.stateStepN env hnext hend hd) (FlushesT7a.stateStepFoot env hnext hend hd)
    (RuntimeT.alloc env hnext hend) (FormT6e.constantAl env hnext hend) (FormT6e.colAl env hnext hend hd)
    (LayoutP8P5mC.bytecodeN env hnext hend hd hdb hdc hds) (FormT6e.prodAl env hnext hend hd)
    (LayoutP8P5mC.memoryColsN env hnext hend hd hdc hds) (FlushesT7a.memoryColsFoot env hnext hend hd hdc hds)
    (RuntimeT.panicNounwindFmt env)

/-- `flushes_set`'s robust contract. -/
theorem flushesSetR (hd : FieldT.ClmulTable env)
    (hdf : DataRef.InData env [(Verifier.Layout.FlushesSet.link.d_c16_fd223b85,
      Verifier.Layout.FlushesSet.d_c16_fd223b85_words)])
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)]) :
    SpecR env (FlushesSetT.PreT env) (FlushesSetF.PostF env) FlushesSetT.OutT (TablesT.flC Model.flushesSetRust)
      (liftProg fns) Idx.Verifier.Layout.FlushesSet Needs.Verifier.Layout.FlushesSet :=
  FlushesAbove.SpecR.of (fun _ _ _ _ h => h.1) (flushesSetN env hnext hend hd hdf hdb hdc hds)

/-- `flushes_jump` (191) at its entry `NEXT`. -/
theorem flushesJumpN (hd : FieldT.ClmulTable env)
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
    FlushesJumpAb.SpecN env (liftProg fns) Idx.Verifier.Layout.FlushesJump Needs.Verifier.Layout.FlushesJump :=
  FlushesJumpAb.totalN env _ _ _ Verifier.Layout.FlushesJump.tmpl_eq Verifier.Layout.FlushesJump.wf hd1 hd2 hd3
    (by rw [hend, ← hnext]; decide) (by rw [hend, ← hnext]; decide) (by rw [hend, ← hnext]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (FormT6e.prodAl env hnext hend hd) (LayoutP8P5d.prodSelfF env hnext hend hd)
    (FormAddG.specG_of (LayoutP8P5c.formAddF env hnext hend hd)) (FormT6e.colAl env hnext hend hd)
    (LayoutP8P5d.colSelfF env hnext hend hd) (LayoutP8P5mC.stateDerivedN env hnext hend hd)
    (FlushesT7a.stateDerivedFoot env hnext hend hd) (RuntimeT.alloc env hnext hend)
    (FormT6e.constantAl env hnext hend) (LayoutP8P5mC.bytecodeN env hnext hend hd hdb hdc hds)
    (LayoutP8P5mC.memoryColsN env hnext hend hd hdc hds) (FlushesT7a.memoryColsFoot env hnext hend hd hdc hds)
    (RuntimeT.panicNounwindFmt env)

/-- `flushes_jump`'s robust contract. -/
theorem flushesJumpR (hd : FieldT.ClmulTable env)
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
    SpecR env (FlushesSetT.PreT env) (FlushesJumpF.PostF env) FlushesSetT.OutT (TablesT.flC Model.flushesJumpRust)
      (liftProg fns) Idx.Verifier.Layout.FlushesJump Needs.Verifier.Layout.FlushesJump :=
  FlushesAbove.SpecR.of (fun _ _ _ _ h => h.1) (flushesJumpN env hnext hend hd hd1 hd2 hd3 hdb hdc hds)

/-- `flushes_deref` (190) at its entry `NEXT`. -/
theorem flushesDerefN (hd : FieldT.ClmulTable env)
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)])
    (hdd : DataRef.InData env [(Verifier.Layout.FlushesDeref.link.d_c8_aae89fc0,
      Verifier.Layout.FlushesDeref.d_c8_aae89fc0_words), (Verifier.Layout.FlushesDeref.link.d_c16_5ec0616d,
      Verifier.Layout.FlushesDeref.d_c16_5ec0616d_words)]) :
    FlushesDerefAb.SpecN env (liftProg fns) Idx.Verifier.Layout.FlushesDeref Needs.Verifier.Layout.FlushesDeref :=
  FlushesDerefAb.totalN env _ _ _ Verifier.Layout.FlushesDeref.tmpl_eq Verifier.Layout.FlushesDeref.wf hdd
    (by rw [hend, ← hnext]; decide) (by rw [hend, ← hnext]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (FormT6e.colAl env hnext hend hd) (FormT6e.prodAl env hnext hend hd)
    (RuntimeT.memcpy env (MemT.memcpyT env)) (LayoutP8P5e.sumChainF env hnext hend hd)
    (LayoutP8P5d.sumArr3F env hnext hend hd) (LayoutP8P5mC.stateStepN env hnext hend hd)
    (FlushesT7a.stateStepFoot env hnext hend hd) (RuntimeT.alloc env hnext hend)
    (LayoutP8P5mC.bytecodeN env hnext hend hd hdb hdc hds) (LayoutP8P5mC.memoryColsN env hnext hend hd hdc hds)
    (FlushesT7a.memoryColsFoot env hnext hend hd hdc hds) (LayoutP8P5mC.memoryN env hnext hend hd hdc hds)
    (FlushesT7a.memoryFoot env hnext hend hd hdc hds) (RuntimeT.panicNounwindFmt env)

/-- `flushes_deref`'s robust contract. -/
theorem flushesDerefR (hd : FieldT.ClmulTable env)
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)])
    (hdd : DataRef.InData env [(Verifier.Layout.FlushesDeref.link.d_c8_aae89fc0,
      Verifier.Layout.FlushesDeref.d_c8_aae89fc0_words), (Verifier.Layout.FlushesDeref.link.d_c16_5ec0616d,
      Verifier.Layout.FlushesDeref.d_c16_5ec0616d_words)]) :
    SpecR env (FlushesDerefBaseT.PreT env) (FlushesDerefF.PostF env) FlushesDerefBaseT.OutT
      (TablesT.flC Model.flushesDerefRust) (liftProg fns) Idx.Verifier.Layout.FlushesDeref
      Needs.Verifier.Layout.FlushesDeref :=
  FlushesAbove.SpecR.of (fun _ _ _ _ h => h.1) (flushesDerefN env hnext hend hd hdb hdc hds hdd)

/-- `flushes_arith` (188) at its entry `NEXT`. -/
theorem flushesArithN (hd : FieldT.ClmulTable env)
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)])
    (hm0 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_493630ab,
      Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_493630ab_words)])
    (hm1 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_1f281a4e,
      Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_1f281a4e_words)])
    (ha0 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c16_493630ab,
      Verifier.Layout.FlushesArith.d_c16_493630ab_words)])
    (ha1 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c16_1f281a4e,
      Verifier.Layout.FlushesArith.d_c16_1f281a4e_words)])
    (ha2 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c48_d54022a9,
      Verifier.Layout.FlushesArith.d_c48_d54022a9_words)])
    (ha3 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c72_414ecd3a,
      Verifier.Layout.FlushesArith.d_c72_414ecd3a_words)]) :
    FlushesArithAb.SpecN env (liftProg fns) Idx.Verifier.Layout.FlushesArith Needs.Verifier.Layout.FlushesArith :=
  FlushesArithAb.totalN env _ _ _ Verifier.Layout.FlushesArith.tmpl_eq Verifier.Layout.FlushesArith.wf ha0 ha1 ha2 ha3
    (by rw [hend, ← hnext]; decide) (by rw [hend, ← hnext]; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (LayoutP8P5mC.stateStepN env hnext hend hd) (FlushesT7a.stateStepFoot env hnext hend hd)
    (RuntimeT.alloc env hnext hend) (FormT6e.colAl env hnext hend hd) (LayoutP8P5d.colSelfF env hnext hend hd)
    (FormT6e.constantAl env hnext hend) (LayoutP8P5mC.bytecodeN env hnext hend hd hdb hdc hds)
    (FormT6e.prodAl env hnext hend hd) (LayoutP8P5mC.memoryColsN env hnext hend hd hdc hds)
    (FlushesT7a.memoryColsFoot env hnext hend hd hdc hds) (LayoutP8P5d.sumMapF env hnext hend hd hm0 hm1)
    (FormAddG.specG_of (LayoutP8P5c.formAddF env hnext hend hd)) (LayoutP8P5mC.memoryN env hnext hend hd hdc hds)
    (FlushesT7a.memoryFoot env hnext hend hd hdc hds) (RuntimeT.panicNounwindFmt env)

/-- `flushes_arith`'s robust contract. -/
theorem flushesArithR (hd : FieldT.ClmulTable env)
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)])
    (hm0 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_493630ab,
      Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_493630ab_words)])
    (hm1 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_1f281a4e,
      Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_1f281a4e_words)])
    (ha0 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c16_493630ab,
      Verifier.Layout.FlushesArith.d_c16_493630ab_words)])
    (ha1 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c16_1f281a4e,
      Verifier.Layout.FlushesArith.d_c16_1f281a4e_words)])
    (ha2 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c48_d54022a9,
      Verifier.Layout.FlushesArith.d_c48_d54022a9_words)])
    (ha3 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c72_414ecd3a,
      Verifier.Layout.FlushesArith.d_c72_414ecd3a_words)]) :
    SpecR env (FlushesArithPartsT.PreT env) (FlushesArithF.PostF env) FlushesArithPartsT.OutT TablesT.flA
      (liftProg fns) Idx.Verifier.Layout.FlushesArith Needs.Verifier.Layout.FlushesArith :=
  FlushesAbove.SpecR.of (fun _ _ _ _ h => h.1)
    (flushesArithN env hnext hend hd hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3)

/-- `tables` (function 175) returns `Model.tablesRust`, total, given `clmul_low`'s constant, `keccak_f`'s tables
    and the static data `flushes_keccak` and the four builders read: `LayoutP8P5l.tablesF` with its builders'
    robust contracts proved. -/
theorem tablesF (hd : FieldT.ClmulTable env) (hk : HashT.KeccakTables env)
    (hdk : DataRef.InData env [(Verifier.Layout.FlushesKeccak.link.d_c32_b0e6f25f,
      Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)])
    (hdf : DataRef.InData env [(Verifier.Layout.FlushesSet.link.d_c16_fd223b85,
      Verifier.Layout.FlushesSet.d_c16_fd223b85_words)])
    (hd1 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_f13ee6ed,
      Verifier.Layout.FlushesJump.d_c8_f13ee6ed_words)])
    (hd2 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_23d7f42b,
      Verifier.Layout.FlushesJump.d_c8_23d7f42b_words)])
    (hd3 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_aae89fc0,
      Verifier.Layout.FlushesJump.d_c8_aae89fc0_words)])
    (hdd : DataRef.InData env [(Verifier.Layout.FlushesDeref.link.d_c8_aae89fc0,
      Verifier.Layout.FlushesDeref.d_c8_aae89fc0_words), (Verifier.Layout.FlushesDeref.link.d_c16_5ec0616d,
      Verifier.Layout.FlushesDeref.d_c16_5ec0616d_words)])
    (hm0 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_493630ab,
      Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_493630ab_words)])
    (hm1 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_1f281a4e,
      Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_1f281a4e_words)])
    (ha0 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c16_493630ab,
      Verifier.Layout.FlushesArith.d_c16_493630ab_words)])
    (ha1 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c16_1f281a4e,
      Verifier.Layout.FlushesArith.d_c16_1f281a4e_words)])
    (ha2 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c48_d54022a9,
      Verifier.Layout.FlushesArith.d_c48_d54022a9_words)])
    (ha3 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c72_414ecd3a,
      Verifier.Layout.FlushesArith.d_c72_414ecd3a_words)]) :
    TablesT.SpecF env (liftProg fns) Idx.Verifier.Layout.Tables Needs.Verifier.Layout.Tables :=
  LayoutP8P5l.tablesF env hnext hend hd hk hdk hdb hdc hds
    (flushesArithR env hnext hend hd hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3)
    (flushesSetR env hnext hend hd hdf hdb hdc hds) (flushesDerefR env hnext hend hd hdb hdc hds hdd)
    (flushesJumpR env hnext hend hd hd1 hd2 hd3 hdb hdc hds)

/-- **Its windowed partial contract.** -/
theorem tablesW (hd : FieldT.ClmulTable env) (hk : HashT.KeccakTables env)
    (hdk : DataRef.InData env [(Verifier.Layout.FlushesKeccak.link.d_c32_b0e6f25f,
      Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
    (hdb : DataRef.InData env [(Verifier.Layout.Flushes.Bytecode.link.d_c8_d6dfd6bc,
      Verifier.Layout.Flushes.Bytecode.d_c8_d6dfd6bc_words)])
    (hdc : DataRef.InData env [(Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.link.d_c8_d6dfd6bc,
      Alloc.Slice.SliceRefSliceForm.AsConcatForm.Concat.d_c8_d6dfd6bc_words)])
    (hds : DataRef.InData env
      [(Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.link.d_c8_51ab739d,
        Alloc.Vec.SpecExtend.VecForm.AsSpecExtendRefFormIterForm.SpecExtend.d_c8_51ab739d_words)])
    (hdf : DataRef.InData env [(Verifier.Layout.FlushesSet.link.d_c16_fd223b85,
      Verifier.Layout.FlushesSet.d_c16_fd223b85_words)])
    (hd1 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_f13ee6ed,
      Verifier.Layout.FlushesJump.d_c8_f13ee6ed_words)])
    (hd2 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_23d7f42b,
      Verifier.Layout.FlushesJump.d_c8_23d7f42b_words)])
    (hd3 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_aae89fc0,
      Verifier.Layout.FlushesJump.d_c8_aae89fc0_words)])
    (hdd : DataRef.InData env [(Verifier.Layout.FlushesDeref.link.d_c8_aae89fc0,
      Verifier.Layout.FlushesDeref.d_c8_aae89fc0_words), (Verifier.Layout.FlushesDeref.link.d_c16_5ec0616d,
      Verifier.Layout.FlushesDeref.d_c16_5ec0616d_words)])
    (hm0 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_493630ab,
      Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_493630ab_words)])
    (hm1 : DataRef.InData env [(Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.link.d_c16_1f281a4e,
      Verifier.Layout.Form.SumMapIterTUsizeUsizeU64H42051e64.d_c16_1f281a4e_words)])
    (ha0 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c16_493630ab,
      Verifier.Layout.FlushesArith.d_c16_493630ab_words)])
    (ha1 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c16_1f281a4e,
      Verifier.Layout.FlushesArith.d_c16_1f281a4e_words)])
    (ha2 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c48_d54022a9,
      Verifier.Layout.FlushesArith.d_c48_d54022a9_words)])
    (ha3 : DataRef.InData env [(Verifier.Layout.FlushesArith.link.d_c72_414ecd3a,
      Verifier.Layout.FlushesArith.d_c72_414ecd3a_words)]) :
    TablesT.specW env (liftProg fns) Idx.Verifier.Layout.Tables Needs.Verifier.Layout.Tables :=
  TablesT.ofF (tablesF env hnext hend hd hk hdk hdb hdc hds hdf hd1 hd2 hd3 hdd hm0 hm1 ha0 ha1 ha2 ha3)

end Rv64mc.Table.LayoutP8P5m

/-- info: 'Rv64mc.Table.LayoutP8P5m.flushesSetR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5m.flushesSetR

/-- info: 'Rv64mc.Table.LayoutP8P5m.flushesJumpR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5m.flushesJumpR

/-- info: 'Rv64mc.Table.LayoutP8P5m.flushesDerefR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5m.flushesDerefR

/-- info: 'Rv64mc.Table.LayoutP8P5m.flushesArithR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5m.flushesArithR

/-- info: 'Rv64mc.Table.LayoutP8P5m.tablesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5m.tablesF

/-- info: 'Rv64mc.Table.LayoutP8P5m.tablesW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5m.tablesW

/-- info: 'Rv64mc.Table.LayoutP8P5m.flushesSetN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5m.flushesSetN

/-- info: 'Rv64mc.Table.LayoutP8P5m.flushesJumpN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5m.flushesJumpN

/-- info: 'Rv64mc.Table.LayoutP8P5m.flushesDerefN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5m.flushesDerefN

/-- info: 'Rv64mc.Table.LayoutP8P5m.flushesArithN' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5m.flushesArithN

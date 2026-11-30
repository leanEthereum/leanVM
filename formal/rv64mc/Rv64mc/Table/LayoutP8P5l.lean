/-
  Rv64mc.Table.LayoutP8P5l

  Functional contracts at the image (wave 8, track P5, batch 12): a total contract whose postcondition states the
  value (`…F`), and the windowed partial contract it gives (`…W`).

  `tables` is proved over its four builders' robust functional contracts (`FlushesRobust.SpecR`: the functional
  postcondition and the value robust on `[NEXT at entry, NEXT at exit)`), which are hypotheses here: the builders'
  functional contracts end in `FlushesIn`, whose regions have no lower bound, and `tables` writes below `NEXT` (into
  the block it allocates before them) after they return.

  ## Main results

  * `tablesF`, `tablesW`: `tables` returns `Model.tablesRust` (given its builders' robust contracts, `clmul_low`'s
    constant, `keccak_f`'s tables and `flushes_keccak`'s static data)
-/

import Rv64mc.Table.LayoutP8P5k
import Rv64mc.Table.LayoutT7a6
import Rv64mc.Table.FieldP8P3k
import Rv64mc.Table.RuntimeP8P1
import Rv64mc.Table.HashP8P2b
import Rv64mc.Proof.Layout.TablesF

namespace Rv64mc.Table.LayoutP8P5l

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout
open Rv64mc.Proof.Layout.FlushesRobust (SpecR)

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

/-- `tables` (function 175) returns `Model.tablesRust`, total, given its four builders' robust functional contracts
    and the static data `flushes_keccak` and `keccak_f` read. -/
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
    (hfa : SpecR env (FlushesArithPartsT.PreT env) (FlushesArithF.PostF env) FlushesArithPartsT.OutT TablesT.flA
      (liftProg fns) Idx.Verifier.Layout.FlushesArith Needs.Verifier.Layout.FlushesArith)
    (hfs : SpecR env (FlushesSetT.PreT env) (FlushesSetF.PostF env) FlushesSetT.OutT
      (TablesT.flC Model.flushesSetRust) (liftProg fns) Idx.Verifier.Layout.FlushesSet
      Needs.Verifier.Layout.FlushesSet)
    (hfd : SpecR env (FlushesDerefBaseT.PreT env) (FlushesDerefF.PostF env) FlushesDerefBaseT.OutT
      (TablesT.flC Model.flushesDerefRust) (liftProg fns) Idx.Verifier.Layout.FlushesDeref
      Needs.Verifier.Layout.FlushesDeref)
    (hfj : SpecR env (FlushesSetT.PreT env) (FlushesJumpF.PostF env) FlushesSetT.OutT
      (TablesT.flC Model.flushesJumpRust) (liftProg fns) Idx.Verifier.Layout.FlushesJump
      Needs.Verifier.Layout.FlushesJump) :
    TablesT.SpecF env (liftProg fns) Idx.Verifier.Layout.Tables Needs.Verifier.Layout.Tables :=
  TablesT.totalF env _ _ _ Verifier.Layout.Tables.tmpl_eq Verifier.Layout.Tables.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    (LayoutP8P5k.flushesKeccakF env hnext hend hd hdk hdb hdc hds) (FieldP8P3k.fromElemEF env hnext hend)
    (RuntimeT.memset env) (RuntimeP8P1.memset env) (HashT.keccakFT env hk) (HashP8P2b.keccakF env hk)
    (RuntimeT.memcpy env (MemT.memcpyT env)) (RuntimeT.sliceIndexFail env) (RuntimeT.alloc env hnext hend)
    hfa hfs hfd hfj (RuntimeT.panicNounwindFmt env)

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
    (hfa : SpecR env (FlushesArithPartsT.PreT env) (FlushesArithF.PostF env) FlushesArithPartsT.OutT TablesT.flA
      (liftProg fns) Idx.Verifier.Layout.FlushesArith Needs.Verifier.Layout.FlushesArith)
    (hfs : SpecR env (FlushesSetT.PreT env) (FlushesSetF.PostF env) FlushesSetT.OutT
      (TablesT.flC Model.flushesSetRust) (liftProg fns) Idx.Verifier.Layout.FlushesSet
      Needs.Verifier.Layout.FlushesSet)
    (hfd : SpecR env (FlushesDerefBaseT.PreT env) (FlushesDerefF.PostF env) FlushesDerefBaseT.OutT
      (TablesT.flC Model.flushesDerefRust) (liftProg fns) Idx.Verifier.Layout.FlushesDeref
      Needs.Verifier.Layout.FlushesDeref)
    (hfj : SpecR env (FlushesSetT.PreT env) (FlushesJumpF.PostF env) FlushesSetT.OutT
      (TablesT.flC Model.flushesJumpRust) (liftProg fns) Idx.Verifier.Layout.FlushesJump
      Needs.Verifier.Layout.FlushesJump) :
    TablesT.specW env (liftProg fns) Idx.Verifier.Layout.Tables Needs.Verifier.Layout.Tables :=
  TablesT.ofF (tablesF env hnext hend hd hk hdk hdb hdc hds hfa hfs hfd hfj)

end Rv64mc.Table.LayoutP8P5l

/-- info: 'Rv64mc.Table.LayoutP8P5l.tablesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5l.tablesF

/-- info: 'Rv64mc.Table.LayoutP8P5l.tablesW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5l.tablesW

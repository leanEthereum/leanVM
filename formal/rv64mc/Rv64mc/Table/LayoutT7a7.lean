/-
  Rv64mc.Table.LayoutT7a7

  Wave 7, track T1, batch 7: the second total contract of `Table::count_columns` (`CountColumnsWinT`, the returned
  slice readable) at the image, from its static table's words (`InData`), the partial proof's `CountColumnsData`
  and the slices' words in the static data (`CountColumnsIn`), three environment facts. Then `build_layout`
  (`BuildLayoutT.total` over its outer loop's `BuildLayoutT.outer_ok`) at the image, over its callees' instances;
  left as hypotheses, environment facts: `alloc`'s two, `clmul_low`'s constant, `keccak_f`'s tables, the words of the
  static data `tables`' builders, `column_kappas`, `Vec<Form>::clone` and `count_columns` read, and the two `ctz`
  tables at `build_layout`'s own link.

  ## Main results

  * `countColumnsWin`, `buildLayout`
-/

import Rv64mc.Proof.Layout.CountColumnsWinT
import Rv64mc.Proof.Layout.BuildLayoutT.Total
import Rv64mc.Proof.Layout.BuildLayoutT.OuterE
import Rv64mc.Table.RuntimeT
import Rv64mc.Table.LayoutT7a6
import Rv64mc.Table.LayoutT7a7e
import Rv64mc.Table.LayoutT6c
import Rv64mc.Table.LayoutT2
import Rv64mc.Table.FormT6e
import Rv64mc.Table.VecT
import Rv64mc.Table.VecT6c
import Rv64mc.Gen.Link.Verifier.Layout

namespace Rv64mc.Table.LayoutT7a7

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

variable (env : Env)

theorem countColumnsWin (hin : DataRef.InData env [(Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1,
      Verifier.Layout.Table.CountColumns.d_c96_da3654e1_words Verifier.Layout.Table.CountColumns.link)])
    (hd : Spec.Layout.Table.CountColumnsData env Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1)
    (hcc : CountColumnsWinT.CountColumnsIn env Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1) :
    CountColumnsWinT.SpecT env (liftProg fns) Idx.Verifier.Layout.Table.CountColumns
      Needs.Verifier.Layout.Table.CountColumns :=
  CountColumnsWinT.total env _ _ _ Verifier.Layout.Table.CountColumns.tmpl_eq hin hd hcc
    (HoldsT.mono_need (RuntimeT.panicBoundsCheck env) (by decide)) Verifier.Layout.Table.CountColumns.wf

/-- **`build_layout` at the image** (function 45), given the static data it and its callees read. -/
theorem buildLayout (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
    (hend : env.heapEnd = 0x78000000#64)
    (hdata : DataRef.InData env (BuildLayoutT.tables Verifier.Layout.BuildLayout.link))
    (hd : FieldT.ClmulTable env) (hk : HashT.KeccakTables env)
    (hdk : DataRef.InData env [(Verifier.Layout.FlushesKeccak.link.d_c32_b0e6f25f,
      Verifier.Layout.FlushesKeccak.d_c32_b0e6f25f_words)])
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
      Verifier.Layout.FlushesArith.d_c72_414ecd3a_words)])
    (hdf : DataRef.InData env [(Verifier.Layout.FlushesSet.link.d_c16_fd223b85,
      Verifier.Layout.FlushesSet.d_c16_fd223b85_words)])
    (hdd : DataRef.InData env [(Verifier.Layout.FlushesDeref.link.d_c8_aae89fc0,
      Verifier.Layout.FlushesDeref.d_c8_aae89fc0_words), (Verifier.Layout.FlushesDeref.link.d_c16_5ec0616d,
      Verifier.Layout.FlushesDeref.d_c16_5ec0616d_words)])
    (hd1 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_f13ee6ed,
      Verifier.Layout.FlushesJump.d_c8_f13ee6ed_words)])
    (hd2 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_23d7f42b,
      Verifier.Layout.FlushesJump.d_c8_23d7f42b_words)])
    (hd3 : DataRef.InData env [(Verifier.Layout.FlushesJump.link.d_c8_aae89fc0,
      Verifier.Layout.FlushesJump.d_c8_aae89fc0_words)])
    (hck : DataRef.InData env [(Verifier.Layout.ColumnKappas.link.d_c48_a47cc263,
      Verifier.Layout.ColumnKappas.d_c48_a47cc263_words)])
    (hcl : DataRef.InData env
      [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
        (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)])
    (hin : DataRef.InData env [(Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1,
      Verifier.Layout.Table.CountColumns.d_c96_da3654e1_words Verifier.Layout.Table.CountColumns.link)])
    (hcd : Spec.Layout.Table.CountColumnsData env Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1)
    (hcc : CountColumnsWinT.CountColumnsIn env Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1) :
    BuildLayoutT.SpecT env (liftProg fns) Idx.Verifier.Layout.BuildLayout Needs.Verifier.Layout.BuildLayout :=
  have hal := (RuntimeT.alloc env hnext hend).mono_stop fun _ _ _ _ _ h => h.1
  BuildLayoutT.total Verifier.Layout.BuildLayout.tmpl_eq Verifier.Layout.BuildLayout.wf hdata
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    hal (RuntimeT.handleError env) (AllocT.reserveUsize env hnext hend)
    (LayoutT7a6.tables env hnext hend hd hk hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3)
    (LayoutT.keccakShape env) (LayoutT5a.columnKappas env hnext hend hck) (LayoutT6c.layoutStack env hnext hend)
    (LayoutT2.placementNext env) (AllocT.doReserve env hnext hend) (VecT.dropVecBusBlock env)
    (VecT6c.dropVecTable env) (RuntimeT.memcpy env (MemT.memcpyT env))
    (BuildLayoutT.outer_ok Verifier.Layout.BuildLayout.tmpl_eq Verifier.Layout.BuildLayout.wf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (LayoutT7a7e.extendTrustedKeep env hnext hend hcl) (countColumnsWin env hin hcd hcc)
      (AllocT.reserveBusBlock env hnext hend) hal (FormT6e.colAl env hnext hend hd)
      (FormT6a.cloneFormsFresh env hnext hend hcl) (RuntimeT.dropVecForm env) (RuntimeT.panicNounwindFmt env))

end Rv64mc.Table.LayoutT7a7

/-- info: 'Rv64mc.Table.LayoutT7a7.countColumnsWin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutT7a7.countColumnsWin

/-- info: 'Rv64mc.Table.LayoutT7a7.buildLayout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutT7a7.buildLayout

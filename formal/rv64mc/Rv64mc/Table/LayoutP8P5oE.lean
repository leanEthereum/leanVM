/-
  Rv64mc.Table.LayoutP8P5oE

  `build_layout` (function 45) at the image (`liftProg Gen.fns`), functionally: `BuildLayoutF.totalF` over its outer
  loop (`outer_okF`) and its tail (`tail_okF`, `GenericShunt::next` through `nextR_of`), with the callees' theorems
  at the image, the functional ones where the proof reads their values (`tables`, `extend_trusted`,
  `Vec<Form>::clone`, `column_kappas`, `stack`, `GenericShunt::next`) and the total ones elsewhere, as
  `LayoutT7a7.buildLayout` takes them. Then the windowed partial contract from it by `holds_abort_code`. Left as
  hypotheses, environment facts: `alloc`'s two, `clmul_low`'s constant, `keccak_f`'s tables, the words of the static
  data `build_layout` and its callees read.

  ## Main definitions

  * `specWA`: `SpecFA`'s windowed partial form

  ## Main results

  * `buildLayoutF`, `buildLayoutW`: `build_layout` returns `Model.buildLayoutRust`'s result
-/

import Rv64mc.Proof.Layout.BuildLayoutF.Total
import Rv64mc.Proof.Layout.BuildLayoutF.OuterAll
import Rv64mc.Proof.Layout.BuildLayoutF.TailGlue
import Rv64mc.Proof.Layout.BuildLayoutF.TailNextR
import Rv64mc.Proof.Layout.CountColumnsWinT
import Rv64mc.Table.LayoutP8P5m
import Rv64mc.Table.LayoutP8P5nE
import Rv64mc.Table.LayoutP8P5n
import Rv64mc.Table.LayoutP8P5o
import Rv64mc.Table.LayoutP8P5b
import Rv64mc.Table.RuntimeT
import Rv64mc.Table.AllocT
import Rv64mc.Table.LayoutT
import Rv64mc.Table.FormT6e
import Rv64mc.Table.VecT
import Rv64mc.Table.VecT6c
import Rv64mc.Table.MemT
import Rv64mc.Gen.Link.Verifier.Layout

namespace Rv64mc.Table.LayoutP8P5oE

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof.Layout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV in
/-- **`SpecFA`'s windowed partial form.** -/
def specWA (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ bc rows, HoldsW env p i need (BuildLayoutF.PreFA env bc rows) (BuildLayoutF.PostF env bc rows)
    BuildLayoutT.OutT

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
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
  (hcc : CountColumnsWinT.CountColumnsIn env Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1)
include hnext hend hdata hd hk hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3 hck hcl hin hcd hcc

/-- **`build_layout` at the image** (function 45) returns `Model.buildLayoutRust`'s result, total, given the static
    data it and its callees read. -/
theorem buildLayoutF :
    BuildLayoutF.SpecFA env (liftProg fns) Idx.Verifier.Layout.BuildLayout Needs.Verifier.Layout.BuildLayout :=
  have hal := (RuntimeT.alloc env hnext hend).mono_stop fun _ _ _ _ _ h => h.1
  BuildLayoutF.totalF Verifier.Layout.BuildLayout.tmpl_eq Verifier.Layout.BuildLayout.wf hdata
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hal (RuntimeT.handleError env) (AllocT.reserveUsize env hnext hend)
    (LayoutP8P5m.tablesF env hnext hend hd hk hdk hdb hdc hds hdf hd1 hd2 hd3 hdd hm0 hm1 ha0 ha1 ha2 ha3)
    (VecT.dropVecBusBlock env) (VecT6c.dropVecTable env) (RuntimeT.memcpy env (MemT.memcpyT env))
    (BuildLayoutF.outer_okF Verifier.Layout.BuildLayout.tmpl_eq Verifier.Layout.BuildLayout.wf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (LayoutP8P5nE.extendTrustedF env hnext hend hcl)
      (show CountColumnsWinT.SpecT env (liftProg fns) Idx.Verifier.Layout.Table.CountColumns
          Needs.Verifier.Layout.Table.CountColumns from
        CountColumnsWinT.total env _ _ _ Verifier.Layout.Table.CountColumns.tmpl_eq hin hcd hcc
          (HoldsT.mono_need (RuntimeT.panicBoundsCheck env) (by decide)) Verifier.Layout.Table.CountColumns.wf)
      (AllocT.reserveBusBlock env hnext hend) hal (FormT6e.colAl env hnext hend hd)
      (LayoutP8P5nE.cloneFormsF env hnext hend hcl) (RuntimeT.dropVecForm env) (RuntimeT.panicNounwindFmt env))
    (BuildLayoutF.tail_okF Verifier.Layout.BuildLayout.tmpl_eq Verifier.Layout.BuildLayout.wf
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (LayoutT.keccakShape env) (LayoutP8P5b.columnKappasF env hnext hend hck) (LayoutP8P5n.stackF env hnext hend)
      (BuildLayoutF.nextR_of (LayoutP8P5o.placementNextF env)) hal (RuntimeT.handleError env)
      (AllocT.doReserve env hnext hend))

/-- **Its windowed partial contract.** -/
theorem buildLayoutW : specWA env (liftProg fns) Idx.Verifier.Layout.BuildLayout Needs.Verifier.Layout.BuildLayout :=
  fun bc rows => (buildLayoutF env hnext hend hdata hd hk hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3
    hck hcl hin hcd hcc bc rows).holds_abort_code

end Rv64mc.Table.LayoutP8P5oE

/-- info: 'Rv64mc.Table.LayoutP8P5oE.buildLayoutF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5oE.buildLayoutF

/-- info: 'Rv64mc.Table.LayoutP8P5oE.buildLayoutW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.LayoutP8P5oE.buildLayoutW

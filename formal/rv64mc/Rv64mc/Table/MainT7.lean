/-
  Rv64mc.Table.MainT7

  `main` (function 7) total at the image (`liftProg Gen.fns`): `MainT.Total.total` at its index with the generated
  link, every part of `Proof/MainT/` instantiated with its callees' total theorems (`Bytecode::new`,
  `Input::digest`'s bounded-reader contract, the guest crate's `try_allocate_in`, `handle_error`, `halt`, `memcpy`,
  `verify_execution`), the parts' stack bounds over each callee's by `decide`. Left as hypotheses: `walk`'s
  environment facts (`Table.WalkT6`), which cover every other callee's.

  ## Main results

  * `main`
-/

import Rv64mc.Proof.MainT.Total
import Rv64mc.Proof.MainT.S14
import Rv64mc.Proof.MainT.S28B
import Rv64mc.Proof.MainT.S64
import Rv64mc.Proof.MainT.SCp
import Rv64mc.Proof.MainT.S93
import Rv64mc.Proof.MainT.SPh
import Rv64mc.Proof.MainT.SPa
import Rv64mc.Proof.MainT.SLf
import Rv64mc.Proof.MainT.SLe
import Rv64mc.Proof.MainT.SSb
import Rv64mc.Proof.MainT.SPs
import Rv64mc.Proof.MainT.SPe
import Rv64mc.Proof.MainT.SFin
import Rv64mc.Table.WalkT6
import Rv64mc.Table.RuntimeT7i
import Rv64mc.Table.BytecodeT7e2

namespace Rv64mc.Table.MainT7

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
include hnext hend

variable (hk : HashT.KeccakTables env) (hc : FieldT.ClmulTable env)
    (hdata : DataRef.InData env (Layout.BuildLayoutT.tables Verifier.Layout.BuildLayout.link))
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
    (hfv : DataRef.InData env
      [(Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_d6dfd6bc, Alloc.Vec.VecForm.AsClone.Clone.d_c8_d6dfd6bc_words),
        (Alloc.Vec.VecForm.AsClone.Clone.link.d_c8_51ab739d, Alloc.Vec.VecForm.AsClone.Clone.d_c8_51ab739d_words)])
    (hin : DataRef.InData env [(Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1,
      Verifier.Layout.Table.CountColumns.d_c96_da3654e1_words Verifier.Layout.Table.CountColumns.link)])
    (hcd : Spec.Layout.Table.CountColumnsData env Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1)
    (hcc : Layout.CountColumnsWinT.CountColumnsIn env Verifier.Layout.Table.CountColumns.link.d_c96_da3654e1)
    (hdiv : DataRef.InData env [(Verifier.Field.Scaled.New.link.d_c8_a4f5b9af,
      Verifier.Field.Scaled.New.d_c8_a4f5b9af_words)])
    (hfd : DataRef.InData env
      [(Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.link.d_c8_131d94e1,
        Alloc.Vec.SpecFromIterNested.VecOptionE.AsSpecFromIterNestedOptiH0c7a0891.FromIter.d_c8_131d94e1_words)])
    (hfe : DataRef.InData env
      [(Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.link.d_c8_51ab739d,
        Alloc.Vec.SpecFromElem.Form.AsSpecFromElem.FromElemGlobal.d_c8_51ab739d_words)])
    (hnc : DataRef.InData env [(Verifier.Layout.Table.NConstraints.link.d_c48_401b839e,
      Verifier.Layout.Table.NConstraints.d_c48_401b839e_words)])
    (hopt : DataRef.InData env [(Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.link.d_c8_d6dfd6bc,
      Alloc.Vec.SpecFromElem.OptionE.AsSpecFromElem.FromElemGlobal.d_c8_d6dfd6bc_words)])
    (hw : DataRef.InData env [(Verifier.Bus.TableSumcheck.link.d_c48_a47cc263,
      Verifier.Bus.TableSumcheck.d_c48_a47cc263_words)])
    (hpr : Field.ESumProjectT.Tab env Verifier.Field.E.SumMapFilterRangeUsizeVeHf05a01b5.link)
    (hemb : DataRef.InData env [(Verifier.Keccak.InstanceWeights.link.d_c64_a72ced70,
      Verifier.Keccak.InstanceWeights.d_c64_a72ced70_words)])
    (hlc : DataRef.InData env [(Core.Array.TryFromFnNeverShortCircuHc949fc7d.link.d_c8_e5d50e4a,
      Core.Array.TryFromFnNeverShortCircuHc949fc7d.d_c8_e5d50e4a_words)])
    (hpi : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c200_f4afdee4,
      Verifier.Keccak.LinearTransposeE.d_c200_f4afdee4_words)])
    (hrhoD : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c100_179d68cc,
      Verifier.Keccak.LinearTransposeE.d_c100_179d68cc_words)])
    (hrho : Keccak.LinearTranspose.RhoAt env Verifier.Keccak.LinearTransposeE.link.d_c100_179d68cc)
    (hmagic : DataRef.InData env [(Verifier.Keccak.LinearTransposeE.link.d_c8_e5d50e4a,
      Verifier.Keccak.LinearTransposeE.d_c8_e5d50e4a_words)])
    (hq : DataRef.InData env (Verifier.Whir.WhirQueries.tables Verifier.Whir.WhirQueries.link))
    (hmt : DataRef.InData env (Transcript.MerkleT.tables Verifier.Transcript.Transcript.Merkle.link))
    (hst : DataRef.InData env (Whir.SampleQueriesT.tables Verifier.Whir.SampleQueries.link))
include hk hc hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3 hck hfv hin hcd hcc hdiv hfd hfe hnc
  hopt hw hpr hemb hlc hpi hrhoD hrho hmagic hq hmt hst

/-- **`main` at the image**, its total contract (`MainSpecT`) with the stack `Gen.Needs` gives. -/
theorem main : MainSpecT env (liftProg fns) Idx.Main Needs.Main := by
  have hve := WalkT6.verifyExecution env hnext hend hk hc hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1
    hd2 hd3 hck hfv hin hcd hcc hdiv hfd hfe hnc hopt hw hpr hemb hlc hpi hrhoD hrho hmagic hq hmt hst
  have hnew := BytecodeT7e2.bytecodeNew env hnext hend hk
  have hdg := RuntimeT7i.inputDigestB env
  have hta := AllocT.tryAllocateInRv64 env hnext hend
  have hhe := RuntimeT.handleError env
  have hha := RuntimeT.halt env
  have hcp := CopyUseT.memcpy env
  have hL := Main.wf
  have hp := Main.tmpl_eq
  exact MainT.total env _ _ Main.link hp (by decide) hend
    (MainT.s14 _ _ _ hp hL (by decide) hnew hha)
    (MainT.s28 _ _ _ hp hL (by decide) (by decide) (by decide) hdg hta hha hhe)
    (MainT.s64 _ _ _ hp hL (by decide) hha) (MainT.sCp _ _ _ hp hL (by decide) hha)
    (MainT.s93 _ _ _ hp hL (by decide) (by decide) hta hhe) (MainT.sPh _ _ _ hp hL (by decide) (by decide) hta hhe hha)
    (MainT.sPa _ _ _ hp hL (by decide) hta hhe hha) (MainT.sLf _ _ _ hp (by decide))
    (MainT.sLe _ _ _ hp hL (by decide) hta hhe hha) (MainT.sSb _ _ _ hp hL (by decide) (by decide) hdg hcp)
    (MainT.sPs _ _ _ hp (by decide)) (MainT.sPe _ _ _ hp (by decide)) (MainT.sFin _ _ _ hp hL (by decide) hve hha)

end Rv64mc.Table.MainT7

/-- info: 'Rv64mc.Table.MainT7.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.MainT7.main

/-
  Rv64mc.Table.WalkT6

  `walk` (function 42) total at the image (`liftProg Gen.fns`): `WalkT.totalS` at its index, with the generated
  link, the stack `Gen.Needs` gives (its bound over each callee's by `decide`), and its callees' total theorems;
  `halves`, `committed` and `finish` at the second contracts `WalkT.hvSafe`, `WalkT.cmSafe` and `WalkT.finishSafe`
  over their templates, `dot`'s contract on unequal lengths `VerifyKeccakT.neT` at `dot`'s template. Left as
  hypotheses: the union of the callees' environment facts (`env`'s two, `keccak_f`'s and `clmul_low`'s tables,
  `build_layout`'s and `verify_bus_balance`'s static words, `N_CONSTRAINTS`, `table_sumcheck`'s and
  `verify_keccak`'s static words, the WHIR query, `merkle` and `sample_queries` tables, `from_elem`'s and
  `Scaled::new`'s words). `verify_execution` (214), a tail call of `walk`, has `walk`'s contract
  (`WalkT.VerifyExecutionT.total`).

  ## Main results

  * `walk`, `verifyExecution`
-/

import Rv64mc.Proof.WalkT.TotalS
import Rv64mc.Proof.WalkT.VerifyExecutionT
import Rv64mc.Table.TranscriptT
import Rv64mc.Table.TranscriptT3
import Rv64mc.Table.TranscriptT4
import Rv64mc.Table.RuntimeT
import Rv64mc.Table.LayoutT
import Rv64mc.Table.LayoutT7a7
import Rv64mc.Table.CopyUseT
import Rv64mc.Table.DigestT
import Rv64mc.Table.BusT7c2
import Rv64mc.Table.BusT7c4
import Rv64mc.Table.FieldT2
import Rv64mc.Table.DotT2
import Rv64mc.Table.VecT
import Rv64mc.Table.VecT2
import Rv64mc.Table.VecT6c
import Rv64mc.Table.VecT7f
import Rv64mc.Table.AllocT
import Rv64mc.Table.MultilinearT7d
import Rv64mc.Table.KeccakT7d3
import Rv64mc.Table.WhirT6f
import Rv64mc.Table.WhirT7b3
import Rv64mc.Gen.Link.Verifier

namespace Rv64mc.Table.WalkT6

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

/-- **`walk` at the image**, its total contract. -/
theorem walk :
    WalkT.specT env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk :=
  WalkT.totalS env _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    (TranscriptT3.transcriptNew env hk) (TranscriptT4.nextScalars env hk hnext hend) (RuntimeT.alloc env hnext hend)
    (RuntimeT.panicBoundsCheck env) (RuntimeT.handleError env) (RuntimeT.sliceIndexFail env)
    (LayoutT7a7.buildLayout env hnext hend hdata hc hk hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3
      hck hfv hin hcd hcc)
    (CopyUseT.memcpy env) (DigestT.digestFromHalves env) (TranscriptT4.readOod env hk hnext hend)
    (BusT7c4.verifyBusBalanceC env hnext hend hk hc hdiv hfd hfe hfv) (LayoutT.nConstraints env hnc)
    (TranscriptT.grindingBits env) (TranscriptT3.grindCheck env hk) (TranscriptT3.sample env hk)
    (FieldT2.powers env hnext hend hc) (RuntimeT.panicFmt env) (DotT2.dotOwn env hc)
    (Keccak.VerifyKeccakT.neT env _ _ _ Verifier.Multilinear.Dot.tmpl_eq Verifier.Multilinear.Dot.wf (by decide)
      (RuntimeT.assertFailedUsizeUsize env))
    (BusT7c2.tableSumcheck env hnext hend hk hc hopt hnc hw) (VecT.cloneE env hnext hend)
    (AllocT.doReserve env hnext hend)
    (WalkT.hvSafe env _ _ _ Verifier.Hash.Digest.Halves.tmpl_eq Verifier.Hash.Digest.Halves.wf
      (need := Needs.Verifier.Hash.Digest.Halves) (by decide)
      (CopyUseT.digestWords env))
    (WalkT.cmSafe env _ _ _ Verifier.Layout.Layout.Committed.tmpl_eq Needs.Verifier.Layout.Layout.Committed)
    (VecT2.fromElemE env hnext hend) (MultilinearT7d.multilinearEvalK env hc hdiv hnext hend)
    (AllocT.growOneColumnClaim env hnext hend)
    (KeccakT7d3.verifyKeccak env hnext hend hc hk hpr hdiv hemb hfd hlc hpi hrhoD hrho hmagic hopt)
    (WhirT6f.ringSwitch env hc hk hnext hend) (AllocT.boxNewUninit env hnext hend)
    (VecT7f.extendStackWeightsW env hnext hend) (AllocT.growOneStackClaim env hnext hend)
    (WhirT7b3.verifyStackedOpening env hc hk hq hmt hst hopt hdiv hnext hend)
    (WalkT.finishSafe env _ _ _ Verifier.Transcript.Transcript.Finish.tmpl_eq
      Needs.Verifier.Transcript.Transcript.Finish)
    (RuntimeT.dropVecStackClaim env) (VecT.dropVecVecForm env) (VecT6c.dropLayout env)

/-- **`verify_execution` at the image** (function 214, a tail call of `walk`), `walk`'s contract. -/
theorem verifyExecution :
    WalkT.specT env (liftProg fns) Idx.Verifier.VerifyExecution Needs.Verifier.VerifyExecution :=
  WalkT.VerifyExecutionT.total _ _ Verifier.VerifyExecution.link Verifier.VerifyExecution.tmpl_eq
    Verifier.VerifyExecution.wf
    (walk env hnext hend hk hc hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3 hck hfv hin hcd hcc
      hdiv hfd hfe hnc hopt hw hpr hemb hlc hpi hrhoD hrho hmagic hq hmt hst)

end Rv64mc.Table.WalkT6

/-- info: 'Rv64mc.Table.WalkT6.walk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkT6.walk

/-- info: 'Rv64mc.Table.WalkT6.verifyExecution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkT6.verifyExecution

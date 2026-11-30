/-
  Rv64mc.Table.BoolB3d

  Wave 8 track B3d, `walk`'s no-abort contract at the image (`liftProg Gen.fns`):

  * `spongeG`, `tnGround`: `Sponge::new` (function 44) with its tag `None`, and `Transcript::new` (43) leaving no
    ground challenge waiting (`WalkB.TnGround`), what `walk`'s `S0` reads after the call.

  ## Main results

  * the theorems above
-/

import Rv64mc.Table.WalkT6
import Rv64mc.Table.BoolB3d2
import Rv64mc.Table.BoolB3b2
import Rv64mc.Table.BoolB3e
import Rv64mc.Table.BoolB2c8
import Rv64mc.Table.BoolB2b5
import Rv64mc.Table.BoolB2a4
import Rv64mc.Table.BoolB2a5
import Rv64mc.Table.BoolB2a7
import Rv64mc.Table.BoolB2b2
import Rv64mc.Table.BoolB1e19
import Rv64mc.Table.LayoutP8P5oE
import Rv64mc.Table.BoolB1a3
import Rv64mc.Table.BoolB1bI
import Rv64mc.Proof.WalkB.Total
import Rv64mc.Proof.WalkB.Lower
import Rv64mc.Proof.WalkB.VerifyExecution
import Rv64mc.Proof.WalkB.P45Y
import Rv64mc.Proof.WalkB.S2Y
import Rv64mc.Proof.WalkB.P48Y
import Rv64mc.Proof.WalkB.S3X
import Rv64mc.Proof.WalkB.S4X
import Rv64mc.Proof.WalkB.S6X
import Rv64mc.Proof.WalkB.S7XC
import Rv64mc.Proof.WalkB.S10
import Rv64mc.Proof.WalkB.Exits
import Rv64mc.Proof.WalkB.S1
import Rv64mc.Proof.WalkB.S5

namespace Rv64mc.Table.BoolB3d

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof

variable (env : Env)

/-- **`Sponge::new` with its ground tag** (function 44). -/
theorem spongeG (hd : HashT.KeccakTables env) :
    Transcript.NewGround.SpongeG env (liftProg fns) Idx.Verifier.Transcript.Sponge.New
      Needs.Verifier.Transcript.Sponge.New :=
  Transcript.NewGround.spongeG env _ _ _ Verifier.Transcript.Sponge.New.tmpl_eq Verifier.Transcript.Sponge.New.wf
    (by decide) (by decide) (by decide) (by decide) (CopyUseT.digestWords env) (VecT.memset env)
    (HashT.keccakFT env hd) (CopyUseT.memcpy env)

/-- **`Transcript::new` leaves no ground challenge waiting** (function 43). -/
theorem tnGround (hd : HashT.KeccakTables env) :
    WalkB.TnGround env (liftProg fns) Idx.Verifier.Transcript.Transcript.New
      Needs.Verifier.Transcript.Transcript.New :=
  WalkB.tnGround (env := env) _ _ _ Verifier.Transcript.Transcript.New.tmpl_eq
    Verifier.Transcript.Transcript.New.wf (by decide) (spongeG env hd)


section Walk

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
  (hlo : 0x78000000 ≤ env.staticLo.toNat)
include hnext hend hlo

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


/-- **`walk` never aborts at the image** (function 42): `WalkB.specB`, from its parts with their callees'
    no-abort `Table` theorems. -/
theorem walkB :
    WalkB.specB env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk :=
  WalkB.totalP env _ _ _ Verifier.Walk.tmpl_eq (by decide)
    (WalkB.s0aB _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (BoolB3b.transcriptNewW env hk)
      (tnGround env hk))
    (WalkB.s1B _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (by decide)
      (BoolB2b2.nextScalarsWE env hk hnext) (BoolB1a.allocW env hnext))
    (WalkB.p45Y _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide)
      ((Env.lowerHeap_self env) ▸ BoolB1e19.buildLayoutW env env.heapEnd hnext hend hc hk hdata hdk hdb hdc hds hm0
        hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3 hck hfv hin hcd hcc)
      (LayoutP8P5oE.buildLayoutW env hnext hend hdata hc hk hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2
        hd3 hck hfv hin hcd hcc))
    (WalkB.s2Y _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (by decide) (by decide) (by decide)
      (BoolB0.memcpyW env) (BoolB2b2.nextScalarsWE env hk hnext) (BoolB2a7.digestFromHalvesW env)
      (BoolB2a5.readOodW env hnext hk))
    (WalkB.p48Y _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide)
      (BoolB2c8.verifyBusBalanceWC env hnext hlo hk hc hdiv hfd hfe hfv)
      (BusT7c4.verifyBusBalanceC env hnext hend hk hc hdiv hfd hfe hfv))
    (WalkB.s3X _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (by decide) (by decide) (by decide)
      (by decide) (BoolB1e.nConstraintsW env hnc) (BoolB3b.grindingBitsW env) (BoolB1c.grindCheckW env hk)
      (BoolB1c.sampleW env hk) (BoolB1b3.powersW env hnext hc))
    (WalkB.s4X _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (by decide) (BoolB1b.dotSafeW env hc)
      (BoolB3e.tableSumcheckPW env hnext hc hk hopt hnc hw))
    (WalkB.s5X _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (BoolB1a3.cloneEW env hnext)
      (BoolB1a.doReserveW env hnext) (BoolB1c.sampleW env hk) (BoolB3b.digestHalvesW env)
      (LayoutLeafT.committed env) (BoolB3b.committedW env) (BoolB1a3.fromElemEW env hnext)
      (BoolB1bI.multilinearEvalKW env hnext hdiv hc) (BoolB1a2.growOneColumnClaimW env hnext))
    (WalkB.s6X _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide)
      (BoolB2b5.verifyKeccakW env hnext hc hk hdiv hpr hemb hfd hlc hpi hrhoD hrho hmagic hopt))
    (WalkB.s7X _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (by decide) (by decide) (by decide)
      (BoolB1a2.growOneColumnClaimW env hnext) (BoolB2a4.ringSwitchW env hnext hc hk)
      (BoolB3d2.ringSwitchPt env hc hk hnext hend) (LayoutLeafT.committed env) (BoolB3b.committedW env)
      (BoolB0.boxNewUninitW env hnext))
    (WalkB.s8X _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (BoolB3b2.extendStackWeightsW env hnext))
    (WalkB.s9X _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (BoolB1a2.growOneStackClaimW env hnext))
    (WalkB.p66X _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide)
      ((Env.lowerHeap_self env) ▸ BoolB2a7.verifyStackedOpeningW env hc hk hq hmt hst hopt hdiv hnext hend
        env.heapEnd))
    (WalkB.s10B _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide)
      (WalkT.finishSafe env _ _ _ Verifier.Transcript.Transcript.Finish.tmpl_eq
        Needs.Verifier.Transcript.Transcript.Finish))
    (WalkB.e712B _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (RuntimeT.dropVecStackClaim env))
    (WalkB.e192B _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (VecT.dropVecVecForm env))
    (WalkB.e236B _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (VecT6c.dropLayout env))

/-- **`verify_execution` never aborts at the image** (function 214, a tail call of `walk`), `walk`'s contract. -/
theorem verifyExecutionB :
    WalkB.specB env (liftProg fns) Idx.Verifier.VerifyExecution Needs.Verifier.VerifyExecution :=
  WalkB.VerifyExecution.totalB _ _ Verifier.VerifyExecution.link Verifier.VerifyExecution.tmpl_eq
    Verifier.VerifyExecution.wf
    (walkB env hnext hend hlo hk hc hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3 hck hfv hin hcd
      hcc hdiv hfd hfe hnc hopt hw hpr hemb hlc hpi hrhoD hrho hmagic hq hmt hst)

end Walk

end Rv64mc.Table.BoolB3d

/-- info: 'Rv64mc.Table.BoolB3d.spongeG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3d.spongeG

/-- info: 'Rv64mc.Table.BoolB3d.tnGround' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3d.tnGround

/-- info: 'Rv64mc.Table.BoolB3d.walkB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3d.walkB

/-- info: 'Rv64mc.Table.BoolB3d.verifyExecutionB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.BoolB3d.verifyExecutionB

/-
  Rv64mc.Table.WalkP8P11

  Wave 8 track P11, `walk`'s (function 42) combined parts (functional and with no abort, `WalkC.PartC`) at the image
  (`liftProg Gen.fns`), each from its callees' `Table` theorems: the combined form of `walk`'s no-abort parts
  (`BoolB3d.walkB`'s arguments) with the callees' functional contracts.

  ## Main results

  * the parts `s0I`, `s1I`, `p45I`, `s2I`, `p48s4I`, `s5I`, `s67I`, `s8I`, `s9I`, `p66I`, `s10I`, `e712I`, `e192I`,
    `e236I`
  * `walkC`, `verifyExecutionC` (`WalkC.FnC`), `walkCW`, `verifyExecutionCW` (`WalkC.specAlCWB`)
-/

import Rv64mc.Table.BoolB3d
import Rv64mc.Table.WalkT6
import Rv64mc.Table.TranscriptP8P2b
import Rv64mc.Table.TranscriptP8P2h
import Rv64mc.Table.WhirP8P2g
import Rv64mc.Table.BusP8P10a
import Rv64mc.Table.BusP8P10b
import Rv64mc.Table.BusP8P6g
import Rv64mc.Table.KeccakP8P2p
import Rv64mc.Table.WhirP8P7
import Rv64mc.Table.TranscriptT
import Rv64mc.Table.TranscriptT3
import Rv64mc.Table.FieldT2
import Rv64mc.Table.DotT2
import Rv64mc.Table.LayoutT
import Rv64mc.Proof.WalkC.Total
import Rv64mc.Proof.WalkC.S0
import Rv64mc.Proof.WalkC.S1
import Rv64mc.Proof.WalkC.P45
import Rv64mc.Proof.WalkC.S2
import Rv64mc.Proof.WalkC.P48S4
import Rv64mc.Proof.WalkC.P66
import Rv64mc.Proof.WalkC.S9
import Rv64mc.Proof.WalkC.Exits
import Rv64mc.Proof.WalkC.S7ED
import Rv64mc.Table.TranscriptP8P3m
import Rv64mc.Proof.WalkC.HypF4Fr
import Rv64mc.Proof.WalkC.S8
import Rv64mc.Proof.WalkC.S5E
import Rv64mc.Proof.WalkC.TotalE
import Rv64mc.Proof.WalkC.VerifyExecution
import Rv64mc.Table.HashP8P1
import Rv64mc.Table.FieldP8P3k
import Rv64mc.Table.MultilinearP8P3p
import Rv64mc.Table.KeccakP8P13b
import Rv64mc.Table.AllocP8P13a
import Rv64mc.Table.RuntimeP8P13a

namespace Rv64mc.Table.WalkP8P11

open MachineChecked.RiscV.Lift Rv64mc.Gen Rv64mc.Proof

variable (env : Env) (hnext : VerifierRv64.Bump.AsGlobalAlloc.Alloc.link.d_NEXT.addr = env.nextAddr)
  (hend : env.heapEnd = 0x78000000#64)
  (hlo : 0x78000000 ≤ env.staticLo.toNat)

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
variable (hhi : env.staticHi = env.nextAddr)
    (hz : DataRef.InData env [(Verifier.Bus.VerifyBusBalance.link.d_c96_2ea9ab91,
      Verifier.Bus.VerifyBusBalance.d_c96_2ea9ab91_words)])
    (hwb : DataRef.InData env [(Verifier.Bus.VerifyBusBalance.link.d_c16_4cbbd8ca,
      Verifier.Bus.VerifyBusBalance.d_c16_4cbbd8ca_words)])
    (hz11 : DataRef.InData env [(Verifier.Keccak.VerifyLayer.link.d_c264_44b8aa4d,
      Verifier.Keccak.VerifyLayer.d_c264_44b8aa4d_words)])
    (hz4 : DataRef.InData env [(Verifier.Keccak.VerifyKeccak.link.d_c96_2ea9ab91,
      Verifier.Keccak.VerifyKeccak.d_c96_2ea9ab91_words)])

include hk in
/-- `S0`: `Transcript::new`. -/
theorem s0I : WalkC.S0C env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk :=
  WalkC.s0C _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (BoolB3b.transcriptNewW env hk)
    (BoolB3d.tnGround env hk) (TranscriptP8P2b.transcriptNew env hk)

include hnext hend hk in
/-- `S1`: the announced words, their checks, the rows' copy. -/
theorem s1I : WalkC.S1C env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk :=
  WalkC.s1C _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (by decide)
    (BoolB2b2.nextScalarsWE env hk hnext) (TranscriptP8P2h.nextScalars env hk hnext hend) (BoolB1a.allocW env hnext)

include hnext hend hc hk hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3 hck hfv hin hcd hcc in
/-- `P45`: `build_layout`. -/
theorem p45I : WalkC.P45C env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk :=
  WalkC.p45C _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide)
    ((Env.lowerHeap_self env) ▸ BoolB1e19.buildLayoutW env env.heapEnd hnext hend hc hk hdata hdk hdb hdc hds hm0
      hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3 hck hfv hin hcd hcc)
    (LayoutP8P5oE.buildLayoutW env hnext hend hdata hc hk hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2
      hd3 hck hfv hin hcd hcc)

include hnext hend hk in
/-- `S2`: the `Layout` moved, `stack_log`'s check, the root, `read_ood`. -/
theorem s2I : WalkC.S2C env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk :=
  WalkC.s2C _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (by decide) (by decide) (by decide)
    (BoolB0.memcpyW env) (BoolB2b2.nextScalarsWE env hk hnext) (TranscriptP8P2h.nextScalars env hk hnext hend)
    (BoolB2a7.digestFromHalvesW env) (BoolB2a5.readOodW env hnext hk) (WhirP8P2g.readOod env hk hnext hend)

include hnext hend hlo hk hc hdiv hfd hfe hfv hhi hz hwb hnc hopt hw in
/-- `P48` to `S4`: `verify_bus_balance`, the grind, the powers, `table_sumcheck`. -/
theorem p48s4I : WalkC.P48S4C env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk :=
  WalkC.p48s4C _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (BusP8P10a.verifyBusBalanceWS env hnext hlo hk hc hdiv hfd hfe hfv)
    (BusT7c4.verifyBusBalanceC env hnext hend hk hc hdiv hfd hfe hfv)
    (BusP8P6g.verifyBusBalanceF env hnext hend hhi hk hc hdiv hfe hfv hz hwb hfd)
    (BoolB1e.nConstraintsW env hnc) (LayoutT.nConstraints env hnc)
    (BoolB3b.grindingBitsW env) (TranscriptT.grindingBits env)
    (BoolB1c.grindCheckW env hk) (TranscriptT3.grindCheck env hk) (TranscriptP8P2b.grindCheck env hk)
    (BoolB1c.sampleW env hk) (TranscriptT3.sample env hk) (TranscriptP8P2b.sample env hk)
    (BoolB1b3.powersW env hnext hc) (FieldT2.powers env hnext hend hc)
    (BoolB1b.dotSafeW env hc) (DotT2.dotOwn env hc)
    (Keccak.VerifyKeccakT.neT env _ _ _ Verifier.Multilinear.Dot.tmpl_eq Verifier.Multilinear.Dot.wf (by decide)
      (RuntimeT.assertFailedUsizeUsize env))
    (BoolB3e.tableSumcheckPW env hnext hc hk hopt hnc hw)
    (BusP8P10b.tableSumcheckFF env hnext hend hc hk hopt hnc hw)

include hnext hend hc hk hq hmt hst hopt hdiv in
/-- `P66`: `verify_stacked_opening`. -/
theorem p66I : WalkC.P66C env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk :=
  WalkC.p66C _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide)
    (WhirP8P7.verifyStackedOpeningF env hc hk hq hmt hst hopt hdiv hnext hend)

include hnext in
/-- `S9`: the out-of-domain claim pushed. -/
theorem s9I : WalkC.PartC env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk 1330 WalkC.I665E
    [(1382, WalkC.I691C), (384, WalkC.X192C)] :=
  WalkC.s9E _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (BoolB1a2.growOneStackClaimW env hnext)

/-- `S10`: `finish`, the `Summary` or an error stored. -/
theorem s10I : WalkC.S10C env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk :=
  WalkC.s10C _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide)
    (WalkT.finishSafe env _ _ _ Verifier.Transcript.Transcript.Finish.tmpl_eq
      Needs.Verifier.Transcript.Transcript.Finish) (Transcript.finish env)

/-- The exits: the stack claims, the bus forms, the `Layout` dropped. -/
theorem e712I : WalkC.E712C env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk :=
  WalkC.e712C _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (RuntimeT.dropVecStackClaim env)

theorem e192I : WalkC.E192C env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk :=
  WalkC.e192C _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (VecT.dropVecVecForm env)

theorem e236I : WalkC.E236C env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk :=
  WalkC.e236C _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (VecT6c.dropLayout env)

include hnext hend hk hc hpr hdiv hemb hfd hlc hpi hrhoD hrho hmagic hopt hz11 hz4 in
/-- `S6` and `S7`: `verify_keccak` (its openings fresh, `KeccakP8P13b.verifyKeccakFr`), the outputs' claim,
    `ring_switch`, the placed ring claim, the iterator. -/
theorem s67I : WalkC.PartC env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk 1048 WalkC.I524E
    [(1322, WalkC.I661E), (384, WalkC.X192C)] :=
  WalkC.s67E _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (by decide) (by decide) (by decide) (by decide)
    (BoolB2b5.verifyKeccakW env hnext hc hk hdiv hpr hemb hfd hlc hpi hrhoD hrho hmagic hopt)
    (WalkC.hypF4_of_fnFr (KeccakP8P13b.verifyKeccakFr env hnext hend hz11 hz4 hk hc hpr hdiv hemb hfd hlc hpi hrhoD
      hrho hmagic hopt))
    (BoolB1a2.growOneColumnClaimW env hnext) (BoolB2a4.ringSwitchW env hnext hc hk)
    (BoolB3d2.ringSwitchPt env hc hk hnext hend) (TranscriptP8P3m.ringSwitchF env hk hc hnext hend)
    (LayoutLeafT.committed env) (BoolB3b.committedW env) (BoolB0.boxNewUninitW env hnext)

include hnext hend in
/-- `S8`: `extend_desugared`, its pushed points apart from the returned buffer (F8, `AllocP8P13a`). -/
theorem s8I : WalkC.PartC env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk 1322 WalkC.I661E
    [(1330, WalkC.I665E), (384, WalkC.X192C)] :=
  WalkC.s8C _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (BoolB3b2.extendStackWeightsW env hnext)
    (AllocP8P13a.extendStackWeightsFA env hnext hend)

include hnext hend hk hc hdiv in
/-- `S5`: the column claims, the public input's claims (`clone` with its empty pointer, F6, `RuntimeP8P13a`). -/
theorem s5I : WalkC.PartC env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk 570 WalkC.I285C
    [(1048, WalkC.I524E), (384, WalkC.X192C)] :=
  WalkC.s5E _ _ _ Verifier.Walk.tmpl_eq Verifier.Walk.wf (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (BoolB1a.doReserveW env hnext) (BoolB1a3.cloneEW env hnext) (RuntimeP8P13a.cloneEP env hnext hend)
    (BoolB1c.sampleW env hk) (TranscriptP8P2b.sample env hk) (BoolB3b.digestHalvesW env)
    (HashP8P1.digestHalves env) (LayoutLeafT.committed env) (BoolB3b.committedW env)
    (BoolB1a3.fromElemEW env hnext) (FieldP8P3k.fromElemEF env hnext hend)
    (BoolB1bI.multilinearEvalKW env hnext hdiv hc) (MultilinearP8P3p.multilinearEvalKF env hc hdiv hnext hend)
    (BoolB1a2.growOneColumnClaimW env hnext)

include hnext hend hlo hk hc hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3 hck hfv hin hcd hcc hdiv
  hfd hfe hnc hopt hw hpr hemb hlc hpi hrhoD hrho hmagic hq hmt hst hhi hz hwb hz11 hz4

/-- **`walk` functionally and with no abort at the image** (function 42): `WalkC.FnC`, from its combined parts. -/
theorem walkC : WalkC.FnC env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk :=
  WalkC.totalE env _ _ _ Verifier.Walk.tmpl_eq (by decide)
    (s0I env (hk := hk)) (s1I env (hnext := hnext) (hend := hend) (hk := hk))
    (p45I env (hnext := hnext) (hend := hend) (hk := hk) (hc := hc) (hdata := hdata) (hdk := hdk) (hdb := hdb)
      (hdc := hdc) (hds := hds) (hm0 := hm0) (hm1 := hm1) (ha0 := ha0) (ha1 := ha1) (ha2 := ha2) (ha3 := ha3)
      (hdf := hdf) (hdd := hdd) (hd1 := hd1) (hd2 := hd2) (hd3 := hd3) (hck := hck) (hfv := hfv) (hin := hin)
      (hcd := hcd) (hcc := hcc))
    (s2I env (hnext := hnext) (hend := hend) (hk := hk)) (p48s4I env (hnext := hnext) (hend := hend) (hlo := hlo)
      (hk := hk) (hc := hc) (hdiv := hdiv) (hfd := hfd) (hfe := hfe) (hfv := hfv) (hnc := hnc) (hopt := hopt) (hw := hw)
      (hhi := hhi) (hz := hz) (hwb := hwb))
    (s5I env (hnext := hnext) (hend := hend) (hk := hk) (hc := hc) (hdiv := hdiv))
    (s67I env (hnext := hnext) (hend := hend) (hk := hk) (hc := hc) (hdiv := hdiv) (hfd := hfd) (hopt := hopt)
      (hpr := hpr) (hemb := hemb) (hlc := hlc) (hpi := hpi) (hrhoD := hrhoD) (hrho := hrho) (hmagic := hmagic)
      (hz11 := hz11) (hz4 := hz4))
    (s8I env (hnext := hnext) (hend := hend)) (s9I env (hnext := hnext)) (p66I env (hnext := hnext) (hend := hend)
      (hk := hk) (hc := hc) (hdiv := hdiv) (hopt := hopt) (hq := hq) (hmt := hmt) (hst := hst)) (s10I env) (e712I env)
    (e192I env) (e236I env)

/-- **`verify_execution` functionally and with no abort at the image** (function 214, a tail call of `walk`). -/
theorem verifyExecutionC :
    WalkC.FnC env (liftProg fns) Idx.Verifier.VerifyExecution Needs.Verifier.VerifyExecution :=
  WalkC.totalVE _ _ Verifier.VerifyExecution.link Verifier.VerifyExecution.tmpl_eq Verifier.VerifyExecution.wf
    (walkC env hnext hend hlo hk hc hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3 hck hfv hin hcd
      hcc hdiv hfd hfe hnc hopt hw hpr hemb hlc hpi hrhoD hrho hmagic hq hmt hst hhi hz hwb hz11 hz4)

/-- **`walk`'s two-sided windowed contract at the image** (`WalkC.specAlCWB`). -/
theorem walkCW : WalkC.specAlCWB env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk :=
  WalkC.specAlCWB_of (walkC env hnext hend hlo hk hc hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd hd1 hd2 hd3
    hck hfv hin hcd hcc hdiv hfd hfe hnc hopt hw hpr hemb hlc hpi hrhoD hrho hmagic hq hmt hst hhi hz hwb hz11 hz4)

/-- **`verify_execution`'s two-sided windowed contract at the image** (`WalkC.specAlCWB`), what `main` takes. -/
theorem verifyExecutionCW :
    WalkC.specAlCWB env (liftProg fns) Idx.Verifier.VerifyExecution Needs.Verifier.VerifyExecution :=
  WalkC.specAlCWB_of (verifyExecutionC env hnext hend hlo hk hc hdata hdk hdb hdc hds hm0 hm1 ha0 ha1 ha2 ha3 hdf hdd
    hd1 hd2 hd3 hck hfv hin hcd hcc hdiv hfd hfe hnc hopt hw hpr hemb hlc hpi hrhoD hrho hmagic hq hmt hst hhi hz hwb
    hz11 hz4)

end Rv64mc.Table.WalkP8P11

/-- info: 'Rv64mc.Table.WalkP8P11.walkC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkP8P11.walkC

/-- info: 'Rv64mc.Table.WalkP8P11.verifyExecutionC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkP8P11.verifyExecutionC

/-- info: 'Rv64mc.Table.WalkP8P11.walkCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkP8P11.walkCW

/-- info: 'Rv64mc.Table.WalkP8P11.verifyExecutionCW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkP8P11.verifyExecutionCW

/-- info: 'Rv64mc.Table.WalkP8P11.s0I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkP8P11.s0I

/-- info: 'Rv64mc.Table.WalkP8P11.s1I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkP8P11.s1I

/-- info: 'Rv64mc.Table.WalkP8P11.p45I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkP8P11.p45I

/-- info: 'Rv64mc.Table.WalkP8P11.s2I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkP8P11.s2I

/-- info: 'Rv64mc.Table.WalkP8P11.p48s4I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkP8P11.p48s4I

/-- info: 'Rv64mc.Table.WalkP8P11.p66I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkP8P11.p66I

/-- info: 'Rv64mc.Table.WalkP8P11.s9I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkP8P11.s9I

/-- info: 'Rv64mc.Table.WalkP8P11.s10I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkP8P11.s10I

/-- info: 'Rv64mc.Table.WalkP8P11.e712I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkP8P11.e712I

/-- info: 'Rv64mc.Table.WalkP8P11.e192I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkP8P11.e192I

/-- info: 'Rv64mc.Table.WalkP8P11.e236I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkP8P11.e236I

/-- info: 'Rv64mc.Table.WalkP8P11.s67I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkP8P11.s67I

/-- info: 'Rv64mc.Table.WalkP8P11.s8I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkP8P11.s8I

/-- info: 'Rv64mc.Table.WalkP8P11.s5I' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Table.WalkP8P11.s5I

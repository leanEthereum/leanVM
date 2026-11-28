/-
  Rv64mc.Proof.Bus.BusBalT.Full

  **`verify_bus_balance` (index 48) is total** (`total'`, of `specTB`) from its callees' total contracts and two
  static-data facts alone: `total` with its two part hypotheses discharged, the framework and forms (`FwT`) by
  `fw_ok`, the side loop (`SideLoopT`) by `side_ok` with its block loop (`BLoopT`) by `bloop`.

  ## Main results

  * `total'`
-/

import Rv64mc.Proof.Bus.BusBalT.Fw
import Rv64mc.Proof.Bus.BusBalT.SideOk
import Rv64mc.Proof.Bus.BusBalT.SideB12

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **`verify_bus_balance` is total**: `specTB`, from its callees' total contracts, the static `eq_factors`' window
    (`hst`) and side 2's static weights' window (`hst2`). -/
theorem total' (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need needB needGB needGC needSa needSm needK needN needNs needF needT needFr needC needG needI needS needCc
      needEk needD needM needE needGp needFc needFe needFv nA nH nR nE nD nU nB nG nS nP nF : Nat}
    (hn : 1152 ≤ need) (hnB : 1152 + needB ≤ need) (hnGB : 1152 + needGB ≤ need) (hnGC : 1152 + needGC ≤ need)
    (hnSa : 1152 + needSa ≤ need) (hnSm : 1152 + needSm ≤ need) (hnK : 1152 + needK ≤ need)
    (hnN : 1152 + needN ≤ need) (hnNs : 1152 + needNs ≤ need) (hnF : 1152 + needF ≤ need)
    (hnT : 1152 + needT ≤ need) (hnFr : 1152 + needFr ≤ need) (hnC : 1152 + needC ≤ need)
    (hnG : 1152 + needG ≤ need) (hnI : 1152 + needI ≤ need) (hnS : 1152 + needS ≤ need)
    (hnCc : 1152 + needCc ≤ need) (hnEk : 1152 + needEk ≤ need) (hnD : 1152 + needD ≤ need)
    (hnM : 1152 + needM ≤ need) (hnE : 1152 + needE ≤ need) (hnGp : 1152 + needGp ≤ need)
    (hnFc : 1152 + needFc ≤ need) (hnFe : 1152 + needFe ≤ need) (hnFv : 1152 + needFv ≤ need)
    (hnA : 1152 + nA ≤ need) (hnH : 1152 + nH ≤ need) (hnR : 1152 + nR ≤ need) (hnEa : 1152 + nE ≤ need)
    (hnDa : 1152 + nD ≤ need) (hnU : 1152 + nU ≤ need) (hnPb : 1152 + nB ≤ need) (hnGe : 1152 + nG ≤ need)
    (hnCo : 1152 + Spec.Layout.Constant.need ≤ need) (hnAs : 1152 + nS ≤ need) (hnPw : 1152 + nP ≤ need)
    (hnFE : 1152 + nF ≤ need)
    (hbl : BusLayoutT.SpecT env p L.busLayout.idx needB)
    (hgb : BusGrindingBitsT.specT env p L.busGrindingBits.idx needGB)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needGC)
    (hsa : Transcript.SamplesT.specT env p L.samples.idx needSa)
    (hsm : Transcript.SampleT.specT env p L.sample.idx needSm)
    (hgk : GkrT.specT env p L.verifyGkrGrandProducts.idx needK)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needN)
    (hnss : Transcript.NextScalarsT.specT env p L.nextScalars.idx needNs)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needF)
    (htm : TryMapT.SpecT env p L.tryMapNeverShortCircuitCH2be087e3.idx needT)
    (hfr : ClaimsFromT.FromSpecT env p L.«from».idx needFr)
    (hcc : ColumnClaimT.ClaimSpecT env p L.closure0.idx needC)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize p
      L.rawVecColumnClaim_GrowOne.idx needG)
    (hix : Multilinear.IndexMleOwnT.specT env p L.indexMle.idx needI)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needS)
    (hst : inWindow L.d_c96_2ea9ab91.addr (24 * 4) = true ∧ L.d_c96_2ea9ab91.addr.toNat % 8 = 0)
    (hcat : Runtime.ConcatSliceET.SpecT env p L.concat.idx needCc)
    (hek : Multilinear.EqKernelT.specT env p L.eqKernel.idx needEk)
    (hdt : Multilinear.DotOwnT.specT env p L.dot.idx needD) (hem : Field.EMulT.specT env p L.mul.idx needM)
    (hev : Bytecode.EvaluateT.specT env p L.bytecode_Evaluate.idx needE)
    (hgp : Layout.GpowT.specT env p L.gpow.idx needGp) (hfc : FrameworkT.specT env p L.closure2.idx needFc)
    (hfe : Layout.FromElemFormT.SpecT env p L.form_AsSpecFromElem_FromElemGlobal.idx needFe)
    (hfv : Layout.FromElemVecFormFreshT.SpecT env p L.vecForm_AsSpecFromElem_FromElemGlobal.idx needFv)
    (hst2 : inWindow L.d_c16_4cbbd8ca.addr 16 = true ∧ L.d_c16_4cbbd8ca.addr.toNat % 8 = 0)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx nA) (hhe : Runtime.Aborts env p L.handleError.idx nH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx nR)
    (heq : Multilinear.EqAboveT.specT env p L.eqAbove.idx nE)
    (hda : HoldsT env p L.dot.idx nD (DotAnyPre env) (fun _ _ _ _ => True) (Stop := AbortStop))
    (hsum : SumChainAnyT env p L.sumChainIntoIterEIntoIterE.idx nU)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB)
    (hge : Runtime.GrowOneT.GrowOneSpecT env 8 16 p L.rawVecE_GrowOne.idx nG)
    (hcon : Layout.ConstantAlT.specT env p L.constant.idx)
    (hadd : Layout.AddScaledFreshT.SpecT env p L.addScaled.idx nS)
    (hpw : Multilinear.PaddingWeightOwnT.specT env p L.paddingWeight.idx nP)
    (hfev : Layout.FormEvaluateT.specT env p L.form_Evaluate.idx nF) :
    specTB env p i need :=
  total env p i L hp hL hn hnB hnGB hnGC hnSa hnSm hnK hnN hnNs hnF hnT hnFr hnC hnG hnI hnS hnCc hnEk hnD hnM hnE
    hbl hgb hgc hsa hsm hgk hns hnss hsf htm hfr hcc hgo hix hsc hst hcat hek hdt hem hev
    (fw_ok env p i L hp hL hn hnGp hnFc hnFe hnFv hgp hfc hfe hfv hst2)
    (side_ok env p i L hp hL hnA hnH hnR hnEa hnDa hnU hnPb hnGe hal hhe hrs heq hda hsum hpb hge
      (fun hstop hstk h16 hW hC k M1 t1 t2 t3 cnt htail R M h =>
        bloop env p i L hp hL hnCo hnAs hnPw hnM hnFE hnPb hnF hcon hadd hpw hem hfev hpb hsf hstop hstk h16 hW hC
          k M1 t1 t2 t3 cnt htail R M h))

end Rv64mc.Proof.Bus.BusBalT

/-- info: 'Rv64mc.Proof.Bus.BusBalT.total'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalT.total'

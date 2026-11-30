/-
  Rv64mc.Proof.Bus.BusBalW.Total

  `verify_bus_balance`'s (index 48) corrected functional total contract `FnTB` at the template, from its callees'
  contracts: `Pro.total` over the groups `Head.head_okFB` (14 to 266), `Mid.mid_okH` (266 to 477), the side loop
  (`side_okH` of `Side.shead_okH`, `Block.bloop_okH`, `Side.stail_okH`), `Tail.tail_okF` and `Tail.err_okF`.

  ## Main results

  * `totalF`
-/

import Rv64mc.Proof.Bus.BusBalW.Pro
import Rv64mc.Proof.Bus.BusBalW.Head.HeadFB
import Rv64mc.Proof.Bus.BusBalW.Mid.Mid
import Rv64mc.Proof.Bus.BusBalW.Side.V8
import Rv64mc.Proof.Bus.BusBalW.Side.TailC
import Rv64mc.Proof.Bus.BusBalW.Block.P10
import Rv64mc.Proof.Bus.BusBalW.Tail.Tail
import Rv64mc.Proof.Bus.BusBalW.Tail.Err

namespace Rv64mc.Proof.Bus.BusBalW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **`verify_bus_balance` computes `verifyBusBalanceRust`** (two-sided), from its callees' contracts. -/
theorem totalF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need nBl nGb nGc nSa nSm nGk nNs nNss nSf nTm nFr nCc nGoC nIm nS nC nK nD nM nE nG nF nFE nFV nA nH nR nEa
      nU nB nGoE nAs nP nFv : Nat}
    (h1 : 1152 + nBl ≤ need) (h2 : 1152 + nGb ≤ need) (h3 : 1152 + nGc ≤ need) (h4 : 1152 + nSa ≤ need)
    (h5 : 1152 + nSm ≤ need) (h6 : 1152 + nGk ≤ need) (h7 : 1152 + nNs ≤ need) (h8 : 1152 + nNss ≤ need)
    (h9 : 1152 + nSf ≤ need) (h10 : 1152 + nTm ≤ need) (h11 : 1152 + nFr ≤ need) (h12 : 1152 + nCc ≤ need)
    (h13 : 1152 + nGoC ≤ need) (h14 : 1152 + nIm ≤ need) (h15 : 1152 + nS ≤ need) (h16 : 1152 + nC ≤ need)
    (h17 : 1152 + nK ≤ need) (h18 : 1152 + nD ≤ need) (h19 : 1152 + nM ≤ need) (h20 : 1152 + nE ≤ need)
    (h21 : 1152 + nG ≤ need) (h22 : 1152 + nF ≤ need) (h23 : 1152 + nFE ≤ need) (h24 : 1152 + nFV ≤ need)
    (h25 : 1152 + nA ≤ need) (h26 : 1152 + nH ≤ need) (h27 : 1152 + nR ≤ need) (h28 : 1152 + nEa ≤ need)
    (h29 : 1152 + nU ≤ need) (h30 : 1152 + nB ≤ need) (h31 : 1152 + nGoE ≤ need) (h32 : 1152 + nAs ≤ need)
    (h33 : 1152 + nP ≤ need) (h34 : 1152 + nFv ≤ need) (h35 : 1152 + Spec.Layout.Constant.need ≤ need)
    (hbl : BusLayoutW.SpecF env p L.busLayout.idx nBl)
    (hgb : BusGrindingBitsT.specT env p L.busGrindingBits.idx nGb)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx nGc) (hgcP : GrindCheck.spec env p L.grindCheck.idx nGc)
    (hsa : Transcript.SamplesT.specT env p L.samples.idx nSa) (hsaP : Samples.spec env p L.samples.idx nSa)
    (hsm : Transcript.SampleT.specT env p L.sample.idx nSm) (hsmP : Sample.spec env p L.sample.idx nSm)
    (hgk : Head.GkrL env p L.verifyGkrGrandProducts.idx nGk)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx nNs) (hnsP : NextScalar.spec env p L.nextScalar.idx nNs)
    (hnss : Transcript.NextScalarsT.specT env p L.nextScalars.idx nNss)
    (hnssP : NextScalars.spec env p L.nextScalars.idx nNss)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx nSf)
    (htm : TryMapW.FnT env p L.tryMapNeverShortCircuitCH2be087e3.idx nTm)
    (hfr : ClaimsFromW.FnT env p L.«from».idx nFr)
    (hcc : ColumnClaimW.FnT env p L.closure0.idx nCc)
    (hgoC : Runtime.GrowOneT.GrowOneSpecT env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize p
      L.rawVecColumnClaim_GrowOne.idx nGoC)
    (hix : Multilinear.IndexMleOwnT.specT env p L.indexMle.idx nIm)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx nS)
    (hcat : Runtime.ConcatSliceEW.FnT env p L.concat.idx nC)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx nK)
    (hdt : Multilinear.DotLenT.specT env p L.dot.idx nD) (hem : Field.EMulT.specT env p L.mul.idx nM)
    (hev : Bytecode.EvaluateW.FnT env p L.bytecode_Evaluate.idx nE)
    (hgp : Layout.GpowT.specT env p L.gpow.idx nG) (hfc : FrameworkW.FnT env p L.closure2.idx nF)
    (hfe : Layout.FromElemFormT.SpecT env p L.form_AsSpecFromElem_FromElemGlobal.idx nFE)
    (hfv : Mid.FvL env p L.vecForm_AsSpecFromElem_FromElemGlobal.idx nFV)
    (hst : Mid.EqStatic env L)
    (hstW : inWindow L.d_c96_2ea9ab91.addr (24 * 4) = true ∧ L.d_c96_2ea9ab91.addr.toNat % 8 = 0)
    (hWS : Mid.WStatic env L)
    (hst2 : inWindow L.d_c16_4cbbd8ca.addr 16 = true ∧ L.d_c16_4cbbd8ca.addr.toNat % 8 = 0)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx nA) (hhe : Runtime.Aborts env p L.handleError.idx nH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx nR)
    (heq : Multilinear.EqAboveT.specT env p L.eqAbove.idx nEa)
    (hsum : Side.SumAnyFT env p L.sumChainIntoIterEIntoIterE.idx nU)
    (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx nB)
    (hgoE : Runtime.GrowOneT.GrowOneSpecT env 8 16 p L.rawVecE_GrowOne.idx nGoE)
    (hcon : Layout.ConstantAlT.specT env p L.constant.idx)
    (hadd : Layout.AddScaledFreshT.SpecT env p L.addScaled.idx nAs)
    (haddF : Layout.AddScaledF.SpecF env p L.addScaled.idx nAs)
    (hpw : Multilinear.PaddingWeightOwnT.specT env p L.paddingWeight.idx nP)
    (hfev : Layout.FormEvaluateWE.EvalF env p L.form_Evaluate.idx nFv) :
    FnTB env p i need :=
  total env p i L hp (by omega)
    (Head.head_okFB env p i L hp hL h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 hbl hgb hgc hgcP hsa hsaP hsm
      hsmP hgk hns hnsP hnss hnssP hsf htm hfr hcc hgoC hix)
    (Mid.mid_okH env p i L hp hL h7 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 hns hnsP hsc hcat hek hdt hem hev hgp
      hfc hfe hfv hst hstW hWS hst2)
    (side_okH (Side.shead_okH env p i L hp hL h25 h26 h27 h28 h18 hal hhe hrs heq hdt)
      (Side.stail_okH env p i L hp hL h29 h30 h31 hsum hpb hgoE)
      (Block.bloop_okH env p i L hp hL h35 h32 h33 h19 h34 h30 h9 hcon hadd haddF hpw hem hfev hpb hsf))
    (Tail.tail_okF env p i L hp (by omega)) (Tail.err_okF env p i L hp (by omega))

end Rv64mc.Proof.Bus.BusBalW

/-- info: 'Rv64mc.Proof.Bus.BusBalW.totalF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.totalF

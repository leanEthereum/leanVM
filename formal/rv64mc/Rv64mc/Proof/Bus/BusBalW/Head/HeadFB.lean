/-
  Rv64mc.Proof.Bus.BusBalW.Head.HeadFB

  The head of `verify_bus_balance`'s functional proof (instructions 14 to 266), `Joins.HeadFB`, over the template with
  the callees' contracts as hypotheses: the three bus layouts (`bl_okG`), the grind and the batched GKR (`gk_okG`,
  over `GkrL`), the count root's test and the scalars (`sc_okF`), the first two claims (`cl1_okF`), the third and
  fourth and the two `index_mle`s (`cl2_okF`), from `E14F` to `Mid.C2InvFB`.

  ## Main results

  * `head_okFB`
-/

import Rv64mc.Proof.Bus.BusBalW.Head.C2e
import Rv64mc.Proof.Bus.BusBalW.Head.Gk
import Rv64mc.Proof.Bus.BusBalW.Joins

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **The head of `verify_bus_balance` with values**: `HeadFB`, from the callees' contracts. -/
theorem head_okFB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need nBl nGb nGc nSa nSm nGk nNs nNss nSf nTm nFr nCc nGo nIm : Nat} (h1 : 1152 + nBl ≤ need)
    (h2 : 1152 + nGb ≤ need) (h3 : 1152 + nGc ≤ need) (h4 : 1152 + nSa ≤ need) (h5 : 1152 + nSm ≤ need)
    (h6 : 1152 + nGk ≤ need) (h7 : 1152 + nNs ≤ need) (h8 : 1152 + nNss ≤ need) (h9 : 1152 + nSf ≤ need)
    (h10 : 1152 + nTm ≤ need) (h11 : 1152 + nFr ≤ need) (h12 : 1152 + nCc ≤ need) (h13 : 1152 + nGo ≤ need)
    (h14 : 1152 + nIm ≤ need)
    (hbl : BusLayoutW.SpecF env p L.busLayout.idx nBl)
    (hgb : BusGrindingBitsT.specT env p L.busGrindingBits.idx nGb)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx nGc) (hgcP : GrindCheck.spec env p L.grindCheck.idx nGc)
    (hsa : Transcript.SamplesT.specT env p L.samples.idx nSa) (hsaP : Samples.spec env p L.samples.idx nSa)
    (hsm : Transcript.SampleT.specT env p L.sample.idx nSm) (hsmP : Sample.spec env p L.sample.idx nSm)
    (hgk : GkrL env p L.verifyGkrGrandProducts.idx nGk)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx nNs) (hnsP : NextScalar.spec env p L.nextScalar.idx nNs)
    (hnss : Transcript.NextScalarsT.specT env p L.nextScalars.idx nNss)
    (hnssP : NextScalars.spec env p L.nextScalars.idx nNss)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx nSf)
    (htm : TryMapW.FnT env p L.tryMapNeverShortCircuitCH2be087e3.idx nTm)
    (hfr : ClaimsFromW.FnT env p L.«from».idx nFr)
    (hcc : ColumnClaimW.FnT env p L.closure0.idx nCc)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize p
      L.rawVecColumnClaim_GrowOne.idx nGo)
    (hix : Multilinear.IndexMleOwnT.specT env p L.indexMle.idx nIm) :
    HeadFB env p i need := by
  intro a Q ret top rest regs m hcm hnext
  exact bl_okG env a p i L hp hL h1 hbl hcm
    (gk_okG env a p i L hp hL h2 h3 h4 h5 h6 hgb hgc hgcP hsa hsaP hsm hsmP hgk hcm
      (sc_okF env a p i L hp hL h7 h8 h9 hns hnsP hnss hnssP hsf hcm
        (cl1_okF env a p i L hp hL h10 h11 htm hfr hcm
          (cl2_okF env a p i L hp hL h12 h13 h14 hcc hgo hix hcm hnext))))

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.head_okFB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.head_okFB

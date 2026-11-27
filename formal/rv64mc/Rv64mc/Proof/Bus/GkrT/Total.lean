/-
  Rv64mc.Proof.Bus.GkrT.Total

  **`verify_gkr_grand_products` (index 152) is total** (`total`): the prologue's thirteen saved registers, then from
  `EInv` the entry (`ent_ok`: the depth `0`'s `Ok`, an error, or the layer loop's head), the layer loop (`lp_loop`)
  and the epilogue (`fin_ok`), each part from its callees' total contracts through the sealed wrappers of the parts.

  ## Main results

  * `total`
-/

import Rv64mc.Proof.Bus.GkrT.Tail

namespace Rv64mc.Proof.Bus.GkrT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

/-- **`verify_gkr_grand_products` is total**: `specT`, from its callees' total contracts. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need needG needS needP needF needC needN needA needH needR needM needB needS' needE needK needT needU : Nat}
    (hnG : 416 + needG ≤ need) (hnS : 416 + needS ≤ need) (hnP : 416 + needP ≤ need) (hnF : 416 + needF ≤ need)
    (hnC : 416 + needC ≤ need) (hnN : 416 + needN ≤ need) (hnA : 416 + needA ≤ need) (hnH : 416 + needH ≤ need)
    (hnR : 416 + needR ≤ need) (hnM : 416 + needM ≤ need) (hnB : 416 + needB ≤ need) (hnS' : 416 + needS' ≤ need)
    (hnE : 416 + needE ≤ need) (hnK : 416 + needK ≤ need) (hnT : 416 + needT ≤ need) (hnU : 416 + needU ≤ need)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    (hfi : Runtime.FromIterOptT.FromIterSpecT env p L.fromIter.idx needF)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needC)
    (hss : ShuntScalarsT.specT env p L.genericShuntMapRangeUsizH358d5da0_AsIterator_Next.idx needN)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hem : Field.EMulT.specT env p L.mul.idx needM)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hsm : Transcript.SamplesT.specT env p L.samples.idx needS')
    (hse : Multilinear.ShuntEvalT.specT env p L.genericShuntMapIterVecEVH6bb279b2_AsIterator_Next.idx needE)
    (hcc : Runtime.ConcatVecET.SpecT env p L.concat.idx needK)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needT)
    (hpn : Runtime.Aborts env p L.panicNounwindFmt.idx needU) :
    specT env p i need := by
  rv_autoT hp stop [28] with [hL, (by omega : env.stackLimit.toNat + 416 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
    hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩, hpre_23, hpre_24⟩
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24
  have hfin := fin_ok env p i L hp hk hpre_3 (by omega) hpre_25 hpre_26 hpre_2
  refine ent_ok env p i L hp hL hnT hnA hnB hnU hns hal hgb hpn hstop hpre_3 hpre_25 hpre_26 hC hfin
    (fun R M h => lp_loop env p i L hp hL hnG hnS hnP hnF hnC hnN hnA hnH hnR hnM hnB hnS' hnE hnK hgc hsa hpe hfi
      hsc hss hal hhe hrs hem hgb hsm hse hcc hstop hpre_3 hpre_25 hpre_26 hC hfin _ R M ⟨_, rfl, h⟩) _ _
    ⟨rfl, rfl, rfl, rfl, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2

end Rv64mc.Proof.Bus.GkrT

/-- info: 'Rv64mc.Proof.Bus.GkrT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrT.total

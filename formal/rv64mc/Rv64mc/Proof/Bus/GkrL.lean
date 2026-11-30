/-
  Rv64mc.Proof.Bus.GkrL

  **`verify_gkr_grand_products` (index 152) with the returned point's buffer live** (`total`, `Head.GkrL`): when
  the mirror returns a nonempty point, `GkrW.total`'s run, its `Post`'s `FreshVecE` of the point giving `LivePt`
  (`livePt_of_post`, the capacity being at least the positive length); when it returns an empty point, the depth is
  `0` (`depth_zero`) and the entry's run to the `Ok` is re-run with `LivePt` carried (`entL`, `okrL`, `finL`): the
  point is `Vec::new()`, its dangling pointer `8` below `NEXT` (at least `0x10000000`, `Windows.next_ge`).

  ## Main results

  * `total`
-/

import Rv64mc.Proof.Bus.GkrW
import Rv64mc.Proof.Bus.GkrL.Entry

namespace Rv64mc.Proof.Bus.GkrL

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.GkrW
open Rv64mc.Proof.Bus.GkrT (Ctx)
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

/-- **`verify_gkr_grand_products` against the mirror, the point's buffer live**: `Head.GkrL`, from the callees'
    contracts `GkrW.total` takes. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need needG needS needP needF needC needN needA needH needR needM needB needS' needE needK needT needU : Nat}
    (hnG : 416 + needG ≤ need) (hnS : 416 + needS ≤ need) (hnP : 416 + needP ≤ need) (hnF : 416 + needF ≤ need)
    (hnC : 416 + needC ≤ need) (hnN : 416 + needN ≤ need) (hnA : 416 + needA ≤ need) (hnH : 416 + needH ≤ need)
    (hnR : 416 + needR ≤ need) (hnM : 416 + needM ≤ need) (hnB : 416 + needB ≤ need) (hnS' : 416 + needS' ≤ need)
    (hnE : 416 + needE ≤ need) (hnK : 416 + needK ≤ need) (hnT : 416 + needT ≤ need) (hnU : 416 + needU ≤ need)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hgcP : GrindCheck.spec env p L.grindCheck.idx needG)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS) (hsaP : Sample.spec env p L.sample.idx needS)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needP)
    (hfi : Runtime.FromIterOptE.FnT env p L.fromIter.idx needF)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needC)
    (hss : ShuntScalarsW.FnT env p L.genericShuntMapRangeUsizH358d5da0_AsIterator_Next.idx needN)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Runtime.Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hem : Field.EMulT.specT env p L.mul.idx needM)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgbP : GrindingBits.spec env p L.grindingBits.idx needB)
    (hsm : Transcript.SamplesT.specT env p L.samples.idx needS') (hsmP : Samples.spec env p L.samples.idx needS')
    (hse : Multilinear.ShuntEvalW.FnT env p L.genericShuntMapIterVecEVH6bb279b2_AsIterator_Next.idx needE)
    (hcc : Runtime.ConcatVecEW.FnT env p L.concat.idx needK)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needT)
    (hnsP : NextScalar.spec env p L.nextScalar.idx needT)
    (hpn : Runtime.Aborts env p L.panicNounwindFmt.idx needU) :
    BusBalW.Head.GkrL env p i need := by
  intro t
  rv_autoT hp stop [28] with [hL, (by omega : env.stackLimit.toNat + 416 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
    hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩, hpre_23, hpre_24⟩
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24
  have hS : Spec.Bus.VerifyGkr.Pre env t regs m :=
    ⟨hpre_25, ⟨hpre_26, hpre_27⟩, ⟨hpre_28, hpre_29⟩, hpre_30, hpre_31, hpre_32⟩
  have hE : Ent env t top regs m := ⟨hS, hpre_2⟩
  clear hpre_26 hpre_27 hpre_28 hpre_29 hpre_30 hpre_31 hpre_32
  by_cases hz : ∃ c vs t', G t regs = some ((c, [], vs), t')
  · obtain ⟨c, vs, t', hG⟩ := hz
    have hd : regs .x11 = 0#64 := BitVec.eq_of_toNat_eq (depth_zero hG)
    have hfin := finL env p i L hp hk hpre_3 (by omega) hpre_33 hpre_34 hpre_2
    refine entL env p i L hp hL hnT hnA hnB hnU hns hnsP hal hgb hpn hstop hpre_3 hpre_33 hpre_34 hC hS hpre_2 hfin hd
      (by rw [hG]; exact Option.some_ne_none _) _ _
      ⟨⟨rfl, rfl, rfl, rfl, ?B⟩, trK hE (by omega) ?B hpre_25 rfl fun b hb => ?K, rfl⟩
    case B =>
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      iterate 3 · rv_closeT
      · simp only [Runtime.SavedT.Saved]
        simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
      · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
      · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
      · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
    case K =>
      repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
  · have hfin := fin_okF (ret := ret) env p i L hp (fun r' m' h => hk r' m' ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2,
      livePt_of_post h.1.2.2.2.2 fun c pt vs t' hG hp' => hz ⟨c, vs, t', hp' ▸ hG⟩⟩, h.2⟩) hpre_3 (by omega)
      hpre_33 hpre_34 hpre_2
    refine ent_okF env p i L hp hL hnT hnA hnB hnU hns hnsP hal hgb hpn hstop hpre_3 hpre_33 hpre_34 hC hS hpre_2 hfin
      (fun R M h h' => lp_loopF env p i L hp hL hnG hnS hnP hnF hnC hnN hnA hnH hnR hnM hnB hnS' hnE hnK hgc hgcP hsa
        hsaP hpe hfi hsc hss hal hhe hrs hem hgb hgbP hsm hsmP hse hcc hstop hpre_3 hpre_33 hpre_34 hC hE hfin _ R M
        ⟨_, rfl, h, h'⟩) _ _
      ⟨⟨rfl, rfl, rfl, rfl, ?B⟩, trK hE (by omega) ?B hpre_25 rfl fun b hb => ?K, rfl⟩
    case B =>
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      iterate 3 · rv_closeT
      · simp only [Runtime.SavedT.Saved]
        simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
      · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
      · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
      · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
    case K =>
      repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]

end Rv64mc.Proof.Bus.GkrL

/-- info: 'Rv64mc.Proof.Bus.GkrL.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrL.total

/-
  Rv64mc.Proof.Keccak.VerifyLayerT

  `verifier::keccak::verify_layer(transcript, shape, step, claim) -> Result<Claim, VerifierError>` is total
  (`specT`, in `VerifyLayerT.Base`): from the transcript (`a1`) `TranscriptAtT` and owned with its proof, the
  `88`-byte result (`a0`) in a window, aligned, owned, apart from both, and the claim (`a5`) `ClaimT` (its vectors
  `mu`, `point`, `weights` each `VecT`), owned, apart from the transcript and the result, it returns with the
  transcript `TranscriptAtT` and owned again, its proof's address kept, and, unless the result holds `Err` (the
  niche `-1`), the result `ClaimT`, writing at most the result, the sponge and the stream offset besides what it
  allocates, or ends the run with `a0 = 2`. Safety only: the functional claim needs its callees' functional
  contracts.

  The parts are in `VerifyLayerT.Head` (the return, the product's `next_scalars`), `VerifyLayerT.Iota` (the checked
  product sum and the loop over the segments, by `Total.loop` on the segments left), `PartsB` (the grind to the
  first `sumcheck`), `PartsC` (the second `sumcheck` to the layer check) and `PartsD` (the second grind to the
  final stores); `total` composes them after the prologue.

  ## Main results

  * `total`
-/

import Rv64mc.Proof.Keccak.VerifyLayerT.Iota
import Rv64mc.Proof.Keccak.VerifyLayerT.PartsB
import Rv64mc.Proof.Keccak.VerifyLayerT.PartsC
import Rv64mc.Proof.Keccak.VerifyLayerT.PartsD

namespace Rv64mc.Proof.Keccak.VerifyLayerT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

set_option rv_sym.heap true in
/-- **`keccak::verify_layer` is total**: the prologue, then the parts. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needR needF needK needP needRb needM needEs needB needG needS needI needPe needFo needC
      needZ needT needFi needL : Nat}
    (hnN : 720 + needN ≤ need) (hnR : 720 + needR ≤ need) (hnK : 720 + needK ≤ need) (hnF : 720 + needF ≤ need)
    (hnP : 720 + needP ≤ need) (hnRb : 720 + needRb ≤ need) (hnM : 720 + needM ≤ need)
    (hnEs : 720 + needEs ≤ need) (hnB : 720 + needB ≤ need) (hnG : 720 + needG ≤ need) (hnS : 720 + needS ≤ need)
    (hnI : 720 + needI ≤ need) (hnPe : 720 + needPe ≤ need) (hnFo : 720 + needFo ≤ need)
    (hnC : 720 + needC ≤ need) (hnZ : 720 + needZ ≤ need) (hnT : 720 + needT ≤ need) (hnFi : 720 + needFi ≤ need)
    (hnL : 720 + needL ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hsr : Field.ESumRangeT.SumSafeT env p L.sumMapRangeUsizeVerifyLayerClosure0.idx needR)
    (hek : Multilinear.EqKernelT.specT env p L.eqKernel.idx needK)
    (hsf : Aborts env p L.sliceIndexFail.idx needF) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hrs : Field.ESumRcBitsT.SumSafeT env p L.sumMapFilterRangeUsizeVeHdfe1ff21.idx needRb)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hes : Field.ESumCopiedSafeT.SafeT env p L.sumCopiedIterE.idx needEs)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS)
    (hiw : InstanceWeightsT.specT env p L.instanceWeights.idx needI)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needPe)
    (hfo : Runtime.FromIterOptT.FromIterSpecT env p L.asSpecFromIterNestedOptiH0c7a0891_FromIter.idx needFo)
    (hsc : Transcript.SumcheckT.specT env p L.sumcheck.idx needC)
    (hsl : Field.ESumLaneT.SumSafeT env p L.sumMapZipChunksEIterEVerifyLayerClosure3.idx needZ)
    (htf : Keccak.TryFromFnT.SpecT env p L.tryFromFnNeverShortCircuHc949fc7d.idx needT)
    (hfi : Runtime.FromIterET.SpecT env p L.asSpecFromIterNestedEMapH4a41f075_FromIter.idx needFi)
    (hlt : Keccak.LinearTransposeT.SpecT env p L.linearTransposeE.idx needL)
    (hd : RcTab env L)
    (hst : inWindow (L.d_c264_44b8aa4d.hi + L.d_c264_44b8aa4d.lo) (24 * 11) = true ∧
      (L.d_c264_44b8aa4d.hi + L.d_c264_44b8aa4d.lo).toNat % 8 = 0) :
    specT env p i need := by
  rv_autoT hp stop [40] with [hL, (by omega : env.stackLimit.toNat + 720 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
    hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩, hpre_23, hpre_24,
    ⟨hpre_25, hpre_26, ⟨hpre_27, ⟨hpre_28, hpre_29, hpre_30, hpre_31⟩, hpre_32⟩,
      ⟨hpre_33, ⟨hpre_34, hpre_35, hpre_36, hpre_37⟩, hpre_38⟩,
      ⟨hpre_39, ⟨hpre_40, hpre_41, hpre_42, hpre_43⟩, hpre_44⟩⟩,
    ⟨hpre_45, hpre_46⟩, hpre_47, hpre_48⟩
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25 hpre_26 hpre_27 hpre_28 hpre_29 hpre_30 hpre_31 hpre_32 hpre_33
    hpre_34 hpre_35 hpre_36 hpre_37 hpre_38 hpre_39 hpre_40 hpre_41 hpre_42 hpre_43 hpre_44 hpre_45 hpre_46 hpre_47
    hpre_48
  have hn : 720 ≤ need := by omega
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hret := ret_ok env p i L hp hk hpre_3 hn hpre_49 hpre_50 hpre_2
  have hD := partsD env p i L hp hL hnB hnG hnS hnT hnFi hnP hnM hnL hgb hgc hsa htf hfi hpb hmul hlt hstop hpre_3
    hpre_49 hpre_50 hC hret
  have hCc := partsC env p i L hp hL hnC hnN hnK hnZ hnM hnP hsc hns hek hsl hmul hpb hst hstop hpre_3 hpre_49
    hpre_50 hC hret hD
  have hBb := partsB env p i L hp hL hnB hnG hnS hnI hnEs hnPe hnFo hnC hgb hgc hsa hiw hes hpe hfo hsc hstop hpre_3
    hpre_49 hpre_50 hC hret hCc
  have he548 := e548 env p i L hp hlim hpre_49 hpre_50 hC hret
  have h260 := p260 env p i L hp hlim hpre_49 hpre_50 hC (p264 env p i L hp hlim hpre_49 hpre_50 hC
    (p266 env p i L hp hL hnEs hes hpre_3 hpre_49 hpre_50 hC (p274 env p i L hp hL hnM hmul hpre_3 hpre_49 hpre_50 hC
      (p286 env p i L hp hlim hpre_49 hpre_50 hC he548 (p294 env p i L hp hlim hpre_49 hpre_50 hC he548 hBb)))))
  have hlp := loop env p i L hp hL hnP hnRb hnM hpb hrs hd hmul hstop hpre_3 hpre_49 hpre_50 hC h260
  have h112 := p112 env p i L hp hlim hpre_49 hpre_50 hC
    (p174 env p i L hp hlim hpre_49 hpre_50 fun R M h => hlp _ R M h) h260
  have h68 := p68 env p i L hp hL hnR hsr hstop hpre_3 hpre_49 hpre_50 hC
    (p86 env p i L hp hL hnF hsf hstop hpre_3 hpre_49 hpre_50 hC
      (p98 env p i L hp hL hnK hek hstop hpre_3 hpre_49 hpre_50 hC h112))
  have h40 := p40 env p i L hp hL hnN hns hstop hpre_3 hpre_49 hpre_50 hC (e148 env p i L hp hlim hpre_50 hC hret)
    (p58 env p i L hp hlim hpre_49 hpre_50 hC h68 hBb)
  refine h40 _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  iterate 11 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2

end Rv64mc.Proof.Keccak.VerifyLayerT

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerT.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerT.total

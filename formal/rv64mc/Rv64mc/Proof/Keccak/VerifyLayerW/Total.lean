/-
  Rv64mc.Proof.Keccak.VerifyLayerW.Total

  `verifier::keccak::verify_layer` computes `Model.verifyLayerRust` (`totalP`): the functional total contract `FnTP`,
  `Check.FnTS` (the safety and first contracts' preconditions, the step below `2^63`) with the claim's point not
  empty and its weights `1600` long, `verify_keccak`'s claims' shape (`Model.KeccakSized`). The parts compose as in
  `VerifyLayerT.total`, each with values: `Head` (the product), `Iota` and `Loop` (the segments and `iota`), `Check`
  (the product check), `PartsB1`, `PartsB2` (to the second `sumcheck`), `PartsC1` to `PartsC4` (to the second
  grind), `PartsD` (to the result), every `Err` where the run fails.

  ## Main definitions

  * `FnTP`, `specWP`

  ## Main results

  * `totalP`, `ofTP`
-/

import Rv64mc.Proof.Keccak.VerifyLayerW.PartsC4
import Rv64mc.Proof.Keccak.VerifyLayerW.PartsD3

namespace Rv64mc.Proof.Keccak.VerifyLayerW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyLayerT
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

/-- **The corrected functional total contract of `verify_layer`**: `FnTS`'s, the claim's point not empty and its
    weights `1600` long. -/
def FnTP (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t c, HoldsT env p i need
    (fun regs m => (PreF env t c regs m ∧ (regs .x14).toNat < 2 ^ 63) ∧ c.point ≠ [] ∧ c.weights.length = 1600)
    (PostF env t c) Out AbortStop

/-- **The windowed partial contract** under `FnTP`'s precondition: `VerifyLayer.Post`. -/
def specWP (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ t c, HoldsW env p i need
    (fun regs m => (PreF env t c regs m ∧ (regs .x14).toNat < 2 ^ 63) ∧ c.point ≠ [] ∧ c.weights.length = 1600)
    (Spec.Keccak.VerifyLayer.Post env t c) Out

theorem ofTP {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnTP env p i need) : specWP env p i need :=
  fun t c => ((h t c).holds_abort_code).mono (fun _ _ h => h) (fun _ _ _ _ _ h => ⟨h.1.2, h.2⟩)
    (fun _ _ _ _ h => h)

set_option rv_sym.heap true in
/-- **`keccak::verify_layer` computes `Model.verifyLayerRust`** under `FnTP`'s precondition: the prologue, then the
    parts with values. -/
theorem totalP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needN needR needK needF needP needRb needM needEs needB needG needS needI needPe needFo needC
      needZ needT needFi needL : Nat}
    (hnN : 720 + needN ≤ need) (hnR : 720 + needR ≤ need) (hnK : 720 + needK ≤ need) (hnF : 720 + needF ≤ need)
    (hnP : 720 + needP ≤ need) (hnRb : 720 + needRb ≤ need) (hnM : 720 + needM ≤ need)
    (hnEs : 720 + needEs ≤ need) (hnB : 720 + needB ≤ need) (hnG : 720 + needG ≤ need) (hnS : 720 + needS ≤ need)
    (hnI : 720 + needI ≤ need) (hnPe : 720 + needPe ≤ need) (hnFo : 720 + needFo ≤ need)
    (hnC : 720 + needC ≤ need) (hnZ : 720 + needZ ≤ need) (hnT : 720 + needT ≤ need)
    (hnFi : 720 + needFi ≤ need) (hnL : 720 + needL ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hnsP : NextScalars.spec env p L.nextScalars.idx needN)
    (hsr : Field.ESumRangeW.SumFnT env p L.sumMapRangeUsizeVerifyLayerClosure0.idx needR)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needK)
    (hsf : Aborts env p L.sliceIndexFail.idx needF) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hrs : Field.ESumRcBitsW.SumFnT env p L.sumMapFilterRangeUsizeVeHdfe1ff21.idx needRb)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hes : Field.ESumCopiedSafeT.SafeT env p L.sumCopiedIterE.idx needEs)
    (hesP : Spec.Field.ESumCopied.spec env p L.sumCopiedIterE.idx needEs)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgc : Transcript.SumcheckRoundPolyW.GcF env p L.grindCheck.idx needG)
    (hsa : Transcript.SumcheckW.SmF env p L.sample.idx needS)
    (hiw : InstanceWeightsW.FnT env p L.instanceWeights.idx needI)
    (hpe : Multilinear.PolyEvalOwnT.specT env p L.polyEval.idx needPe)
    (hfo : Runtime.FromIterOptW.FnT env p L.asSpecFromIterNestedOptiH0c7a0891_FromIter.idx needFo)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needC)
    (hsl : Field.ESumLaneW.SumFnT env p L.sumMapZipChunksEIterEVerifyLayerClosure3.idx needZ)
    (htf : TryFromFnW.FnT env p L.tryFromFnNeverShortCircuHc949fc7d.idx needT)
    (hfi : Runtime.FromIterEW.FnT env p L.asSpecFromIterNestedEMapH4a41f075_FromIter.idx needFi)
    (hlt : LinearTransposeT.SpecT env p L.linearTransposeE.idx needL)
    (hd : RcTab env L)
    (hst : inWindow (L.d_c264_44b8aa4d.hi + L.d_c264_44b8aa4d.lo) (24 * 11) = true ∧
      (L.d_c264_44b8aa4d.hi + L.d_c264_44b8aa4d.lo).toNat % 8 = 0) (hzS : StaticNones env L) :
    FnTP env p i need := by
  intro t c
  rv_autoT hp stop [40] with [hL, (by omega : env.stackLimit.toNat + 720 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
    hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩, hpre_23, hpre_24,
    ⟨hpre_25, hpre_26, ⟨hpre_27, ⟨hpre_28, hpre_29, hpre_30, hpre_31⟩, hpre_32⟩,
      ⟨hpre_33, ⟨hpre_34, hpre_35, hpre_36, hpre_37⟩, hpre_38⟩,
      ⟨hpre_39, ⟨hpre_40, hpre_41, hpre_42, hpre_43⟩, hpre_44⟩⟩,
    ⟨hpre_45, hpre_46⟩, hpre_47, hpre_48⟩
  have hCA : ClaimAt env m (regs .x15) c := ⟨hpre_57, hpre_58, hpre_59, hpre_60⟩
  have hS : top.toNat ≤ (regs .x10).toNat := hpre_2 ▸ hpre_52
  have hT : top.toNat ≤ (regs .x11).toNat := hpre_2 ▸ hpre_50
  have hTt := hpre_49
  have hne := hpre_66
  have hwl := hpre_67
  have hstep := hpre_65
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18 hpre_19
    hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25 hpre_26 hpre_27 hpre_28 hpre_29 hpre_30 hpre_31 hpre_32 hpre_33
    hpre_34 hpre_35 hpre_36 hpre_37 hpre_38 hpre_39 hpre_40 hpre_41 hpre_42 hpre_43 hpre_44 hpre_45 hpre_46 hpre_47
    hpre_48 hpre_49 hpre_50 hpre_51 hpre_52 hpre_53 hpre_54 hpre_55 hpre_56 hpre_57 hpre_58 hpre_59 hpre_60 hpre_61
    hpre_62 hpre_63 hpre_64 hpre_65 hpre_66 hpre_67
  have hn : 720 ≤ need := by omega
  have hlim : env.stackLimit.toNat + 720 ≤ top.toNat := by omega
  have hret := ret_okW env p i L hp hk hpre_3 hn hpre_68 hpre_69 hpre_2
  have hD := partsDW env p i L hp hL hnB hnG hnS hnT hnFi hnP hnM hnL hgb hgc hsa htf hfi hpb hmul hlt hstop hpre_3
    hpre_68 hpre_69 hC hS hT hne hret
  have hCc := partsCW env p i L hp hL hnC hnN hnK hnZ hnM hnP hsc hns hnsP hek hsl hmul hpb hst hzS hstop hpre_3
    hpre_68 hpre_69 hC hCA hS hT hwl hret hD
  have hBb := partsBW env p i L hp hL hnB hnG hnS hnI hnEs hnPe hnFo hnC hgb hgc hsa hiw hes hesP hpe hfo hsc hstop
    hpre_3 hpre_68 hpre_69 hC hCA hS hT hne hret hCc
  have he548 := e548W env p i L hp hlim hpre_68 hpre_69 hC hret
  have h260 := p260W env p i L hp hlim hpre_68 hpre_69 hC (p264W env p i L hp hlim hpre_68 hpre_69 hC
    (p266W env p i L hp hL hnEs hes hesP hpre_3 hpre_68 hpre_69 hC hCA hS hT
      (p274W env p i L hp hL hnM hmul hpre_3 hpre_68 hpre_69 hC hT
        (p286W env p i L hp hlim hpre_68 hpre_69 hC hCA hS hT he548
          (p294W env p i L hp hlim hpre_68 hpre_69 hC hCA hS hT he548 hBb)))))
  have hlp := loopW env p i L hp hL hnP hnRb hnM hpb hrs hd hmul hstop hpre_3 hpre_68 hpre_69 hC hCA hS hT hstep h260
  have h112 := p112W env p i L hp hlim hpre_68 hpre_69 hC hT
    (p174W env p i L hp hlim hpre_68 hpre_69 fun R M h => hlp _ R M ⟨h.1, 0, h.2⟩) h260
  have h68 := p68W env p i L hp hL hnR hsr hstop hpre_3 hpre_68 hpre_69 hC hCA hS hT
    (p86W env p i L hp hL hnF hsf hstop hpre_3 hpre_68 hpre_69 hC hT
      (p98W env p i L hp hL hnK hek hstop hpre_3 hpre_68 hpre_69 hC hCA hS hT h112))
  have h40 := p40W env p i L hp hL hnN hns hnsP hstop hpre_3 hpre_68 hpre_69 hC ⟨hT, hC.tO.1.2⟩
    (e148W env p i L hp hlim hpre_69 hC hret) (p58W env p i L hp hlim hpre_68 hpre_69 hC hT h68 hBb)
  refine h40 _ _ ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  iterate 11 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
  · have hF : FK env top (fun _ => False) m (((((((((((((m.setMem (top + 18446744073709551608#64) ret).setMem
        (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem
        (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64) (regs .x19)).setMem
        (top + 18446744073709551568#64) (regs .x20)).setMem (top + 18446744073709551560#64) (regs .x21)).setMem
        (top + 18446744073709551552#64) (regs .x22)).setMem (top + 18446744073709551544#64) (regs .x23)).setMem
        (top + 18446744073709551536#64) (regs .x24)).setMem (top + 18446744073709551528#64) (regs .x25)).setMem
        (top + 18446744073709551520#64) (regs .x26)).setMem (top + 18446744073709551512#64) (regs .x27)) := by
      refine FK.store (FK.store (FK.store (FK.store (FK.store (FK.store (FK.store (FK.store (FK.store (FK.store
        (FK.store (FK.store (FK.store FK.refl ?_ hlim hpre_5 ?_) ?_ hlim hpre_5 ?_) ?_ hlim hpre_5 ?_) ?_ hlim hpre_5
        ?_) ?_ hlim hpre_5 ?_) ?_ hlim hpre_5 ?_) ?_ hlim hpre_5 ?_) ?_ hlim hpre_5 ?_) ?_ hlim hpre_5 ?_) ?_ hlim
        hpre_5 ?_) ?_ hlim hpre_5 ?_) ?_ hlim hpre_5 ?_) ?_ hlim hpre_5 ?_
      all_goals decide
    exact tr_keep hTt hC.tO.1.2 hT (proofSafe_of_owned hC.tO) (by rw [hF.1])
      fun b hb => hF.2 b (hb.elim .inl fun h => .inr (.inl h))

end Rv64mc.Proof.Keccak.VerifyLayerW

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.ofTP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.ofTP

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerW.totalP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerW.totalP

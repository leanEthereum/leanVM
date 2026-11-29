/-
  Rv64mc.Proof.Keccak.VerifyLayerB

  `verifier::keccak::verify_layer(transcript, shape, step, claim)` never aborts (`specB`): from `PreB`
  (`VerifyLayerT.PreT`, no ground challenge waiting, the stream `Placed`, `8 < depth ≤ 12` so the claim spans two
  segments, `step < depth`, `4 ≤ log_steps`, the claim of the shape `ClaimOk` with its point of `log_steps - 3`
  elements, `Fits` of `vlBudget`) it returns with `PostB` (`VerifyLayerT.PostT`; unless `Err`, the result of the shape
  `ClaimOk` with the same point length, and no ground challenge waiting), writing at most `VerifyLayerT.Out` besides
  what it allocates. The facts are what the code's slice and bounds checks and its callees' no-abort contracts read,
  and what the next layer and `keccak::open` read of the result.

  `totalB` composes the parts after the prologue: `headB` (`VerifyLayerB.Iota`, the product and the checked branch),
  `partsBB` (the grind to the first `sumcheck`), `partsCB` (the second `sumcheck` to the layer check), `partsDB` (the
  second grind to the return) and `ret_okB`. `preB_lower` and `within` give its heap use.

  ## Main definitions

  * `PreB`, `specB`

  ## Main results

  * `totalB`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Keccak.VerifyLayerB.Iota
import Rv64mc.Proof.Keccak.VerifyLayerB.PartsB
import Rv64mc.Proof.Keccak.VerifyLayerB.PartsC
import Rv64mc.Proof.Keccak.VerifyLayerB.PartsD

namespace Rv64mc.Proof.Keccak.VerifyLayerB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (StreamPlaced)
open Rv64mc.Proof.Keccak.VerifyLayerT (Ctx PostT Out)
open Rv64mc.Gen.Verifier.Keccak.VerifyLayer (Link tmpl)

/-- **The precondition with no abort**: `VerifyLayerT.PreT`, no ground challenge waiting, the stream `Placed`,
    `8 < depth ≤ 12` (`a3`), `step < depth` (`a4`), `4 ≤ log_steps` (`a2`), the claim (`a5`) of the shape `ClaimOk`
    with its point of `log_steps - 3` elements, `Fits` of `vlBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  VerifyLayerT.PreT env regs m ∧ m.getMem (regs .x11) = 0#64 ∧ StreamPlaced env m (regs .x11) ∧
    8 < (regs .x13).toNat ∧ (regs .x13).toNat ≤ 12 ∧ (regs .x14).toNat < (regs .x13).toNat ∧
    4 ≤ (regs .x12).toNat ∧ ClaimOk m (regs .x15) ((regs .x12).toNat - 3) ∧ Fits env vlBudget regs m

/-- **`keccak::verify_layer` with no abort**: `PreB` to `PostB`, writing at most `VerifyLayerT.Out` besides what it
    allocates. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) Out

set_option rv_sym.heap true in
/-- **`keccak::verify_layer` never aborts** under `PreB`: the prologue, then the parts. -/
theorem totalB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need needN needR needF needK needP needRb needM needEs needB needG needS needI needPe needFo needC
      needZ needT needFi needL : Nat}
    (hnN : 720 + needN ≤ need) (hnR : 720 + needR ≤ need) (hnK : 720 + needK ≤ need) (hnF : 720 + needF ≤ need)
    (hnP : 720 + needP ≤ need) (hnRb : 720 + needRb ≤ need) (hnM : 720 + needM ≤ need)
    (hnEs : 720 + needEs ≤ need) (hnB : 720 + needB ≤ need) (hnG : 720 + needG ≤ need) (hnS : 720 + needS ≤ need)
    (hnI : 720 + needI ≤ need) (hnPe : 720 + needPe ≤ need) (hnFo : 720 + needFo ≤ need)
    (hnC : 720 + needC ≤ need) (hnZ : 720 + needZ ≤ need) (hnT : 720 + needT ≤ need) (hnFi : 720 + needFi ≤ need)
    (hnL : 720 + needL ≤ need)
    (hns : NsW env p L.nextScalars.idx needN)
    (hsr : SrW env p L.sumMapRangeUsizeVerifyLayerClosure0.idx needR)
    (hek : OpenB.EkW env p L.eqKernel.idx needK)
    (hsf : Aborts env p L.sliceIndexFail.idx needF) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hrs : RbW env p L.sumMapFilterRangeUsizeVeHdfe1ff21.idx needRb)
    (hmul : Transcript.SumcheckRoundPolyB.MulW env p L.mul.idx needM)
    (hes : Transcript.SumcheckRoundPolyB.SumW env p L.sumCopiedIterE.idx needEs)
    (hgb : GbW env p L.grindingBits.idx needB)
    (hgc : GcW env p L.grindCheck.idx needG)
    (hsa : SaW env p L.sample.idx needS)
    (hiw : IwW env p L.instanceWeights.idx needI)
    (hpe : PeW env p L.polyEval.idx needPe)
    (hfo : FoW env p L.asSpecFromIterNestedOptiH0c7a0891_FromIter.idx needFo)
    (hsc : OpenB.ScW env p L.sumcheck.idx needC)
    (hsl : SlW env p L.sumMapZipChunksEIterEVerifyLayerClosure3.idx needZ)
    (htf : TfW env p L.tryFromFnNeverShortCircuHc949fc7d.idx needT)
    (hfi : FiW env p L.asSpecFromIterNestedEMapH4a41f075_FromIter.idx needFi)
    (hlt : LtW env p L.linearTransposeE.idx needL)
    (hd : VerifyLayerT.RcTab env L)
    (hst : inWindow (L.d_c264_44b8aa4d.hi + L.d_c264_44b8aa4d.lo) (24 * 11) = true ∧
      (L.d_c264_44b8aa4d.hi + L.d_c264_44b8aa4d.lo).toNat % 8 = 0) :
    specB env p i need := by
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
  have hCB : CtxB env regs m := ⟨hpre_50, hpre_51, hpre_52, hpre_53, hpre_54, hpre_55, by unfold nP; omega, hpre_57,
    by unfold vlBudget at hpre_58; exact hpre_58⟩
  clear hpre_50 hpre_51 hpre_52 hpre_53 hpre_54 hpre_55 hpre_56 hpre_57 hpre_58
  have hk' : ∀ r' m', HoldsT.post env (PostT env) Out ret top regs m r' m' → PostX regs m m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩ :=
    fun r' m' ⟨⟨ha, hf, hs, hP⟩, hc⟩ hx => hk r' m' ⟨⟨ha, hf, hs, hP, hx⟩, hc⟩
  have hret := ret_okB env p i L hp hk' hpre_3 hn hpre_59 hpre_60 hpre_2
  have hD := partsDB env p i L hp hL hnB hnG hnS hnT hnFi hnP hnM hnL hgb hgc hsa htf hfi hpb hmul hlt hstop hpre_3
    hpre_59 hpre_60 hC hCB hret
  have hCc := partsCB env p i L hp hL hnC hnN hnK hnZ hnM hnP hsc hns hek hsl hmul hpb hst hstop hpre_3 hpre_59
    hpre_60 hC hCB hret hD
  have hBb := partsBB env p i L hp hL hnB hnG hnS hnI hnEs hnPe hnFo hnC hgb hgc hsa hiw hes hpe hfo hsc hpre_3
    hpre_59 hpre_60 hC hCB hret hCc
  have h40 := headB env p i L hp hL hnN hnR hnK hnF hnP hnRb hnM hnEs hns hsr hek hsf hpb hrs hmul hes hd hstop hpre_3
    hpre_59 hpre_60 hC hCB hret hBb
  have hx11 : (regs .x11).toNat + 720 < top.toNat ∨ top.toNat ≤ (regs .x11).toNat := by
    have hlay := env.layout
    have h1 := hC.tO.1.1
    simp only [Layouts.Transcript.byteSize] at h1
    omega
  have htop : 720 ≤ top.toNat := by omega
  refine h40 _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  iterate 11 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
  · simp (disch := first | exact hlim | decide) only [VerifyLayerT.next_setMem_frame]
    omega
  · simp (disch := first | decide | exact htop | exact hx11) only [VerifyLayerT.getMem_setMem_frame]
    exact hpre_49

/-- A header of `24` bytes at `c + k` (`k + 24 ≤ 88`) of a claim `Placed` with it. -/
theorem claim_placed {env : Env} {m : MachineState} {c : Word} {k : Nat} (h : Runtime.WinB.Placed env m c 88)
    (h88 : c.toNat + 88 < 2 ^ 64) (hk : k + 24 ≤ 88) :
    Runtime.WinB.Placed env m (c + BitVec.ofNat 64 k) Layouts.Vec.byteSize := by
  have e : (c + BitVec.ofNat 64 k).toNat = c.toNat + k := toNat_add_ofNat (by omega)
  unfold Runtime.WinB.Placed at h ⊢
  simp only [Layouts.Vec.byteSize]
  omega

/-- `PreB` at the heap end `hE = NEXT + vlBudget`: the transcript, the result and the claim owned, so `Placed`
    (`TranscriptAtT.lower`, `InWin.lower`, `VecT.lower`); the other conjuncts read no heap end. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + vlBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hT, hO, hw, ha, hos, hA1, hA2, ⟨hcw, hca, hv0, hv24, hv48⟩, hoc, hA3, hA4⟩, hg,
    hsp, h1, h2, h3, h4, hco, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  have pc := Multilinear.OwnSliceB.placed_of_owned hoc hlim
  have p0 : Runtime.WinB.Placed env m (regs .x15) Layouts.Vec.byteSize := by
    have := claim_placed (k := 0) pc hoc.2 (by decide)
    rwa [BitVec.add_zero] at this
  refine ⟨⟨Transcript.TranscriptOkB.TranscriptAtT.lower hT hO hsp hlim hn hge, hO,
    Runtime.WinB.InWin.lower hw (Multilinear.OwnSliceB.placed_of_owned hos hlim) hn hge, ha, hos, hA1, hA2,
    ⟨Runtime.WinB.InWin.lower hcw pc hn hge, hca, Runtime.WinB.VecT.lower hv0 p0 hn hge,
      Runtime.WinB.VecT.lower hv24 (claim_placed (k := 24) pc hoc.2 (by decide)) hn hge,
      Runtime.WinB.VecT.lower hv48 (claim_placed (k := 48) pc hoc.2 (by decide)) hn hge⟩, hoc, hA3, hA4⟩,
    hg, hsp, h1, h2, h3, h4, hco, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`keccak::verify_layer`'s heap use**: `NEXT` at most `vlBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + vlBudget regs m)
      Out :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Keccak.VerifyLayerB

/-- info: 'Rv64mc.Proof.Keccak.VerifyLayerB.totalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyLayerB.totalB

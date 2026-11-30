/-
  Rv64mc.Proof.Keccak.VerifyKeccakB

  `verifier::keccak::verify_keccak(transcript, shape, instance, output)` never aborts (`specB`): from `PreB`
  (`VerifyKeccakT.PreT`, no ground challenge waiting, the stream `Placed`, `8 < depth ≤ 12` so the claims span two
  segments, `Fits` of `vkBudget`) it returns with `PostB` (`VerifyKeccakT.PostT`; unless `Err`, no ground challenge
  waiting, the inputs' point of `log_steps + 6` elements with `64` slices, and the outputs' point, unless `None`,
  of `log_steps + 6`), writing at most `VerifyKeccakT.Out` besides what it allocates. The facts are what the code's
  bounds and slice checks and its callees' no-abort contracts read, and what `walk` reads of the openings.

  `totalB` composes the parts after the prologue: `headB` (`VerifyKeccakB.Entry`, `VerifyKeccakB.Weights`: the
  checks, the grind, the challenges, the weights, `last`), `midB` (`VerifyKeccakB.Layers`, `VerifyKeccakB.Outputs`:
  the first claim, the layers, the committed outputs), `tailB` (`VerifyKeccakB.Inputs`, `VerifyKeccakB.Tail`: the
  inputs' opening, the result) and `ret_okB`, when `instance.len = log_steps`; otherwise `ent_ne` (the shape's check
  stores the `Err` before any call). The parts state their lengths and budget in `instance.len`, equal to `log_steps`
  on that path. `preB_lower` and `within` give its heap use.

  ## Main definitions

  * `PreB`, `specB`

  ## Main results

  * `postXL_err2`, `ent_ne`, `totalB`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakB.Last
import Rv64mc.Proof.Keccak.VerifyKeccakB.Outputs
import Rv64mc.Proof.Keccak.VerifyKeccakB.Tail2

namespace Rv64mc.Proof.Keccak.VerifyKeccakB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (StreamPlaced)
open Rv64mc.Proof.Keccak.VerifyKeccakT (Ctx PostT Out)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- **The precondition with no abort**: `VerifyKeccakT.PreT`, no ground challenge waiting, the stream `Placed`,
    `8 < depth ≤ 12` (`a3`), `Fits` of `vkBudget`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  VerifyKeccakT.PreT env regs m ∧ m.getMem (regs .x11) = 0#64 ∧ StreamPlaced env m (regs .x11) ∧
    8 < (regs .x13).toNat ∧ (regs .x13).toNat ≤ 12 ∧ Fits env vkBudget regs m

/-- **`verify_keccak` with no abort**: `PreB` to `PostB`, writing at most `VerifyKeccakT.Out` besides what it
    allocates. -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostB env) Out

/-- `PostXL` of an `Err`'s two words stored into the result: vacuous. -/
theorem postXL_err2 {env : Env} {top : Word} {regs : Reg → Word} {m X : MachineState} (hC : Ctx env top regs m)
    (a : Word) :
    PostXL regs ((X.setMem (regs .x10) 18446744073709551615#64).setMem (regs .x10 + 8#64) a) := fun h => absurd (by
  have hl := hC.wS.lt
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega))]
  exact MachineState.getMem_setMem_eq) h

set_option rv_sym.heap true in
/-- **A shape whose `instance.len` is not `log_steps`**: from the prologue's stores (label 14) the check stores the
    `Err` into the result and goes to the epilogue before any call, so with no heap; the path past the check is
    refuted by `chk_ok`. -/
theorem ent_ne (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 2544 ≤ need)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hx : regs .x15 ≠ regs .x12)
    (hfin : ∀ R M, VerifyKeccakT.FInv env ret top regs m R M ∧ PostXL regs M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, VerifyKeccakT.EInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h10, h11, h12, h13, h14, h15, h16', hB⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hR : R .x2 = top + 18446744073709549584#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
    R .x12 = regs .x12 ∧ R .x13 = regs .x13 ∧ R .x14 = regs .x14 ∧ R .x15 = regs .x15 ∧ R .x16 = regs .x16 :=
    ⟨h2, h10, h11, h12, h13, h14, h15, h16'⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up hB
  have hwS := hC.wS
  have haS := hC.aS
  clear hB h2 h10 h11 h12 h13 h14 h15 h16'
  rv_introT hR
  rv_symT hp stop [130, 44] with [hlim]
  · exact hfin _ _ ⟨⟨rfl, VerifyKeccakT.err2 hX.down hC hlim _⟩, postXL_err2 hC _⟩
  · exact absurd (VerifyKeccakT.chk_ok hc).1 hx

set_option rv_sym.heap true in
/-- **`verify_keccak` never aborts** under `PreB`: the prologue, then the parts. -/
theorem totalB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needG needS needC needK needA needH needR needBm needP needD needM needF needN needV needO needSc
      needY needSs needL : Nat}
    (hnB : 2544 + needB ≤ need) (hnG : 2544 + needG ≤ need) (hnS : 2544 + needS ≤ need)
    (hnC : 2544 + needC ≤ need) (hnK : 2544 + needK ≤ need) (hnA : 2544 + needA ≤ need)
    (hnH : 2544 + needH ≤ need) (hnR : 2544 + needR ≤ need) (hnBm : 2544 + needBm ≤ need)
    (hnP : 2544 + needP ≤ need) (hnD : 2544 + needD ≤ need) (hnM : 2544 + needM ≤ need)
    (hnF : 2544 + needF ≤ need) (hnN : 2544 + needN ≤ need) (hnV : 2544 + needV ≤ need)
    (hnO : 2544 + needO ≤ need) (hnSc : 2544 + needSc ≤ need) (hnY : 2544 + needY ≤ need)
    (hnSs : 2544 + needSs ≤ need) (hnL : 2544 + needL ≤ need)
    (hgb : GbW env p L.grindingBits.idx needB) (hgc : GcW env p L.grindCheck.idx needG)
    (hsa : SasW env p L.samples.idx needS) (hcc : CcW env p L.concat.idx needC)
    (hek : OpenB.EkW env p L.eqKernel.idx needK) (hal : AlW env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveB.ReserveSpecBW env 8 16 p L.reserve.idx needR)
    (hbm : BmW env p L.baseMul.idx needBm) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hdt : DtW env p L.dot.idx needD) (hmul : Transcript.SumcheckRoundPolyB.MulW env p L.mul.idx needM)
    (hsf : Aborts env p L.sliceIndexFail.idx needF) (hns : NxW env p L.nextScalar.idx needN)
    (hvl : VlW env p L.verifyLayer.idx needV) (hop : OpW env p L.«open».idx needO)
    (hsc : OpenB.ScW env p L.sumcheck.idx needSc) (hmc : McW env p L.memcpy.idx needY)
    (hnss : VerifyLayerB.NsW env p L.nextScalars.idx needSs) (hml : MlW env p L.multilinearEvalE.idx needL)
    (heq : inWindow (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (24 * 4) = true ∧
      (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo).toNat % 8 = 0) :
    specB env p i need := by
  rv_autoT hp stop [28] with [hL, (by omega : env.stackLimit.toNat + 2544 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
    hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩, hpre_23, hpre_24,
    hpre_25, hpre_26⟩
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18
    hpre_19 hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25 hpre_26
  have hn : 2544 ≤ need := by omega
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hk' : ∀ r' m', HoldsT.post env (PostT env) Out ret top regs m r' m' → PostXL regs m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩ :=
    fun r' m' ⟨⟨ha, hf, hs, hP⟩, hc⟩ hx => hk r' m' ⟨⟨ha, hf, hs, hP, hx⟩, hc⟩
  have hret := ret_okB env p i L hp hk' hpre_3 hn hpre_32 hpre_33 hpre_2
  have h28 : ∀ R M, EInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
    by_cases hx : regs .x15 = regs .x12
    · have hCB : CtxB env regs m := ⟨hpre_28, hpre_29, hpre_30, by
        unfold vkBudget at hpre_31; unfold nK; rw [hx]; exact hpre_31⟩
      have hfin : ∀ R M, FInvB env ret top regs m R M →
          rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩ :=
        fun R M h => hret R M ⟨h.1, postXL_of hx h.2⟩
      have hT := tailB env p i L hp hL hnSc hnO hnY hnSs hnL hnD hnM hnC hnF hsc hop hmc hnss hml hdt hmul hcc hsf
        heq hstop hpre_3 hpre_32 hpre_33 hC hCB hfin
      have hM := midB env p i L hp hL hnN hnK hnV hnO hnM hnC hns hek hvl hop hmul hcc hstop hpre_3 hpre_32 hpre_33
        hC hCB hfin hT
      exact headB env p i L hp hL hnB hnG hnS hnC hnK hnA hnH hnR hnBm hnP hnD hnM hnF hgb hgc hsa hcc hek hal hhe
        hrs hbm hpb hdt hmul hsf hstop hpre_3 hpre_32 hpre_33 hC hCB hfin hM
    · exact fun R M h => ent_ne env p i L hp hpre_3 hn hpre_33 hC hx hret R M h.1
  have htag : ∀ (X : MachineState) (c v : Word), 18446744073709549072 ≤ c.toNat →
      (X.setMem (top + c) v).getMem (regs .x11) = X.getMem (regs .x11) := fun X c v hc => by
    have hlay := env.layout
    have h1 := hC.tO.1.1
    have e := frame_toNat hlim hc
    have := c.isLt
    simp only [Layouts.Transcript.byteSize] at h1
    exact MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  refine h28 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩⟩, ?_, ?_⟩
  clear hpre_28 hpre_29 hpre_30 hpre_31 hstop hk h28 hret hk' hgb hgc hsa hcc hek hal hhe hrs hbm hpb hdt hmul hsf
    hns hvl hop hsc hmc hnss hml heq
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
  · simp (disch := first | exact hlim | decide) only [VerifyKeccakT.next_slot hlim]
    omega
  · simp (disch := decide) only [htag]
    exact hpre_27

/-- `PreB` at the heap end `hE = NEXT + vkBudget`: the transcript and the result owned, so `Placed`
    (`TranscriptAtT.lower`, `InWin.lower`), the slices `OwnSlice` again (`OwnSliceB.lower`); the other conjuncts read
    no heap end. -/
theorem preB_lower {env : Env} {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + vkBudget regs m = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hT, hO, hw, ha, hos, hA1, hA2, hsI, hsO⟩, hg, hsp, h1, h2, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by unfold Fits at hf; omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  refine ⟨⟨Transcript.TranscriptOkB.TranscriptAtT.lower hT hO hsp hlim hn hge, hO,
    Runtime.WinB.InWin.lower hw (Multilinear.OwnSliceB.placed_of_owned hos hlim) hn hge, ha, hos, hA1, hA2,
    Multilinear.OwnSliceB.lower hsI hlim hn hge, Multilinear.OwnSliceB.lower hsO hlim hn hge⟩, hg, hsp, h1, h2, ?_⟩
  unfold Fits
  rw [Env.lowerHeap_heapEnd hhE]
  exact Nat.le_of_eq hle

/-- **`verify_keccak`'s heap use**: `NEXT` at most `vkBudget` higher (`HoldsT.within`). -/
theorem within {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + vkBudget regs m)
      Out :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Keccak.VerifyKeccakB

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakB.totalB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakB.totalB

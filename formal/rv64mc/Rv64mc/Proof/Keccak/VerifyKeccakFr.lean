/-
  Rv64mc.Proof.Keccak.VerifyKeccakFr

  `verifier::keccak::verify_keccak` computes `Model.verifyKeccakRust` and returns its openings in fresh buffers
  (`totalFr : FnFr`): `VerifyKeccakW.FnT`'s contract with `FreshPost` added. Where the mirror's run fails,
  `FreshPost` says nothing and `VerifyKeccakW.total` gives the rest. Where it returns openings (`totalS`), the parts are
  re-run with that fact, which refutes every `Err` exit, and from the committed outputs' `concat` on with the
  freshness of what they allocate (`VerifyKeccakFr.Defs`): `entS`, `midS`, `layS` (the layers to the committed
  outputs' point, `o428F`), `inpS` (the inputs' parts to `p558F`), and `ret_okS`.

  ## Main results

  * `layS`, `inpS`, `totalS`, `totalFr`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakW
import Rv64mc.Proof.Keccak.VerifyKeccakFr.Ent
import Rv64mc.Proof.Keccak.VerifyKeccakFr.Mid
import Rv64mc.Proof.Keccak.VerifyKeccakFr.LayLoop
import Rv64mc.Proof.Keccak.VerifyKeccakFr.LayOpen
import Rv64mc.Proof.Keccak.VerifyKeccakFr.Outs
import Rv64mc.Proof.Keccak.VerifyKeccakFr.InpSc
import Rv64mc.Proof.Keccak.VerifyKeccakFr.InpNs
import Rv64mc.Proof.Keccak.VerifyKeccakFr.InpTA
import Rv64mc.Proof.Keccak.VerifyKeccakFr.InpTD
import Rv64mc.Proof.Keccak.VerifyKeccakFr.InpTC
import Rv64mc.Proof.Keccak.VerifyKeccakFr.InpTE

namespace Rv64mc.Proof.Keccak.VerifyKeccakFr

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyKeccakW
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- **From the first layer's result to the inputs' `sumcheck`, the run returning openings**: `layW` with the `Err`
    exits refuted and the committed outputs' point fresh (`I441F`). -/
theorem layS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needV needO needS needM needC : Nat} (hnV : 2544 + needV ≤ need) (hnO : 2544 + needO ≤ need)
    (hnS : 2544 + needS ≤ need) (hnM : 2544 + needM ≤ need) (hnC : 2544 + needC ≤ need)
    (hvl : VerifyLayerW.FnTP env p L.verifyLayer.idx needV) (hop : OpenW.FnT env p L.«open».idx needO)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needS)
    (hnsP : NextScalar.spec env p L.nextScalar.idx needS) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hcc : Runtime.ConcatSliceEW.FnT env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hls : regs .x15 = regs .x12) (hsome : RunSome regs t inst output)
    (hk : ∀ R M, I441F env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 882, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, J264W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 528, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hT : top.toNat ≤ (regs .x11).toNat := h2 ▸ hP.2.1.1.1
  have hd : (regs .x13).toNat ≤ 12 := hP.2.2.2.2.2.2.2
  have h428 := o428F env p i L hp hL hnC hcc hstop hstk hal hW hC hT hP h2 hk
  have h415 := o415S env p i L hp hL hnM hmul hstk hal hW hC hT hsome h428
  have h386 := o386S env p i L hp hL hnS hns hnsP hstop hstk hal hW hC hT hsome h415
  have h371 := o371S env p i L hp hL hnO hop hstop hstk hal hW hC hT hls hd hsome h386
  have hloop := ly_loopS env p i L hp hL hnV hvl hstop hstk hal hW hC hT hls hd hsome (p326W env p i L hp hd h371)
  exact p264S env p i L hp hlim hal hW hC hT hsome (fun R M h => hloop _ R M ⟨1#64, rfl, h⟩)
    (p370W env p i L hp h371)

/-- **From the inputs' `sumcheck` to the epilogue, the run returning openings**: `inpW` with the `Err` exits
    refuted, the slices and the inputs' point fresh, at the epilogue `FInvS`. -/
theorem inpS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needO needY needS needL needD needM needCc needF : Nat}
    (hnC : 2544 + needC ≤ need) (hnO : 2544 + needO ≤ need) (hnY : 2544 + needY ≤ need)
    (hnS : 2544 + needS ≤ need) (hnL : 2544 + needL ≤ need) (hnD : 2544 + needD ≤ need)
    (hnM : 2544 + needM ≤ need) (hnCc : 2544 + needCc ≤ need) (hnF : 2544 + needF ≤ need)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needC) (hop : OpenW.FnT env p L.«open».idx needO)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needY)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needS)
    (hnsP : NextScalars.spec env p L.nextScalars.idx needS)
    (hml : Multilinear.MultilinearEvalEW.FnT env p L.multilinearEvalE.idx needL)
    (hdt : Multilinear.DotOwnT.specT env p L.dot.idx needD) (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hcc : Runtime.ConcatSliceEW.FnT env p L.concat.idx needCc) (hsf : Aborts env p L.sliceIndexFail.idx needF)
    (heq : inWindow (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (24 * 4) = true ∧
      (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo).toNat % 8 = 0)
    (hzS : InStatic env (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (Layouts.OptionE.byteSize * 4) ∧
      ∀ M, env.Static M → Sumcheck.OptionsAt M (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (List.replicate 4 none))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hls : regs .x15 = regs .x12) (hsome : RunSome regs t inst output)
    (hfin : ∀ R M, FInvS env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 130, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, I441F env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 882, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have h558 := p558F env p i L hp hlim h16 hW hC hP h2 hfin
  have h543 := pCF env p i L hp hL hnCc hnF hcc hsf hstop hstk h16 hW hC hP h2 hls h558
  have h573 := pDF env p i L hp hL hnD hnM hdt hmul hstop hstk h16 hW hC hP h2 hsome h543
  have h512 := pAF env p i L hp hL hnL hml hstop hstk h16 hW hC hP h2 hsome h543 h573
  have h488 := i488F env p i L hp hL hnY hnS hmc hns hnsP hstop hstk h16 hW hC hP h2 hsome h512
  have h480 := i480F env p i L hp hL hnO hop hstop hstk h16 hW hC hP h2 hls h488
  exact i441F env p i L hp hL hnC hsc heq hzS hstop hstk h16 hW hC hP h2 hsome h480

set_option rv_sym.heap true in
/-- **`verify_keccak` where the mirror's run returns openings**: `PostFr`, the parts re-run with that fact. -/
theorem totalS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needG needS needC needK needA needH needR needBm needP needD needM needF needN needV needO needSc
      needY needSs needL : Nat}
    (hnB : 2544 + needB ≤ need) (hnG : 2544 + needG ≤ need) (hnS : 2544 + needS ≤ need)
    (hnC : 2544 + needC ≤ need) (hnK : 2544 + needK ≤ need) (hnA : 2544 + needA ≤ need)
    (hnH : 2544 + needH ≤ need) (hnR : 2544 + needR ≤ need) (hnBm : 2544 + needBm ≤ need)
    (hnP : 2544 + needP ≤ need) (hnD : 2544 + needD ≤ need) (hnM : 2544 + needM ≤ need)
    (hnF : 2544 + needF ≤ need) (hnN : 2544 + needN ≤ need) (hnV : 2544 + needV ≤ need)
    (hnO : 2544 + needO ≤ need) (hnSc : 2544 + needSc ≤ need) (hnY : 2544 + needY ≤ need)
    (hnSs : 2544 + needSs ≤ need) (hnL : 2544 + needL ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgc : Transcript.SumcheckRoundPolyW.GcF env p L.grindCheck.idx needG)
    (hsa : Transcript.SamplesT.specT env p L.samples.idx needS) (hsP : Samples.spec env p L.samples.idx needS)
    (hcc : Runtime.ConcatSliceEW.FnT env p L.concat.idx needC)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needK)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hbm : Field.BaseMulT.specT env p L.baseMul.idx needBm)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hdt : Multilinear.DotOwnT.specT env p L.dot.idx needD)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hsf : Aborts env p L.sliceIndexFail.idx needF)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needN)
    (hnsP : NextScalar.spec env p L.nextScalar.idx needN)
    (hvl : VerifyLayerW.FnTP env p L.verifyLayer.idx needV)
    (hop : OpenW.FnT env p L.«open».idx needO)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needSc)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needY)
    (hnss : Transcript.NextScalarsT.specT env p L.nextScalars.idx needSs)
    (hnssP : NextScalars.spec env p L.nextScalars.idx needSs)
    (hml : Multilinear.MultilinearEvalEW.FnT env p L.multilinearEvalE.idx needL)
    (heq : inWindow (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (24 * 4) = true ∧
      (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo).toNat % 8 = 0)
    (hzS : InStatic env (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (Layouts.OptionE.byteSize * 4) ∧
      ∀ M, env.Static M → Sumcheck.OptionsAt M (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (List.replicate 4 none))
    (t : Model.TState) (inst output : List E) :
    HoldsT env p i need (fun regs m => PreF env t inst output regs m ∧ RunSome regs t inst output)
      (PostFr env t inst output) Out AbortStop := by
  rv_autoT hp stop [28] with [hL, (by omega : env.stackLimit.toNat + 2544 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ ⟨⟨⟨hpre_6, hpre_7, hpre_8, hpre_9⟩, hpre_10, hpre_11, hpre_12, hpre_13,
    hpre_14⟩, ⟨⟨hpre_15, hpre_16⟩, ⟨hpre_17, hpre_18⟩⟩, hpre_19, hpre_20, ⟨hpre_21, hpre_22⟩, hpre_23, hpre_24,
    hpre_25, hpre_26⟩
  have hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m := ⟨hpre_27, ⟨⟨hpre_28, hpre_29⟩,
    ⟨hpre_30, hpre_31⟩, hpre_32, hpre_33, hpre_34⟩, ⟨hpre_35, hpre_36⟩, hpre_37, hpre_38, hpre_39, hpre_40, hpre_41⟩
  have hsome : RunSome regs t inst output := hpre_42
  have hTt := hpre_27
  have h35 := hpre_35
  have hT : top.toNat ≤ (regs .x11).toNat := hpre_2 ▸ hpre_28
  clear hpre_6 hpre_7 hpre_8 hpre_9 hpre_10 hpre_11 hpre_12 hpre_13 hpre_14 hpre_15 hpre_16 hpre_17 hpre_18
    hpre_19 hpre_20 hpre_21 hpre_22 hpre_23 hpre_24 hpre_25 hpre_26 hpre_27 hpre_28 hpre_29 hpre_30 hpre_31 hpre_32
    hpre_33 hpre_34 hpre_35 hpre_36 hpre_37 hpre_38 hpre_39 hpre_40 hpre_41 hpre_42
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hn : 2544 ≤ need := by omega
  have hfin := ret_okS env p i L hp hk hpre_3 hn hpre_43 hpre_44 hpre_2
  have h28 := entS env p i L hp hL hnB hnG hnS hnC hnK hgb hgc hsa hsP hcc hek hstop hpre_3 hpre_43 hpre_44 hC hP
    hpre_2 hsome fun R M h => midS env p i L hp hL hnA hnH hnR hnBm hnP hnK hnD hnM hnF hnN hnV hal hhe hrs hbm hpb
      hek hdt hmul hsf hns hnsP hvl hstop hpre_3 hpre_43 hpre_44 hC hP hpre_2 h.2 hsome
      (layS env p i L hp hL hnV hnO hnN hnM hnC hvl hop hns hnsP hmul hcc hstop hpre_3 hpre_43 hpre_44 hC hP hpre_2
        h.2 hsome (inpS env p i L hp hL hnSc hnO hnY hnSs hnL hnD hnM hnC hnF hsc hop hmc hnss hnssP hml hdt hmul hcc
          hsf heq hzS hstop hpre_3 hpre_43 hpre_44 hC hP hpre_2 h.2 hsome hfin)) R M h.1
  refine h28 _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, (by simp only [Tactic.rf]; exact h35.symm), rfl,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2
  · have hF : VerifyLayerW.FK env top (fun _ => False) m (((((((((((((m.setMem (top + 18446744073709551608#64)
        ret).setMem (top + 18446744073709551600#64) (regs .x8)).setMem (top + 18446744073709551592#64)
        (regs .x9)).setMem (top + 18446744073709551584#64) (regs .x18)).setMem (top + 18446744073709551576#64)
        (regs .x19)).setMem (top + 18446744073709551568#64) (regs .x20)).setMem (top + 18446744073709551560#64)
        (regs .x21)).setMem (top + 18446744073709551552#64) (regs .x22)).setMem (top + 18446744073709551544#64)
        (regs .x23)).setMem (top + 18446744073709551536#64) (regs .x24)).setMem (top + 18446744073709551528#64)
        (regs .x25)).setMem (top + 18446744073709551520#64) (regs .x26)).setMem (top + 18446744073709551512#64)
        (regs .x27)) := by
      refine VerifyLayerW.FK.store (VerifyLayerW.FK.store (VerifyLayerW.FK.store (VerifyLayerW.FK.store
        (VerifyLayerW.FK.store (VerifyLayerW.FK.store (VerifyLayerW.FK.store (VerifyLayerW.FK.store
        (VerifyLayerW.FK.store (VerifyLayerW.FK.store (VerifyLayerW.FK.store (VerifyLayerW.FK.store
        (VerifyLayerW.FK.store VerifyLayerW.FK.refl ?_ (by omega) hpre_5 ?_) ?_ (by omega) hpre_5 ?_) ?_
        (by omega) hpre_5 ?_) ?_ (by omega) hpre_5 ?_) ?_ (by omega) hpre_5 ?_) ?_ (by omega) hpre_5 ?_) ?_
        (by omega) hpre_5 ?_) ?_ (by omega) hpre_5 ?_) ?_ (by omega) hpre_5 ?_) ?_ (by omega) hpre_5 ?_) ?_
        (by omega) hpre_5 ?_) ?_ (by omega) hpre_5 ?_) ?_ (by omega) hpre_5 ?_
      all_goals decide
    exact VerifyLayerW.tr_keep hTt hC.tO.1.2 hT (VerifyLayerW.proofSafe_of_owned hC.tO) (by rw [hF.1])
      fun b hb => hF.2 b (hb.elim .inl fun h => .inr (.inl h))

/-- **Two contracts, one for each outcome of the mirror's run, give `FnFr`**: where the run fails, `FnT` (whose
    postcondition with `FreshPost` vacuous is `PostFr`); where it returns openings, `totalS`'s. -/
theorem fnFr_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (hT : FnT env p i need)
    (hS : ∀ t inst output, HoldsT env p i need
      (fun regs m => PreF env t inst output regs m ∧ RunSome regs t inst output) (PostFr env t inst output) Out
      AbortStop) : FnFr env p i need := by
  intro t inst output Q ret top rest regs m ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ hstop hk
  by_cases hr : (Model.verifyKeccakRust (shOf regs) inst output).run t = none
  · refine hT t inst output Q ret top rest regs m ⟨⟨he, hs, hst, hn, hP, hal⟩, hw⟩ hstop
      fun r' m' ⟨⟨ha, hf, hs', hq⟩, hc⟩ => hk r' m' ⟨⟨ha, hf, hs', hq, ?_⟩, hc⟩
    unfold FreshPost
    rw [hr]
    trivial
  · exact hS t inst output Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨hP, hr⟩, hal⟩, hw⟩ hstop hk

/-- **`verify_keccak` computes `Model.verifyKeccakRust` and returns its openings in fresh buffers.** -/
theorem totalFr (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need needB needG needS needC needK needA needH needR needBm needP needD needM needF needN needV needO needSc
      needY needSs needL : Nat}
    (hnB : 2544 + needB ≤ need) (hnG : 2544 + needG ≤ need) (hnS : 2544 + needS ≤ need)
    (hnC : 2544 + needC ≤ need) (hnK : 2544 + needK ≤ need) (hnA : 2544 + needA ≤ need)
    (hnH : 2544 + needH ≤ need) (hnR : 2544 + needR ≤ need) (hnBm : 2544 + needBm ≤ need)
    (hnP : 2544 + needP ≤ need) (hnD : 2544 + needD ≤ need) (hnM : 2544 + needM ≤ need)
    (hnF : 2544 + needF ≤ need) (hnN : 2544 + needN ≤ need) (hnV : 2544 + needV ≤ need)
    (hnO : 2544 + needO ≤ need) (hnSc : 2544 + needSc ≤ need) (hnY : 2544 + needY ≤ need)
    (hnSs : 2544 + needSs ≤ need) (hnL : 2544 + needL ≤ need)
    (hgb : Transcript.GrindingBitsT.specT env p L.grindingBits.idx needB)
    (hgc : Transcript.SumcheckRoundPolyW.GcF env p L.grindCheck.idx needG)
    (hsa : Transcript.SamplesT.specT env p L.samples.idx needS) (hsP : Samples.spec env p L.samples.idx needS)
    (hcc : Runtime.ConcatSliceEW.FnT env p L.concat.idx needC)
    (hek : Multilinear.EqKernelW.FnT env p L.eqKernel.idx needK)
    (hal : Runtime.AllocT.AllocSpecT env p L.alloc.idx needA)
    (hhe : Aborts env p L.handleError.idx needH)
    (hrs : Runtime.ReserveT.ReserveSpecT env 8 16 p L.reserve.idx needR)
    (hbm : Field.BaseMulT.specT env p L.baseMul.idx needBm)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hdt : Multilinear.DotOwnT.specT env p L.dot.idx needD)
    (hmul : Field.EMulT.specT env p L.mul.idx needM)
    (hsf : Aborts env p L.sliceIndexFail.idx needF)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needN)
    (hnsP : NextScalar.spec env p L.nextScalar.idx needN)
    (hvl : VerifyLayerW.FnTP env p L.verifyLayer.idx needV)
    (hop : OpenW.FnT env p L.«open».idx needO)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needSc)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needY)
    (hnss : Transcript.NextScalarsT.specT env p L.nextScalars.idx needSs)
    (hnssP : NextScalars.spec env p L.nextScalars.idx needSs)
    (hml : Multilinear.MultilinearEvalEW.FnT env p L.multilinearEvalE.idx needL)
    (heq : inWindow (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (24 * 4) = true ∧
      (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo).toNat % 8 = 0)
    (hzS : InStatic env (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (Layouts.OptionE.byteSize * 4) ∧
      ∀ M, env.Static M → Sumcheck.OptionsAt M (L.d_c96_2ea9ab91.hi + L.d_c96_2ea9ab91.lo) (List.replicate 4 none)) :
    FnFr env p i need :=
  fnFr_of (VerifyKeccakW.total env p i L hp hL hnB hnG hnS hnC hnK hnA hnH hnR hnBm hnP hnD hnM hnF hnN hnV hnO
      hnSc hnY hnSs hnL hgb hgc hsa hsP hcc hek hal hhe hrs hbm hpb hdt hmul hsf hns hnsP hvl hop hsc hmc hnss hnssP
      hml heq hzS)
    (totalS env p i L hp hL hnB hnG hnS hnC hnK hnA hnH hnR hnBm hnP hnD hnM hnF hnN hnV hnO hnSc hnY hnSs hnL hgb
      hgc hsa hsP hcc hek hal hhe hrs hbm hpb hdt hmul hsf hns hnsP hvl hop hsc hmc hnss hnssP hml heq hzS)

end Rv64mc.Proof.Keccak.VerifyKeccakFr

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.layS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.layS

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.inpS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.inpS

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.totalS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.totalS

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.fnFr_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.fnFr_of

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.totalFr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.totalFr

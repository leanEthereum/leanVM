/-
  Rv64mc.Proof.Bus.BusBalT.TotalC

  **A third total contract of `verify_bus_balance` (index 48)**, `specTC`: `specTB`'s precondition, frame and stop,
  and the postcondition `PostTC`, `PostT` and `ClaimsFresh` (unless `Err`, the claims' capacity `0`, or their
  buffer at or above `NEXT` at the entry and apart from every piece of the bus forms it returns). `walk` (42) writes
  into that buffer (the claims' pushes) and then reads the bus forms and the objects older than the entry, which
  `ClaimsFresh` keeps apart. `totalC` is `total` with the epilogue `fin_okC` (every cut from the claims on carries
  the facts `FInv`'s `ClaimsFresh` needs: `ClaimsC`, `LInv`'s pointer bound, `OInv`'s `CSep`); `totalC'`
  discharges its two part hypotheses as `total'` does. `specTC_specTB`: the third contract gives the second.
  `busForms_congr`: the bus forms read alike by a memory agreeing on their pieces, for a caller writing into the
  claims' buffer.

  ## Main definitions

  * `PostTC`, `specTC`

  ## Main results

  * `fin_okC`, `totalC`, `totalC'`, `specTC_specTB`, `busForms_congr`
-/

import Rv64mc.Proof.Bus.BusBalT.Full

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

/-- **The third contract's postcondition**: `PostT`, and the result's claims fresh (`ClaimsFresh`). -/
def PostTC (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostT env regs m r' m' ∧ ClaimsFresh env m m' (regs .x10)

/-- **The third total contract of `verify_bus_balance`**: `PreTB` to `PostTC`, writing at most `Out`, or ending the
    run with `a0 = 2`. -/
def specTC (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreTB env) (PostTC env) Out (Stop := AbortStop)

/-- **The third contract gives the second.** -/
theorem specTC_specTB {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specTC env p i need) :
    specTB env p i need :=
  Isa.TContract.mono h (fun _ _ _ _ hp => hp)
    (fun _ _ _ _ _ _ _ ⟨⟨ha, hf, hs, hp⟩, hc⟩ => ⟨⟨ha, hf, hs, hp.1⟩, hc⟩) fun _ _ _ _ _ _ _ hst => hst

set_option rv_sym.heap true in
/-- **The epilogue and the return**, to `PostTC`. -/
theorem fin_okC (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostTC env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 1152 ≤ need) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (h2 : regs .x2 = top) :
    ∀ R M, FInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 138, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hI
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  obtain ⟨hR, ⟨hM, hT, hO, hP⟩, hRes, hCF⟩ := hI
  rv_introT hR
  rv_symT hp with [hlim]
  · obtain ⟨hF, -, hst, -, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, -⟩ := hM
    refine ⟨?_, hF, hst, ⟨hT, h2 ▸ hO, hP, hRes⟩, hCF⟩
    simp only [AbiRegs, Tactic.rf]
    exact ⟨trivial, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩
  · exact hM.2.1

/-- **`verify_bus_balance` is total, third contract**: `specTC`, from the same hypotheses as `total`. -/
theorem totalC (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need needB needGB needGC needSa needSm needK needN needNs needF needT needFr needC needG needI needS needCc
      needEk needD needM needE : Nat}
    (hn : 1152 ≤ need) (hnB : 1152 + needB ≤ need) (hnGB : 1152 + needGB ≤ need) (hnGC : 1152 + needGC ≤ need)
    (hnSa : 1152 + needSa ≤ need) (hnSm : 1152 + needSm ≤ need) (hnK : 1152 + needK ≤ need)
    (hnN : 1152 + needN ≤ need) (hnNs : 1152 + needNs ≤ need) (hnF : 1152 + needF ≤ need)
    (hnT : 1152 + needT ≤ need) (hnFr : 1152 + needFr ≤ need) (hnC : 1152 + needC ≤ need)
    (hnG : 1152 + needG ≤ need) (hnI : 1152 + needI ≤ need) (hnS : 1152 + needS ≤ need)
    (hnCc : 1152 + needCc ≤ need) (hnEk : 1152 + needEk ≤ need) (hnD : 1152 + needD ≤ need)
    (hnM : 1152 + needM ≤ need) (hnE : 1152 + needE ≤ need)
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
    (hfw : FwT env p i need) (hside : SideLoopT env p i need) :
    specTC env p i need := by
  rv_autoT hp stop [28] with [hL, (by omega : env.stackLimit.toNat + 1152 ≤ top.toNat)]
  have hC : Ctx env top regs m := hpre_2 ▸ hpre_6
  have hbc : BcApart regs m := ⟨hpre_7, hpre_8⟩
  have hfin := fin_okC env p i L hp hk hpre_3 hn hpre_9 hpre_10 hpre_2
  have herr := err_ok env p i L hp hpre_3 hn hpre_10 hC hfin
  refine bl_ok env p i L hp hL hnB hbl hstop hpre_3 hpre_9 hpre_10 hC hfin
    (gk_ok env p i L hp hL hnGB hnGC hnSa hnSm hnK hgb hgc hsa hsm hgk hstop hpre_3 hpre_9 hpre_10 hC hfin
    (sc_ok env p i L hp hL hnN hnNs hnF hns hnss hsf hstop hpre_3 hpre_9 hpre_10 hC hfin
    (cl1_ok env p i L hp hL hnT hnFr htm hfr hstop hpre_3 hpre_9 hpre_10 hC
    (cl2_ok env p i L hp hL hnC hnG hnI hcc hgo hix hstop hpre_3 hpre_9 hpre_10 hC
    (bs1_ok env p i L hp hL hnN hnS hns hsc hst hstop hpre_3 hpre_9 hpre_10 hC
      (fun pc R M h => herr pc (by omega) R M)
    (bs2a_ok env p i L hp hL hnN hnCc hns hcat hstop hpre_3 hpre_9 hpre_10 hC (herr 298 (by omega))
    (bs2b_ok env p i L hp hL hnEk hnD hnM hnE hek hdt hem hev hstop hpre_3 hpre_9 hpre_10 hC hbc
      (fun pc R M h => herr pc (by omega) R M)
    (hfw hstop hpre_3 hpre_9 hpre_10 hC
    (hside hstop hpre_3 hpre_9 hpre_10 hC
      (ok_ok env p i L hp hpre_3 hn hpre_9 hpre_10 hC hfin)))))))))) _ _
    ⟨rfl, rfl, rfl, rfl, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  iterate 3 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.1
  · exact (hC.tT.frameF hC.tO (by rv_closeT) hpre_5 (by omega)).2.2

/-- **`verify_bus_balance` is total, third contract**: `specTC`, from the same hypotheses as `total'`. -/
theorem totalC' (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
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
    specTC env p i need :=
  totalC env p i L hp hL hn hnB hnGB hnGC hnSa hnSm hnK hnN hnNs hnF hnT hnFr hnC hnG hnI hnS hnCc hnEk hnD hnM hnE
    hbl hgb hgc hsa hsm hgk hns hnss hsf htm hfr hcc hgo hix hsc hst hcat hek hdt hem hev
    (fw_ok env p i L hp hL hn hnGp hnFc hnFe hnFv hgp hfc hfe hfv hst2)
    (side_ok env p i L hp hL hnA hnH hnR hnEa hnDa hnU hnPb hnGe hal hhe hrs heq hda hsum hpb hge
      (fun hstop hstk h16 hW hC k M1 t1 t2 t3 cnt htail R M h =>
        bloop env p i L hp hL hnCo hnAs hnPw hnM hnFE hnPb hnF hcon hadd hpw hem hfev hpb hsf hstop hstk h16 hW hC
          k M1 t1 t2 t3 cnt htail R M h))

section
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Runtime.GrowOne (rvCapAt_eq rvPtrAt_eq)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)

/-- **The bus forms read alike** by a memory agreeing on every piece of them (`FPiece`), `NEXT` no lower: a caller
    that writes only outside the pieces (such as into the claims' buffer `ClaimsFresh` puts apart from them) keeps
    `BusFormsT` and the pieces. -/
theorem busForms_congr {env : Env} {P : Word} {n : Nat} {M M' : MachineState} (hBF : BusFormsT env M P n)
    (hN : (env.next M).toNat ≤ (env.next M').toNat)
    (hk : ∀ c : Word, FPiece M P n c → M'.getMem c = M.getMem c) :
    BusFormsT env M' P n ∧ ∀ b, FPiece M' P n b ↔ FPiece M P n b := by
  have hNx := (env.next M).isLt
  have hP : n ≠ 0 → P.toNat + 24 * n ≤ (env.next M).toNat := fun hn => by
    rcases hBF.1 with h | ⟨-, -, h⟩
    · omega
    · exact h
  have eE : ∀ i, i < n → (P + BitVec.ofNat 64 (24 * i)).toNat = P.toNat + 24 * i := fun i hi =>
    toNat_add_ofNat (by have := hP (by omega); omega)
  have hB : ∀ i, i < n → (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat = 0 ∨
      (vecPtr M (P + BitVec.ofNat 64 (24 * i))).toNat + 24 * (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat ≤
        (env.next M).toNat := fun i hi => by
    rcases (vecT_buf (hBF.2 i hi).1).1 with h | ⟨-, h, -⟩
    · exact .inl h
    · unfold Env.Live at h; exact .inr (by omega)
  have eH : ∀ i s, i < n → s < (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat →
      (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)).toNat =
        (vecPtr M (P + BitVec.ofNat 64 (24 * i))).toNat + 24 * s := fun i s hi hs' =>
    toNat_add_ofNat (by rcases hB i hi with h | h <;> omega)
  have hA : ∀ i, i < n → vecPtr M' (P + BitVec.ofNat 64 (24 * i)) = vecPtr M (P + BitVec.ofNat 64 (24 * i)) ∧
      vecLen M' (P + BitVec.ofNat 64 (24 * i)) = vecLen M (P + BitVec.ofNat 64 (24 * i)) ∧
      vecCap M' (P + BitVec.ofNat 64 (24 * i)) = vecCap M (P + BitVec.ofNat 64 (24 * i)) := fun i hi => by
    have e := eE i hi
    have hPn := hP (by omega)
    exact hdr3 (by omega) fun c hc1 hc2 => hk c (.inl ⟨by omega, by omega⟩)
  have hAw : ∀ i, i < n → ∀ c : Word, (P + BitVec.ofNat 64 (24 * i)).toNat ≤ c.toNat →
      c.toNat < (P + BitVec.ofNat 64 (24 * i)).toNat + 24 → M'.getMem c = M.getMem c := fun i hi c hc1 hc2 => by
    have e := eE i hi
    have hPn := hP (by omega)
    exact hk c (.inl ⟨by omega, by omega⟩)
  have hH : ∀ i s, i < n → s < (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat →
      ∀ c : Word, (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)).toNat ≤ c.toNat →
        c.toNat < (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)).toNat + 24 →
        M'.getMem c = M.getMem c := fun i s hi hs' c hc1 hc2 => by
    have e := eH i s hi hs'
    have hBi := (hB i hi).resolve_left (by omega)
    exact hk c (.inr (.inl ⟨i, hi, by omega, by omega⟩))
  have hT : ∀ i s, i < n → s < (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat →
      ∀ c : Word, InRange (vecPtr M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)))
        (40 * (vecCap M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s))).toNat) c →
        M'.getMem c = M.getMem c := fun i s hi hs' c hc => hk c (.inr (.inr ⟨i, s, hi, hs', .inl hc⟩))
  have hFF : ∀ i s, i < n → s < (vecLen M (P + BitVec.ofNat 64 (24 * i))).toNat →
      ∀ b, FormFoot M' (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)) b ↔
        FormFoot M (vecPtr M (P + BitVec.ofNat 64 (24 * i)) + BitVec.ofNat 64 (24 * s)) b := fun i s hi hs' => by
    have e := eH i s hi hs'
    have hBi := (hB i hi).resolve_left (by omega)
    obtain ⟨-, ⟨-, -, b3, -⟩, b5⟩ := ((hBF.2 i hi).2 s hs').1
    rw [rvCapAt_eq, rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at b3
    refine foot_congr b5 (hdr3 (by omega) (hH i s hi hs')) ?_ (hT i s hi hs')
    rcases b3 with b | ⟨-, b, -⟩
    · omega
    · unfold Env.Live at b; omega
  have piece : ∀ b, FPiece M' P n b ↔ FPiece M P n b := by
    intro b
    unfold FPiece
    refine or_congr Iff.rfl (or_congr (exists_congr fun i => ?_) (exists_congr fun i => exists_congr fun s => ?_))
    · refine ⟨fun ⟨hi, hb⟩ => ⟨hi, ?_⟩, fun ⟨hi, hb⟩ => ⟨hi, ?_⟩⟩
      · rwa [(hA i hi).1, (hA i hi).2.1] at hb
      · rwa [(hA i hi).1, (hA i hi).2.1]
    · refine ⟨fun ⟨hi, hs', hb⟩ => ?_, fun ⟨hi, hs', hb⟩ => ?_⟩
      · rw [(hA i hi).1] at hb
        rw [(hA i hi).2.1] at hs'
        exact ⟨hi, hs', (hFF i s hi hs' b).1 hb⟩
      · refine ⟨hi, by rwa [(hA i hi).2.1], ?_⟩
        rw [(hA i hi).1]
        exact (hFF i s hi hs' b).2 hb
  refine ⟨⟨?_, fun i hi => ?_⟩, piece⟩
  · rcases hBF.1 with h | ⟨h, h', h''⟩
    · exact .inl h
    · exact .inr ⟨h, h', by omega⟩
  · refine ⟨vecT_keep (hBF.2 i hi).1 hN (hAw i hi), fun s hs' => ?_⟩
    rw [(hA i hi).1]
    rw [(hA i hi).2.1] at hs'
    have e := eH i s hi hs'
    have hBi := (hB i hi).resolve_left (by omega)
    have hlc := ((hBF.2 i hi).2 s hs').1.2.2
    exact ((hBF.2 i hi).2 s hs').keep hN (fun c h1' h2' => hH i s hi hs' c h1' h2')
      fun c h1' h2' => hT i s hi hs' c ⟨h1', by omega⟩

end

end Rv64mc.Proof.Bus.BusBalT

/-- info: 'Rv64mc.Proof.Bus.BusBalT.totalC'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalT.totalC'

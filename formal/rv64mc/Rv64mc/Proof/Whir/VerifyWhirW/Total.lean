/-
  Rv64mc.Proof.Whir.VerifyWhirW.Total

  `verify_whir::<verify_stacked_opening::{closure#1}>` (function 74) functionally, with no abort (`FnB`): its parts
  composed as `VerifyWhirB.total_of`, `level_okB` and `vloopB` compose their B twins. A level is `lvl_okF` (step 51),
  the round loop `rloopF`, `sn_okF` (`Subspace::new` and the branch), then `midF` (a non-final level, to the next
  level's head) or `fin7F` (the final one, to the exit). The level loop is `Total.loop` on `2^64 - lv`. The prologue
  (template steps 0 to 13) stores only into the frame, so the entry's transcript and root are kept to step 14, where
  `ent_okF` starts (`TranscriptAt.frameF`, `digest_keep`); `BasisOk` holds at the entry (`Pay.basisOk_of_pre`).

  ## Main results

  * `level_okF`, `vloopF`, `total`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.MidLevel
import Rv64mc.Proof.Whir.VerifyWhirW.Level
import Rv64mc.Proof.Whir.VerifyWhirW.RoundL
import Rv64mc.Proof.Whir.VerifyWhirW.MidLevel
import Rv64mc.Proof.Whir.VerifyWhirW.Fin
import Rv64mc.Proof.Whir.VerifyWhirW.Exit
import Rv64mc.Proof.Whir.VerifyWhirW.Pay

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Spec.Whir.StackedOpening (basisRust)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.VerifyWhirB (CtxB SaW AlW GoW PwW BmW RsW FhW GgW McW LOf)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **A level with values** (from the level loop's head at pc 102): the next level's head with `VInvF (lv + 1)` or
    the exit with `XF`. -/
theorem level_okF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need nA nH nN nG nP nS nM nE nSN nF nR nQ nW nK nAt nNe nB nX nRs nFr nGG nC nL nFE nSC nCat nI nEB nGW
      nML : Nat}
    (hnA : 704 + nA ≤ need) (hnH : 704 + nH ≤ need) (hnN : 704 + nN ≤ need) (hnG : 704 + nG ≤ need)
    (hnP : 704 + nP ≤ need) (hnS : 704 + nS ≤ need) (hnM : 704 + nM ≤ need) (hnE : 704 + nE ≤ need)
    (hnSN : 704 + nSN ≤ need) (hnF : 704 + nF ≤ need) (hnR : 704 + nR ≤ need) (hnQ : 704 + nQ ≤ need)
    (hnW : 704 + nW ≤ need) (hnK : 704 + nK ≤ need) (hnAt : 704 + nAt ≤ need) (hnNe : 704 + nNe ≤ need)
    (hnB : 704 + nB ≤ need) (hnX : 704 + nX ≤ need) (hnRs : 704 + nRs ≤ need) (hnFr : 704 + nFr ≤ need)
    (hnGG : 704 + nGG ≤ need) (hnC : 704 + nC ≤ need) (hnL : 704 + nL ≤ need) (hnFE : 704 + nFE ≤ need)
    (hnSC : 704 + nSC ≤ need) (hnCat : 704 + nCat ≤ need) (hnI : 704 + nI ≤ need) (hnEB : 704 + nEB ≤ need)
    (hnGW : 704 + nGW ≤ need) (hnML : 704 + nML ≤ need)
    (hal : AlW env p L.alloc.idx nA) (hhe : Aborts env p L.handleError.idx nH)
    (hns : NsF env p L.nextScalars.idx nN) (hgc : GcF env p L.grindCheck.idx nG)
    (hpb : Aborts env p L.panicBoundsCheck.idx nP) (hsa : SaW env p L.sample.idx nS)
    (hsv : Sample.spec env p L.sample.idx nS)
    (hmu : RingCoefficientsB.MulW env p L.mul.idx nM) (hgo : GoW env p L.rawVecE_GrowOne.idx nE)
    (hsn : SnF env p L.new.idx nSN) (hfh : FhW env p L.fromHalves.idx nF) (hro : RoF env p L.readOod.idx nR)
    (hsq : SqFE env p L.sampleQueries.idx nQ) (hpw : PwW env p L.powers.idx nW) (hmk : MkF env p L.merkle.idx nK)
    (hat : AtF env p L.«at».idx nAt) (hne : NeF env p L.novelEval.idx nNe) (hbm : BmW env p L.baseMul.idx nB)
    (her : ErF env p L.extRow.idx nX) (hres : RsW env p L.reserve.idx nRs) (hfr : FrF env p L.foldRow.idx nFr)
    (hggo : GgW env p L.rawVecGluedClaim_GrowOne.idx nGG) (hmc : McW env p L.memcpy.idx nC)
    (hlo : FeLoF env p L.closure0.idx nL) (hfe : FkFeF env p L.fromElemGlobal.idx nFE)
    (hsc : FkScF env p L.sumcheck.idx nSC) (hcat : FkCcF env p L.concat.idx nCat)
    (hsif : Aborts env p L.sliceIndexFail.idx nI) (heb : FkEbF env p L.closure1.idx nEB)
    (hgw : GwF env p L.evaluate.idx nGW) (hme : MeF env p L.multilinearEvalE.idx nML)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m)
    {t : Model.TState} {target : E} {root : List (BitVec 8)} {cs : List (Model.StackWeightRust × E)}
    {scales : List E} (hwp : StackedOpening.WhirPreAl env t target root cs scales regs m)
    (hbo : BasisOk cs scales (LOf regs)) {fp : Word} {N0 lv : Nat} {G : Option (Unit × Model.TState)}
    {cfg : Model.WhirConfigRust} (hcfg : Model.deriveConfigRust (LOf regs) (regs .x12).toNat = some cfg)
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hlv : ∀ R M, VInvF env ret top regs m fp N0 (lv + 1) G cfg (basisRust cs scales) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, VInvF env ret top regs m fp N0 lv G cfg (basisRust cs scales) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩ := by
  have ht0 : TranscriptAt env m (regs .x10) t := hwp.1.1.1
  have haf := sn_okF env p i L hp hL hnSN hsn hstk h16 hW hre hpre hcfg
    (fin7F env p i L hp hL hnN hnG hnQ hnP hnK hnL hnFr hnAt hnNe hnFE hnSC hnCat hnI hnEB hnGW hnML hnM hns hgc
      hsq hpb hmk hlo hfr hat hne hfe hsc hcat hsif heb hgw hme hmu hstk h16 hW hre hpre hCB hcfg hwp hbo hexit fp N0
      lv)
    (midF env p i L hp hL hnA hnH hnN hnG hnP hnS hnM hnF hnR hnQ hnW hnK hnAt hnNe hnB hnX hnRs hnFr hnGG hnC hal
      hhe hns hgc hpb hsa hsv hmu hfh hro hsq hpw hmk hat hne hbm her hres hfr hggo hmc hstk h16 hW hre hpre hCB ht0
      hcfg hexit hlv)
  exact lvl_okF env p i L hp hL hnA hnH hal hhe hstk h16 hW hre hpre hcfg
    (fun R M h => rloopF env p i L hp hL hnN hnG hnP hnS hnM hnE hns hgc hpb hsa hsv hmu hgo hstk h16 hW hre hpre
      hCB ht0 hexit haf 0 R M h)

/-- **The level loop with values**: from its head at any level with `VInvF`, by `Total.loop` on `2^64 - lv`; each
    level is `level_okF`. -/
theorem vloopF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need nA nH nN nG nP nS nM nE nSN nF nR nQ nW nK nAt nNe nB nX nRs nFr nGG nC nL nFE nSC nCat nI nEB nGW
      nML : Nat}
    (hnA : 704 + nA ≤ need) (hnH : 704 + nH ≤ need) (hnN : 704 + nN ≤ need) (hnG : 704 + nG ≤ need)
    (hnP : 704 + nP ≤ need) (hnS : 704 + nS ≤ need) (hnM : 704 + nM ≤ need) (hnE : 704 + nE ≤ need)
    (hnSN : 704 + nSN ≤ need) (hnF : 704 + nF ≤ need) (hnR : 704 + nR ≤ need) (hnQ : 704 + nQ ≤ need)
    (hnW : 704 + nW ≤ need) (hnK : 704 + nK ≤ need) (hnAt : 704 + nAt ≤ need) (hnNe : 704 + nNe ≤ need)
    (hnB : 704 + nB ≤ need) (hnX : 704 + nX ≤ need) (hnRs : 704 + nRs ≤ need) (hnFr : 704 + nFr ≤ need)
    (hnGG : 704 + nGG ≤ need) (hnC : 704 + nC ≤ need) (hnL : 704 + nL ≤ need) (hnFE : 704 + nFE ≤ need)
    (hnSC : 704 + nSC ≤ need) (hnCat : 704 + nCat ≤ need) (hnI : 704 + nI ≤ need) (hnEB : 704 + nEB ≤ need)
    (hnGW : 704 + nGW ≤ need) (hnML : 704 + nML ≤ need)
    (hal : AlW env p L.alloc.idx nA) (hhe : Aborts env p L.handleError.idx nH)
    (hns : NsF env p L.nextScalars.idx nN) (hgc : GcF env p L.grindCheck.idx nG)
    (hpb : Aborts env p L.panicBoundsCheck.idx nP) (hsa : SaW env p L.sample.idx nS)
    (hsv : Sample.spec env p L.sample.idx nS)
    (hmu : RingCoefficientsB.MulW env p L.mul.idx nM) (hgo : GoW env p L.rawVecE_GrowOne.idx nE)
    (hsn : SnF env p L.new.idx nSN) (hfh : FhW env p L.fromHalves.idx nF) (hro : RoF env p L.readOod.idx nR)
    (hsq : SqFE env p L.sampleQueries.idx nQ) (hpw : PwW env p L.powers.idx nW) (hmk : MkF env p L.merkle.idx nK)
    (hat : AtF env p L.«at».idx nAt) (hne : NeF env p L.novelEval.idx nNe) (hbm : BmW env p L.baseMul.idx nB)
    (her : ErF env p L.extRow.idx nX) (hres : RsW env p L.reserve.idx nRs) (hfr : FrF env p L.foldRow.idx nFr)
    (hggo : GgW env p L.rawVecGluedClaim_GrowOne.idx nGG) (hmc : McW env p L.memcpy.idx nC)
    (hlo : FeLoF env p L.closure0.idx nL) (hfe : FkFeF env p L.fromElemGlobal.idx nFE)
    (hsc : FkScF env p L.sumcheck.idx nSC) (hcat : FkCcF env p L.concat.idx nCat)
    (hsif : Aborts env p L.sliceIndexFail.idx nI) (heb : FkEbF env p L.closure1.idx nEB)
    (hgw : GwF env p L.evaluate.idx nGW) (hme : MeF env p L.multilinearEvalE.idx nML)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m)
    {t : Model.TState} {target : E} {root : List (BitVec 8)} {cs : List (Model.StackWeightRust × E)}
    {scales : List E} (hwp : StackedOpening.WhirPreAl env t target root cs scales regs m)
    (hbo : BasisOk cs scales (LOf regs)) {fp : Word} {N0 : Nat} {G : Option (Unit × Model.TState)}
    {cfg : Model.WhirConfigRust} (hcfg : Model.deriveConfigRust (LOf regs) (regs .x12).toNat = some cfg)
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩) :
    ∀ lv R M, VInvF env ret top regs m fp N0 lv G cfg (basisRust cs scales) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩ := by
  have key := Total.loop (I := rvIsa)
    (fun k R M => ∃ lv, VInvF env ret top regs m fp N0 lv G cfg (basisRust cs scales) R M ∧ k = 2 ^ 64 - lv)
    fun k R M ⟨lv, hV, hk⟩ ih => by
      have hlt : lv < 2 ^ 64 := lt_of_lt_of_le hV.1.1.2.2.2.2.2.2.1 (BitVec.isLt _).le
      exact level_okF env p i L hp hL hnA hnH hnN hnG hnP hnS hnM hnE hnSN hnF hnR hnQ hnW hnK hnAt hnNe hnB hnX
        hnRs hnFr hnGG hnC hnL hnFE hnSC hnCat hnI hnEB hnGW hnML hal hhe hns hgc hpb hsa hsv hmu hgo hsn hfh hro
        hsq hpw hmk hat hne hbm her hres hfr hggo hmc hlo hfe hsc hcat hsif heb hgw hme hstk h16 hW hre hpre hCB
        hwp hbo hcfg hexit (fun R' M' h => ih _ R' M' (by omega) ⟨lv + 1, h, rfl⟩) R M hV
  exact fun lv R M h => key _ R M ⟨lv, h, rfl⟩

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

-- Raised: `total_of`'s prologue run with the entry's transcript and root carried to step 14 (measured with
-- `#count_heartbeats`, set at about 1.5x).
set_option maxHeartbeats 430000 in
set_option rv_sym.heap true in
/-- **`verify_whir::<verify_stacked_opening::{closure#1}>` functionally, with no abort**, given its callees'
    contracts with values and no abort: the prologue, `ent_okF` with the exit `exit_okF` and the level loop
    `vloopF` at level `0`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need nD nA nH nN nG nP nS nM nE nSN nF nR nQ nW nK nAt nNe nB nX nRs nFr nGG nC nL nFE nSC nCat nI nEB nGW
      nML : Nat} (hnD : 704 + nD ≤ need)
    (hnA : 704 + nA ≤ need) (hnH : 704 + nH ≤ need) (hnN : 704 + nN ≤ need) (hnG : 704 + nG ≤ need)
    (hnP : 704 + nP ≤ need) (hnS : 704 + nS ≤ need) (hnM : 704 + nM ≤ need) (hnE : 704 + nE ≤ need)
    (hnSN : 704 + nSN ≤ need) (hnF : 704 + nF ≤ need) (hnR : 704 + nR ≤ need) (hnQ : 704 + nQ ≤ need)
    (hnW : 704 + nW ≤ need) (hnK : 704 + nK ≤ need) (hnAt : 704 + nAt ≤ need) (hnNe : 704 + nNe ≤ need)
    (hnB : 704 + nB ≤ need) (hnX : 704 + nX ≤ need) (hnRs : 704 + nRs ≤ need) (hnFr : 704 + nFr ≤ need)
    (hnGG : 704 + nGG ≤ need) (hnC : 704 + nC ≤ need) (hnL : 704 + nL ≤ need) (hnFE : 704 + nFE ≤ need)
    (hnSC : 704 + nSC ≤ need) (hnCat : 704 + nCat ≤ need) (hnI : 704 + nI ≤ need) (hnEB : 704 + nEB ≤ need)
    (hnGW : 704 + nGW ≤ need) (hnML : 704 + nML ≤ need)
    (hdc : DcF env p L.deriveConfig.idx nD)
    (hal : AlW env p L.alloc.idx nA) (hhe : Aborts env p L.handleError.idx nH)
    (hns : NsF env p L.nextScalars.idx nN) (hgc : GcF env p L.grindCheck.idx nG)
    (hpb : Aborts env p L.panicBoundsCheck.idx nP) (hsa : SaW env p L.sample.idx nS)
    (hsv : Sample.spec env p L.sample.idx nS)
    (hmu : RingCoefficientsB.MulW env p L.mul.idx nM) (hgo : GoW env p L.rawVecE_GrowOne.idx nE)
    (hsn : SnF env p L.new.idx nSN) (hfh : FhW env p L.fromHalves.idx nF) (hro : RoF env p L.readOod.idx nR)
    (hsq : SqFE env p L.sampleQueries.idx nQ) (hpw : PwW env p L.powers.idx nW) (hmk : MkF env p L.merkle.idx nK)
    (hat : AtF env p L.«at».idx nAt) (hne : NeF env p L.novelEval.idx nNe) (hbm : BmW env p L.baseMul.idx nB)
    (her : ErF env p L.extRow.idx nX) (hres : RsW env p L.reserve.idx nRs) (hfr : FrF env p L.foldRow.idx nFr)
    (hggo : GgW env p L.rawVecGluedClaim_GrowOne.idx nGG) (hmc : McW env p L.memcpy.idx nC)
    (hlo : FeLoF env p L.closure0.idx nL) (hfe : FkFeF env p L.fromElemGlobal.idx nFE)
    (hsc : FkScF env p L.sumcheck.idx nSC) (hcat : FkCcF env p L.concat.idx nCat)
    (hsif : Aborts env p L.sliceIndexFail.idx nI) (heb : FkEbF env p L.closure1.idx nEB)
    (hgw : GwF env p L.evaluate.idx nGW) (hme : MeF env p L.multilinearEvalE.idx nML) :
    FnB env p i need := by
  intro t target root cs scales Q ret top rest regs m hpre hstop hk
  obtain ⟨⟨⟨hra, hsp⟩, hstk, hst, hnx, ⟨⟨hP, hCB⟩, hWA⟩, h16⟩, hW⟩ := hpre
  have hbo := basisOk_of_pre ⟨hP, hCB⟩ hWA
  obtain ⟨hT, hIF, hps, h13, h14, hD, hIR, -⟩ := hWA.1.1
  have hP' := PLift.up hP
  have hCB' := PLift.up hCB
  have hWA' := PLift.up hWA
  have hT' := PLift.up (And.intro hT (And.intro hD (And.intro hIF hIR)))
  clear hP hCB hWA hT hD hIF hIR
  have hE : regs .x1 = ret ∧ regs .x2 = top := ⟨hra, hsp⟩
  rv_introT hE
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  rv_symT hp stop [28] with [hL, hlim]
  have hP := hP'.down
  have hCB := hCB'.down
  have hWA := hWA'.down
  obtain ⟨hT, hD, hIF, hIR⟩ := hT'.down
  have hO : OwnedT env m top (regs .x10) := hsp ▸ hP.2.1
  have hex := exit_okF env p i L hp rfl hk hstk (by omega) h16 hW hsp
  refine ent_okF env p i L hp hL hnD hdc hstk h16 hW hsp hP rfl rfl h13 h14 (hsp ▸ hps) hex
    (fun cfg hcfg fp N0 => vloopF env p i L hp hL hnA hnH hnN hnG hnP hnS hnM hnE hnSN hnF hnR hnQ hnW hnK hnAt
      hnNe hnB hnX hnRs hnFr hnGG hnC hnL hnFE hnSC hnCat hnI hnEB hnGW hnML hal hhe hns hgc hpb hsa hsv hmu hgo
      hsn hfh hro hsq hpw hmk hat hne hbm her hres hfr hggo hmc hlo hfe hsc hcat hsif heb hgw hme hstk h16 hW hsp
      hP hCB hWA hbo hcfg hex 0) _ _
    ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩ ?_ ?_
  iterate 11 · rv_closeT
  · simp only [Runtime.SavedT.Saved]
    simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
  · exact (hP.1.frameF hO (by rv_closeT) hnx (by omega)).1
  · exact (hP.1.frameF hO (by rv_closeT) hnx (by omega)).2.1
  · exact (hP.1.frameF hO (by rv_closeT) hnx (by omega)).2.2
  · have htr : top.toNat ≤ (regs .x10).toNat := hsp ▸ hP.2.2.1
    have g := hCB.gr
    unfold Ground at g ⊢
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]
    exact g
  · have f := hCB.fit
    unfold Fits at f
    repeat rw [Env.next_setMem_stack (by tn)]
    exact f
  · rw [hsp] at hIF hps
    refine hT.frameF ?_ hnx (by omega) hIF ?_
    · repeat' (first | exact Env.Frame.refl hnx | refine VerifyWhirT.fr_store ?_ ?_ ?_)
      all_goals tn
    · unfold ProofSafe proofAddr at hps
      exact hps
  · rw [hsp] at hIR
    refine Transcript.digest_keep hD fun y h1 h2 => ?_
    rw [toNat_alignToDword] at h1
    have := hIR.1
    repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by tn))]

end Rv64mc.Proof.Whir.VerifyWhirW

/-- info: 'Rv64mc.Proof.Whir.VerifyWhirW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.VerifyWhirW.total

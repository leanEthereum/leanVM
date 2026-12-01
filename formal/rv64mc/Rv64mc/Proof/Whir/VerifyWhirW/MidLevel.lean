/-
  Rv64mc.Proof.Whir.VerifyWhirW.MidLevel

  A non-final level of `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof after `Subspace::new`,
  the F parts composed as `VerifyWhirB.level_okB` composes its B twins: from `MidDefs.BMF` (step 260) through
  `next_scalars(2)`, the next root, `next_scalars(F)` (`MidA`), `read_ood`, the grind, `sample_queries`, the sample,
  `powers`, `merkle` (`MidD`, `MidG`), the query loop (`MidI`, `MidS`) and the glued pushes (`MidT2`, `MidT3`) to the
  next level's head with `VInvF (lv + 1)`, or the exit with `XF`.

  ## Main results

  * `midF`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.MidLevel
import Rv64mc.Proof.Whir.VerifyWhirW.MidA
import Rv64mc.Proof.Whir.VerifyWhirW.MidG
import Rv64mc.Proof.Whir.VerifyWhirW.MidS
import Rv64mc.Proof.Whir.VerifyWhirW.MidT2
import Rv64mc.Proof.Whir.VerifyWhirW.MidT3

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirB (CtxB SaW PwW BmW AlW RsW FhW GgW McW LOf)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **A non-final level with values from `Subspace::new` on** (from pc 520): the next level's head with
    `VInvF (lv + 1)`, or the exit with `XF`. -/
theorem midF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need nA nH nN nG nP nS nM nF nR nQ nW nK nAt nNe nB nX nRs nFr nGG nC : Nat}
    (hnA : 704 + nA ≤ need) (hnH : 704 + nH ≤ need) (hnN : 704 + nN ≤ need) (hnG : 704 + nG ≤ need)
    (hnP : 704 + nP ≤ need) (hnS : 704 + nS ≤ need) (hnM : 704 + nM ≤ need)
    (hnF : 704 + nF ≤ need) (hnR : 704 + nR ≤ need) (hnQ : 704 + nQ ≤ need)
    (hnW : 704 + nW ≤ need) (hnK : 704 + nK ≤ need) (hnAt : 704 + nAt ≤ need) (hnNe : 704 + nNe ≤ need)
    (hnB : 704 + nB ≤ need) (hnX : 704 + nX ≤ need) (hnRs : 704 + nRs ≤ need) (hnFr : 704 + nFr ≤ need)
    (hnGG : 704 + nGG ≤ need) (hnC : 704 + nC ≤ need)
    (hal : AlW env p L.alloc.idx nA) (hhe : Aborts env p L.handleError.idx nH)
    (hns : NsF env p L.nextScalars.idx nN) (hgc : GcF env p L.grindCheck.idx nG)
    (hpb : Aborts env p L.panicBoundsCheck.idx nP) (hsa : SaW env p L.sample.idx nS)
    (hsv : Sample.spec env p L.sample.idx nS)
    (hmu : RingCoefficientsB.MulW env p L.mul.idx nM)
    (hfh : FhW env p L.fromHalves.idx nF) (hro : RoF env p L.readOod.idx nR)
    (hsq : SqFE env p L.sampleQueries.idx nQ) (hpw : PwW env p L.powers.idx nW) (hmk : MkF env p L.merkle.idx nK)
    (hat : AtF env p L.«at».idx nAt) (hne : NeF env p L.novelEval.idx nNe) (hbm : BmW env p L.baseMul.idx nB)
    (her : ErF env p L.extRow.idx nX) (hres : RsW env p L.reserve.idx nRs) (hfr : FrF env p L.foldRow.idx nFr)
    (hggo : GgW env p L.rawVecGluedClaim_GrowOne.idx nGG) (hmc : McW env p L.memcpy.idx nC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {t0 : Model.TState}
    (ht0 : TranscriptAt env m (regs .x10) t0) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hcfg : Model.deriveConfigRust (LOf regs) (regs .x12).toNat = some cfg)
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hlv : ∀ R M, VInvF env ret top regs m fp N0 (lv + 1) G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩) :
    ∀ R X, BMF env ret top regs m fp N0 lv G cfg basis R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 520, ret, top⟩ :: rest, R, X⟩ := by
  have h704 : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hqe := gl1_okF env p i L hp hL hnM hnGG hmu hggo hstk h16 hW hre hpre
    (p1_okF env p i L hp hL h704 h16 hW hre hpre ht0
      (p2_okF env p i L hp hL hnM hnGG hmu hggo hstk h16 hW hre hpre
        (p3_okF env p i L hp hL h704 h16 hW hre hpre ht0
          (le_okF env p i L hp hL hnC hmc hstk h16 hW hre hpre hcfg hexit hlv))))
  have hql := qloopF env p i L hp hL hnAt hnNe hnB hnP hnX hnA hnH hnRs hnFr hnM hat hne hbm hpb her hal hhe
    hres hfr hmu hstk h16 hW hre hpre hqe
  intro R X h
  have hl1 := VerifyWhirB.nf_of_ne h.1.1 h.1.2
  exact ns1_okF env p i L hp hL hnN hns hstk h16 hW hre hpre hCB
    (fh_okF env p i L hp hL hnF hnP hfh hpb hstk h16 hW hre hpre hexit
      (ns3_okF env p i L hp hL hnN hns hstk h16 hW hre hpre hCB
        (ro_okF env p i L hp hL hnR hro hstk h16 hW hre hpre hCB hl1 hexit
          (gc1_okF env p i L hp hL hnG hgc hstk h16 hW hre hpre hCB hexit
            (sq_okF env p i L hp hL hnQ hnP hsq hpb hstk h16 hW hre hpre hCB hcfg hexit
              (pw_okF env p i L hp hL hnS hnW hsa hsv hpw hstk h16 hW hre hpre hexit
                (mk_okF env p i L hp hL hnK hmk hstk h16 hW hre hpre hCB
                  (qs_okF env p i L hp hL h704 h16 hW hre hpre ht0 hexit (fun nw wp => hql 0 nw wp) hqe))))))))
    R X h

end Rv64mc.Proof.Whir.VerifyWhirW

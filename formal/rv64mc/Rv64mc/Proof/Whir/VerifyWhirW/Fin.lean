/-
  Rv64mc.Proof.Whir.VerifyWhirW.Fin

  The final level of `verify_whir::<verify_stacked_opening::{closure#1}>`'s functional proof, its F parts composed as
  `VerifyWhirB.fin7B` composes its B twins: `FinA`, `FinA2` (`next_scalars`, `grind_check`, `sample_queries`,
  `merkle`), `FinE` to `FinE3` (the checked query loop), `FinK` to `FinK3` (`vec![None; mu]`, `sumcheck`, the two
  `concat`s, `evaluate_basis`), `FinP`, `FinP2` (the glued loop, the final evaluation). The final level is
  `lv + 1 = levels` (`VerifyWhirB.fin_last`).

  ## Main results

  * `fin7F`: from `MidDefs.BFF` (step 649) to the exit with `XF`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.Fin
import Rv64mc.Proof.Whir.VerifyWhirW.FinA2
import Rv64mc.Proof.Whir.VerifyWhirW.FinE3
import Rv64mc.Proof.Whir.VerifyWhirW.FinK3
import Rv64mc.Proof.Whir.VerifyWhirW.FinP2

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime Rv64mc.Spec.Whir
open Rv64mc.Spec.Whir.StackedOpening (basisRust)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Whir.VerifyWhirB (CtxB LOf)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **The final level with values** (from pc 1298): the exit with `XF`, the run's verdict. -/
theorem fin7F (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need needN needG needS needP needM needL needF needA needV needFE needSC needC needI needB needW
      needML needE : Nat}
    (hnN : 704 + needN ≤ need) (hnG : 704 + needG ≤ need) (hnS : 704 + needS ≤ need) (hnP : 704 + needP ≤ need)
    (hnM : 704 + needM ≤ need) (hnL : 704 + needL ≤ need) (hnF : 704 + needF ≤ need) (hnA : 704 + needA ≤ need)
    (hnV : 704 + needV ≤ need) (hnFE : 704 + needFE ≤ need) (hnSC : 704 + needSC ≤ need)
    (hnC : 704 + needC ≤ need) (hnI : 704 + needI ≤ need) (hnB : 704 + needB ≤ need) (hnW : 704 + needW ≤ need)
    (hnML : 704 + needML ≤ need) (hnE : 704 + needE ≤ need)
    (hns : NsF env p L.nextScalars.idx needN) (hgc : GcF env p L.grindCheck.idx needG)
    (hsq : SqFE env p L.sampleQueries.idx needS) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hmk : MkF env p L.merkle.idx needM) (hlo : FeLoF env p L.closure0.idx needL)
    (hfr : FrF env p L.foldRow.idx needF) (hat : AtF env p L.«at».idx needA) (hne : NeF env p L.novelEval.idx needV)
    (hfe : FkFeF env p L.fromElemGlobal.idx needFE) (hsc : FkScF env p L.sumcheck.idx needSC)
    (hcat : FkCcF env p L.concat.idx needC) (hsif : Aborts env p L.sliceIndexFail.idx needI)
    (heb : FkEbF env p L.closure1.idx needB) (hgw : GwF env p L.evaluate.idx needW)
    (hme : MeF env p L.multilinearEvalE.idx needML) (hmul : RingCoefficientsB.MulW env p L.mul.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m)
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {t : Model.TState} {target : E}
    {root : List (BitVec 8)} {cs : List (Model.StackWeightRust × E)} {scales : List E}
    (hcfg : Model.deriveConfigRust (LOf regs) (regs .x12).toNat = some cfg)
    (hwp : StackedOpening.WhirPreAl env t target root cs scales regs m) (hbo : BasisOk cs scales (LOf regs))
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩) (fp : Word) (N0 lv : Nat) :
    ∀ R X, BFF env ret top regs m fp N0 lv G cfg (basisRust cs scales) R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, X⟩ := by
  intro R X h
  have hlast := VerifyWhirB.fin_last h.1.1 h.1.2
  have hfin := f17_okF env p i L hp hL hnML hnI hnE hme hsif hmul hstk h16 hW hre hpre hexit (lv := lv) (cfg := cfg)
    (basis := basisRust cs scales)
  have hpast := f10_okF env p i L hp hL hnFE hfe hstk h16 hW hre hpre (fp := fp) (N0 := N0)
    (f11_okF env p i L hp hL hnSC hsc hstk h16 hW hre hpre hCB
      (f12_okF env p i L hp hL hnC hcat hstk h16 hW hre hpre hexit
        (f13_okF env p i L hp hL hnC hnI hcat hsif hstk h16 hW hre hpre hcfg
          (f14_okF env p i L hp hL hnB heb hstk h16 hW hre hpre hCB hwp hbo
            (gloopF env p i L hp hL hnW hnI hnE hgw hsif hmul hstk h16 hW hre hpre hlast hexit hfin) hfin))))
  exact f1_okF env p i L hp hL hnN hns hstk h16 hW hre hpre hCB
    (f2_okF env p i L hp hL hnG hgc hstk h16 hW hre hpre hCB hexit
      (f3_okF env p i L hp hL hnS hnP hsq hpb hstk h16 hW hre hpre hCB hcfg hexit
        (f4_okF env p i L hp hL hnM hmk hstk h16 hW hre hpre hCB hexit
          (f5_okF env p i L hp hL (by omega) h16 hW hre hpre hexit
            (fqloopF env p i L hp hL hnL hnF hnA hnV hlo hfr hat hne hstk h16 hW hre hpre hlast hexit hpast)
            hpast)))) R X h

end Rv64mc.Proof.Whir.VerifyWhirW

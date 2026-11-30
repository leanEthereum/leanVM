/-
  Rv64mc.Proof.Whir.VerifyWhirB.Fin

  The final level of `verify_whir::<verify_stacked_opening::{closure#1}>` with no abort (`VerifyWhirT.fin7`'s), its
  parts composed: `FinAB` (`next_scalars`, `grind_check`, `sample_queries`, `merkle`), `FinEB` (the checked query
  loop), `FinKB` (`vec![None; mu]`, `sumcheck`, the two `concat`s, `evaluate_basis`), `FinPB` (the glued loop, the
  final evaluation). The final level is `lv + 1 = levels` (`fin_last`, from the final-level test).

  ## Main results

  * `fin7B`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.FinAB
import Rv64mc.Proof.Whir.VerifyWhirB.FinEB
import Rv64mc.Proof.Whir.VerifyWhirB.FinKB
import Rv64mc.Proof.Whir.VerifyWhirB.FinPB

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **The final level with no abort**: from `BInvB … finK` at the final level (pc 1298) to the exit (pc 1250), given
    its callees' no-abort contracts and the exit's continuation. -/
theorem fin7B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needG needS needP needM needL needF needA needV needFE needSC needC needI needB needW
      needML needE : Nat}
    (hnN : 704 + needN ≤ need) (hnG : 704 + needG ≤ need) (hnS : 704 + needS ≤ need) (hnP : 704 + needP ≤ need)
    (hnM : 704 + needM ≤ need) (hnL : 704 + needL ≤ need) (hnF : 704 + needF ≤ need) (hnA : 704 + needA ≤ need)
    (hnV : 704 + needV ≤ need) (hnFE : 704 + needFE ≤ need) (hnSC : 704 + needSC ≤ need)
    (hnC : 704 + needC ≤ need) (hnI : 704 + needI ≤ need) (hnB : 704 + needB ≤ need) (hnW : 704 + needW ≤ need)
    (hnML : 704 + needML ≤ need) (hnE : 704 + needE ≤ need)
    (hns : NsW env p L.nextScalars.idx needN) (hgc : GcW env p L.grindCheck.idx needG)
    (hsq : SqW env p L.sampleQueries.idx needS) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hmk : MkW env p L.merkle.idx needM) (hlo : LoW env p L.closure0.idx needL)
    (hfr : FrW env p L.foldRow.idx needF) (hat : AtW env p L.«at».idx needA) (hne : NeW env p L.novelEval.idx needV)
    (hfe : FeW env p L.fromElemGlobal.idx needFE) (hsc : ScW env p L.sumcheck.idx needSC)
    (hcat : CcW env p L.concat.idx needC) (hsif : Aborts env p L.sliceIndexFail.idx needI)
    (heb : EbW env p L.closure1.idx needB) (hgw : GwW env p L.evaluate.idx needW)
    (hme : MeW env p L.multilinearEvalE.idx needML) (hmul : RingCoefficientsB.MulW env p L.mul.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m)
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ VerifyWhirT.BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩) (fp : Word) (N0 lv : Nat) :
    ∀ R X, BInvB env ret top regs m fp N0 lv (finK regs m lv) R X ∧
      X.getMem (top + 18446744073709551152#64) = X.getMem (top + 18446744073709551128#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, X⟩ := by
  intro R X h
  have hlast := fin_last h.1 h.2
  have hfin := f17_okB env p i L hp hL hnML hnI hnE hme hsif hmul hstk h16 hW hre hpre hexit (lv := lv)
  have hpast := f10_okB env p i L hp hL hnFE hfe hstk h16 hW hre hpre (fp := fp) (N0 := N0)
    (f11_okB env p i L hp hL hnSC hsc hstk h16 hW hre hpre hCB
      (f12_okB env p i L hp hL hnC hcat hstk h16 hW hre hpre hexit
        (f13_okB env p i L hp hL hnC hnI hcat hsif hstk h16 hW hre hpre
          (f14_okB env p i L hp hL hnB heb hstk h16 hW hre hpre hCB
            (gloopB env p i L hp hL hnW hnI hnE hgw hsif hmul hstk h16 hW hre hpre hlast hexit hfin) hfin))))
  exact f1_okB env p i L hp hL hnN hns hstk h16 hW hre hpre hCB
    (f2_okB env p i L hp hL hnG hgc hstk h16 hW hre hpre hCB hexit
      (f3_okB env p i L hp hL hnS hnP hsq hpb hstk h16 hW hre hpre hCB hexit
        (f4_okB env p i L hp hL hnM hmk hstk h16 hW hre hpre hCB hexit
          (f5_okB env p i L hp hL (by omega) h16 hW hre hpre hexit
            (fqloopB env p i L hp hL hnL hnF hnA hnV hlo hfr hat hne hstk h16 hW hre hpre hlast hexit hpast)
            hpast)))) R X h

end Rv64mc.Proof.Whir.VerifyWhirB

/-
  Rv64mc.Proof.Whir.VerifyWhirB.MidLevel

  A level of `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort proof (`VerifyWhirT.level_ok`'s): the
  level's start, the round loop, `Subspace::new`, and at a non-final level `next_scalars(2)` to `merkle`, the query
  loop, the two glued pushes and the back edge to the next level's head; the final level's continuation is given.
  The non-final branch is taken exactly where `lv + 1` is below the levels' count (`nf_of_ne`).

  ## Main results

  * `nf_of_ne`, `level_okB`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.RoundL
import Rv64mc.Proof.Whir.VerifyWhirB.MidA
import Rv64mc.Proof.Whir.VerifyWhirB.MidD
import Rv64mc.Proof.Whir.VerifyWhirB.MidG
import Rv64mc.Proof.Whir.VerifyWhirB.MidS
import Rv64mc.Proof.Whir.VerifyWhirB.MidT

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **The non-final branch is a non-final level**: the level word differs from the last level's index. -/
theorem nf_of_ne {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {fp : Word} {N0 lv k : Nat}
    {R : Reg → Word} {X : MachineState} (h : BInvB env ret top regs m fp N0 lv k R X)
    (hne : X.getMem (top + 18446744073709551152#64) ≠ X.getMem (top + 18446744073709551128#64)) :
    lv + 1 < (foldsOf (LOf regs)).length := by
  obtain ⟨hBI, hXL, -⟩ := h
  have hLv := hBI.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, -, hl, -, -, -, h128⟩ := xl_get hXL
  have h152 := hLv.w.1
  have hlen := DeriveConfigW.length_foldsOf (LOf regs)
  have hQ := hLv.w.2.2.2.2.2.2.2.1
  have hadm := DeriveConfigW.adm hQ
  change lv < (foldsOf (regs .x11).toNat).length at hl
  refine Nat.lt_of_le_of_ne hl fun he => hne ?_
  rw [h152, h128, ← he]
  rfl

/-- **A level with no abort** (from the level loop's head at pc 102): the next level's head with `VInvB (lv + 1)`, the
    exit on an error, or the final level's code (pc 1298) with `BInvB … finK` and the final-level test. -/
theorem level_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p)
    {need nA nH nN nG nP nS nM nE nSN nF nR nQ nW nK nAt nNe nB nX nRs nFr nGG nC : Nat}
    (hnA : 704 + nA ≤ need) (hnH : 704 + nH ≤ need) (hnN : 704 + nN ≤ need) (hnG : 704 + nG ≤ need)
    (hnP : 704 + nP ≤ need) (hnS : 704 + nS ≤ need) (hnM : 704 + nM ≤ need) (hnE : 704 + nE ≤ need)
    (hnSN : 704 + nSN ≤ need) (hnF : 704 + nF ≤ need) (hnR : 704 + nR ≤ need) (hnQ : 704 + nQ ≤ need)
    (hnW : 704 + nW ≤ need) (hnK : 704 + nK ≤ need) (hnAt : 704 + nAt ≤ need) (hnNe : 704 + nNe ≤ need)
    (hnB : 704 + nB ≤ need) (hnX : 704 + nX ≤ need) (hnRs : 704 + nRs ≤ need) (hnFr : 704 + nFr ≤ need)
    (hnGG : 704 + nGG ≤ need) (hnC : 704 + nC ≤ need)
    (hal : AlW env p L.alloc.idx nA) (hhe : Aborts env p L.handleError.idx nH)
    (hns : NsW env p L.nextScalars.idx nN) (hgc : GcW env p L.grindCheck.idx nG)
    (hpb : Aborts env p L.panicBoundsCheck.idx nP) (hsa : SaW env p L.sample.idx nS)
    (hmu : RingCoefficientsB.MulW env p L.mul.idx nM) (hgo : GoW env p L.rawVecE_GrowOne.idx nE)
    (hsn : SnW env p L.new.idx nSN) (hfh : FhW env p L.fromHalves.idx nF) (hro : RoW env p L.readOod.idx nR)
    (hsq : SqW env p L.sampleQueries.idx nQ) (hpw : PwW env p L.powers.idx nW) (hmk : MkW env p L.merkle.idx nK)
    (hat : AtW env p L.«at».idx nAt) (hne : NeW env p L.novelEval.idx nNe) (hbm : BmW env p L.baseMul.idx nB)
    (her : ErW env p L.extRow.idx nX) (hres : RsW env p L.reserve.idx nRs) (hfr : FrW env p L.foldRow.idx nFr)
    (hggo : GgW env p L.rawVecGluedClaim_GrowOne.idx nGG) (hmc : McW env p L.memcpy.idx nC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ VerifyWhirT.BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hlv : ∀ R M, VInvB env ret top regs m fp N0 (lv + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R X, BInvB env ret top regs m fp N0 lv (finK regs m lv) R X ∧
      X.getMem (top + 18446744073709551152#64) = X.getMem (top + 18446744073709551128#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, X⟩) :
    ∀ R M, VInvB env ret top regs m fp N0 lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩ := by
  have h704 : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hqe := gl1_okB env p i L hp hL hnM hnGG hmu hggo hstk h16 hW hre hpre
    (p1_okB env p i L hp hL h704 h16 hW hre hpre
      (p2_okB env p i L hp hL hnM hnGG hmu hggo hstk h16 hW hre hpre
        (p3_okB env p i L hp hL h704 h16 hW hre hpre
          (le_okB env p i L hp hL hnC hmc hstk h16 hW hre hpre hexit hlv))))
  have hql := qloopB env p i L hp hL hnAt hnNe hnB hnP hnX hnA hnH hnRs hnFr hnM hat hne hbm hpb her hal hhe
    hres hfr hmu hstk h16 hW hre hpre hqe
  have hnf : ∀ R X, BInvB env ret top regs m fp N0 lv (midK regs m lv) R X ∧
      X.getMem (top + 18446744073709551152#64) ≠ X.getMem (top + 18446744073709551128#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 520, ret, top⟩ :: rest, R, X⟩ := fun R X h => by
    have hl1 := nf_of_ne h.1 h.2
    exact ns1_okB env p i L hp hL hnN hns hstk h16 hW hre hpre hCB
      (fh_okB env p i L hp hL hnF hnP hfh hpb hstk h16 hW hre hpre hexit
        (ns3_okB env p i L hp hL hnN hns hstk h16 hW hre hpre hCB
          (ro_okB env p i L hp hL hnR hro hstk h16 hW hre hpre hCB hl1 hexit
            (gc1_okB env p i L hp hL hnG hgc hstk h16 hW hre hpre hCB hexit
              (sq_okB env p i L hp hL hnQ hnP hsq hpb hstk h16 hW hre hpre hCB hexit
                (pw_okB env p i L hp hL hnS hnW hsa hpw hstk h16 hW hre hpre hexit
                  (mk_okB env p i L hp hL hnK hmk hstk h16 hW hre hpre hCB
                    (qs_okB env p i L hp hL h704 h16 hW hre hpre hexit hql hqe)))))))) R X h
  have haf := sn_okB env p i L hp hL hnSN hsn hstk h16 hW hre hpre hfin hnf
  exact lvl_okB env p i L hp hL hnA hnH hal hhe hstk h16 hW hre hpre
    (fun R M h => rloopB env p i L hp hL hnN hnG hnP hnS hnM hnE hns hgc hpb hsa hmu hgo hstk h16 hW hre hpre hCB
      hexit haf 0 R M h)

end Rv64mc.Proof.Whir.VerifyWhirB

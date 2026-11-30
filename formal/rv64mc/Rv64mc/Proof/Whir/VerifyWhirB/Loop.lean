/-
  Rv64mc.Proof.Whir.VerifyWhirB.Loop

  The level loop of `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort proof (`VerifyWhirT.vloop`'s):
  `Total.loop` over `VInvB` with `2^64 - lv` as the measure, each level `MidLevel.level_okB`, the final level's code
  given (`hfin`, at every level).

  ## Main results

  * `vloopB`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.MidLevel

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **The level loop with no abort**: from its head at any level with `VInvB`, by `Total.loop` on `2^64 - lv`
    (`VInv` bounds the level by the levels' count, a word); each level is `level_okB`, the final level `hfin`. -/
theorem vloopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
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
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ VerifyWhirT.BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ lv R X, BInvB env ret top regs m fp N0 lv (finK regs m lv) R X ∧
      X.getMem (top + 18446744073709551152#64) = X.getMem (top + 18446744073709551128#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, X⟩) :
    ∀ lv R M, VInvB env ret top regs m fp N0 lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩ := by
  have key := Total.loop (I := rvIsa)
    (fun k R M => ∃ lv, VInvB env ret top regs m fp N0 lv R M ∧ k = 2 ^ 64 - lv)
    fun k R M ⟨lv, hV, hk⟩ ih => by
      have hlt : lv < 2 ^ 64 := lt_of_lt_of_le hV.1.2.2.2.2.2.2.1 (BitVec.isLt _).le
      exact level_okB env p i L hp hL hnA hnH hnN hnG hnP hnS hnM hnE hnSN hnF hnR hnQ hnW hnK hnAt hnNe hnB hnX
        hnRs hnFr hnGG hnC hal hhe hns hgc hpb hsa hmu hgo hsn hfh hro hsq hpw hmk hat hne hbm her hres hfr hggo
        hmc hstk h16 hW hre hpre hCB hexit (fun R' M' h => ih _ R' M' (by omega) ⟨lv + 1, h, rfl⟩) (hfin lv)
        R M hV
  exact fun lv R M h => key _ R M ⟨lv, h, rfl⟩

end Rv64mc.Proof.Whir.VerifyWhirB

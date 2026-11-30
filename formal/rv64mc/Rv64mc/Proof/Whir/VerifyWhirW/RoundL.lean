/-
  Rv64mc.Proof.Whir.VerifyWhirW.RoundL

  The round loop of `verify_whir::<verify_stacked_opening::{closure#1}>` with values (`VerifyWhirB.rloopB`'s
  composition): from its head at any round with `RInvF`, through `ns_okF`, `gc_okF`, `mul_okF`, `ga_okF` and the
  pushes `pa_okF` .. `ps_okF`, to the exit with `XF` or past the loop with `AInvF`.

  ## Main results

  * `rloopF`
-/

import Rv64mc.Proof.Whir.VerifyWhirW.RoundS
import Rv64mc.Proof.Whir.VerifyWhirW.RoundM
import Rv64mc.Proof.Whir.VerifyWhirW.RoundQ

namespace Rv64mc.Proof.Whir.VerifyWhirW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq)
open Rv64mc.Proof.Whir.VerifyWhirB (CtxB SaW GoW)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **The round loop with values**: from its head at any round with `RInvF`, to the exit with `XF` or past the
    loop with `AInvF`. -/
theorem rloopF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needG needP needS needM needE : Nat} (hnN : 704 + needN ≤ need)
    (hnG : 704 + needG ≤ need) (hnP : 704 + needP ≤ need) (hnS : 704 + needS ≤ need)
    (hnM : 704 + needM ≤ need) (hnE : 704 + needE ≤ need)
    (hns : NsF env p L.nextScalars.idx needN) (hgc : GcF env p L.grindCheck.idx needG)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) (hsa : SaW env p L.sample.idx needS)
    (hsv : Sample.spec env p L.sample.idx needS)
    (hmu : RingCoefficientsB.MulW env p L.mul.idx needM) (hgo : GoW env p L.rawVecE_GrowOne.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {t0 : Model.TState}
    (ht0 : TranscriptAt env m (regs .x10) t0) {fp : Word} {N0 lv : Nat}
    {G : Option (Unit × Model.TState)} {cfg : Model.WhirConfigRust} {basis : List E → Option E}
    (hexit : ∀ R M, XF env ret top regs m G R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (haf : ∀ R M, AInvF env ret top regs m fp N0 lv G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩) :
    ∀ r R M, RInvF env ret top regs m fp N0 lv r G cfg basis R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩ := by
  have h704 : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have key := Total.loop (I := rvIsa)
    (fun k R M => ∃ r, RInvF env ret top regs m fp N0 lv r G cfg basis R M ∧ k = 2 ^ 58 - r)
    fun k R M ⟨r, hI, hk⟩ ih => by
      have hr := hI.1.1.2.2.2.2.2.1
      have hc := hI.1.1.2.2.2.2.2.2.2.2.2.rV.2.1.2.2.2
      rw [Runtime.GrowOne.rvCapAt_eq, ← vecCap_eq] at hc
      exact ns_okF env p i L hp hL hnN hns hstk h16 hW hre hpre hCB
        (gc_okF env p i L hp hL hnG hnP hgc hpb hstk h16 hW hre hpre hCB hexit
          (mul_okF env p i L hp hL hnS hnM hsa hsv hmu hstk h16 hW hre hpre
            (ga_okF env p i L hp hL hnE hgo hstk h16 hW hre hpre
              (pa_okF env p i L hp hL h704 hW h16
                (pb_okF env p i L hp hL h704 hW h16 hre hpre ht0
                  (pc_okF env p i L hp hL h704 hW h16
                    (pr_okF env p i L hp hL h704 hW h16
                      (ps_okF env p i L hp hL h704 hW h16 hre hpre ht0
                        (fun R' M' h => ih _ R' M' (by omega) ⟨r + 1, h, rfl⟩) haf)))))))) R M hI
  exact fun r R M h => key _ R M ⟨r, h, rfl⟩

end Rv64mc.Proof.Whir.VerifyWhirW

/-- info: 'Rv64mc.Proof.Whir.VerifyWhirW.rloopF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.VerifyWhirW.rloopF

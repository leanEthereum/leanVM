/-
  Rv64mc.Proof.Whir.VerifyWhirB.RoundL

  The round loop of `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort proof (head at template step
  130, pc 260, `VerifyWhirT.rloop`'s): the B parts composed under `Total.loop`, with `2^58 - r` as the measure.

  ## Main results

  * `rloopB`: from the head with `RInvB lv r`, to the exit (pc 1250) on an error or past the loop (pc 482) with
    `AInvB`; no abort
-/

import Rv64mc.Proof.Whir.VerifyWhirB.RoundS
import Rv64mc.Proof.Whir.VerifyWhirB.RoundM
import Rv64mc.Proof.Whir.VerifyWhirB.RoundQ

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq)
open Rv64mc.Proof.Whir.VerifyWhirT (BaseM)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **The round loop with no abort**: from its head at any round with `RInvB`, to the exit or past the loop with
    `AInvB`. -/
theorem rloopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needG needP needS needM needE : Nat} (hnN : 704 + needN ≤ need)
    (hnG : 704 + needG ≤ need) (hnP : 704 + needP ≤ need) (hnS : 704 + needS ≤ need)
    (hnM : 704 + needM ≤ need) (hnE : 704 + needE ≤ need)
    (hns : NsW env p L.nextScalars.idx needN) (hgc : GcW env p L.grindCheck.idx needG)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP) (hsa : SaW env p L.sample.idx needS)
    (hmu : RingCoefficientsB.MulW env p L.mul.idx needM) (hgo : GoW env p L.rawVecE_GrowOne.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (haf : ∀ R M, AInvB env ret top regs m fp N0 lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩) :
    ∀ r R M, RInvB env ret top regs m fp N0 lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩ := by
  have h704 : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have key := Total.loop (I := rvIsa)
    (fun k R M => ∃ r, RInvB env ret top regs m fp N0 lv r R M ∧ k = 2 ^ 58 - r)
    fun k R M ⟨r, hI, hk⟩ ih => by
      have hr := hI.1.2.2.2.2.2.1
      have hc := hI.1.2.2.2.2.2.2.2.2.2.rV.2.1.2.2.2
      rw [Runtime.GrowOne.rvCapAt_eq, ← vecCap_eq] at hc
      exact ns_okB env p i L hp hL hnN hns hstk h16 hW hre hpre hCB
        (gc_okB env p i L hp hL hnG hnP hgc hpb hstk h16 hW hre hpre hCB hexit
          (mul_okB env p i L hp hL hnS hnM hsa hmu hstk h16 hW hre hpre
            (ga_okB env p i L hp hL hnE hgo hstk h16 hW hre hpre
              (pa_okB env p i L hp hL h704 hW h16
                (pb_okB env p i L hp hL h704 hW h16 hre hpre
                  (pc_okB env p i L hp hL h704 hW h16
                    (pr_okB env p i L hp hL h704 hW h16
                      (ps_okB env p i L hp hL h704 hW h16 hre hpre
                        (fun R' M' h => ih _ R' M' (by omega) ⟨r + 1, h, rfl⟩) haf)))))))) R M hI
  exact fun r R M h => key _ R M ⟨r, h, rfl⟩

end Rv64mc.Proof.Whir.VerifyWhirB

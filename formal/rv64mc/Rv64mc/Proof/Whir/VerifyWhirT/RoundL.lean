/-
  Rv64mc.Proof.Whir.VerifyWhirT.RoundL

  The round loop of `verify_whir::<verify_stacked_opening::{closure#1}>` (head at template step 130, pc 260): its
  parts composed under `Total.loop`, with `2^58 - r` as the measure (the rounds' capacity, of fewer than `2^63`
  bytes of 32-byte rounds, is below `2^58`).

  ## Main results

  * `rloop`: from the head with `RInv lv r`, to the exit (pc 1250) on an error, past the loop (pc 482) with `AInv`,
    or an abort
-/

import Rv64mc.Proof.Whir.VerifyWhirT.RoundR

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq)
open Rv64mc.Proof.Runtime.GrowOneT (GrowOneSpecT)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **The round loop**: from its head with `r` rounds done, to the exit, past the loop, or an abort. -/
theorem rloop (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needG needP needS needM needE : Nat} (hnN : 704 + needN ≤ need)
    (hnG : 704 + needG ≤ need) (hnP : 704 + needP ≤ need) (hnS : 704 + needS ≤ need)
    (hnM : 704 + needM ≤ need) (hnE : 704 + needE ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS)
    (hmu : Field.EMulT.specT env p L.mul.idx needM)
    (hgo : GrowOneSpecT env Layouts.E.byteAlign Layouts.E.byteSize p L.rawVecE_GrowOne.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (haf : ∀ R M, AInv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 482, ret, top⟩ :: rest, R, M⟩) :
    ∀ r R M, RInv env ret top regs m lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩ := by
  have h704 : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have key := Total.loop (I := rvIsa)
    (fun k R M => ∃ r, RInv env ret top regs m lv r R M ∧ k = 2 ^ 58 - r)
    fun k R M ⟨r, hI, hk⟩ ih => by
      have hr := hI.2.2.2.2.2.1
      have hc := hI.2.2.2.2.2.2.2.2.2.rV.2.1.2.2.2
      rw [Runtime.GrowOne.rvCapAt_eq, ← vecCap_eq] at hc
      exact ns_ok env p i L hp hL hnN hns hstop hstk h16 hW hre hpre
        (gc_ok env p i L hp hL hnG hnP hgc hpb hstop hstk h16 hW hre hpre hexit
          (mul_ok env p i L hp hL hnS hnM hsa hmu hstop hstk h16 hW hre hpre
            (ga_ok env p i L hp hL hnE hgo hstop hstk h16 hW hre hpre
              (pa_ok env p i L hp hL h704 hW h16
                (pb_ok env p i L hp hL h704 hW h16 hre hpre
                  (pc_ok env p i L hp hL h704 hW h16
                    (pr_ok env p i L hp hL h704 hW h16
                      (ps_ok env p i L hp hL h704 hW h16 hre hpre
                        (fun R' M' h => ih _ R' M' (by omega) ⟨r + 1, h, rfl⟩) haf)))))))) R M hI
  exact fun r R M h => key _ R M ⟨r, h, rfl⟩

end Rv64mc.Proof.Whir.VerifyWhirT

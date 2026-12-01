/-
  Rv64mc.Proof.Whir.VerifyWhirT.RoundA

  The round loop of `verify_whir::<verify_stacked_opening::{closure#1}>` (template steps 109 to 236), first part:
  `lvm_keep`, how `LvM` crosses a step: a memory agreeing on the level's frame words (all of
  `[sp + 0x68, sp + 0x1c8)` but the scratch words `[sp + 0x108, sp + 0x180)`) and on `glued`'s buffer, `BaseM`
  given.

  ## Main results

  * `lvm_keep`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.Level

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **`LvM` kept** by a memory with `BaseM`, `NEXT` no lower, agreeing on the level's frame words (those of
    `[top - 600, top - 248)` outside the scratch `[top - 440, top - 320)`) and on `glued`'s buffer. -/
theorem lvm_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv : Nat}
    (hL : LvM env ret top regs m lv M) (hB : BaseM env ret top regs m X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hlim : 704 ≤ top.toNat)
    (hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 440 ≤ a.toNat ∧ a.toNat < top.toNat - 320) → X.getMem a = M.getMem a)
    (hg : ∀ b : Word, (vecPtr M (top + 18446744073709551320#64)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
        80 * (vecCap M (top + 18446744073709551320#64)).toNat → X.getMem b = M.getMem b) :
    LvM env ret top regs m lv X := by
  have kw : ∀ c : Word, 18446744073709551016 ≤ c.toNat → c.toNat < 18446744073709551368 →
      ¬ (18446744073709551176 ≤ c.toNat ∧ c.toNat < 18446744073709551296) →
      X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 h3 => by
    have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    exact hk _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega)
  have hd : ∀ c : Word, 18446744073709551016 ≤ c.toNat → c.toNat + 16 < 18446744073709551368 →
      (c.toNat + 16 < 18446744073709551176 ∨ 18446744073709551296 ≤ c.toNat) →
      vecCap X (top + c) = vecCap M (top + c) ∧ vecPtr X (top + c) = vecPtr M (top + c) ∧
        vecLen X (top + c) = vecLen M (top + c) ∧ X.getMem (top + c) = M.getMem (top + c) ∧
        X.getMem (top + (c + 8#64)) = M.getMem (top + (c + 8#64)) ∧
        X.getMem (top + (c + 16#64)) = M.getMem (top + (c + 16#64)) := fun c h1 h2 h3 => by
    obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top c M
    obtain ⟨-, -, cX, pX, lX⟩ := Runtime.SavedT.hdr_at top c X
    have e8 : (c + 8#64).toNat = c.toNat + 8 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have e16 : (c + 16#64).toNat = c.toNat + 16 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have k0 := kw c h1 (by omega) (by omega)
    have k8 := kw (c + 8#64) (by omega) (by omega) (by omega)
    have k16 := kw (c + 16#64) (by omega) (by omega) (by omega)
    rw [cX, cM, pX, pM, lX, lM]
    exact ⟨k0, k8, k16, k0, k8, k16⟩
  obtain ⟨cA, pA, lA, a0, a8, a16⟩ := hd 18446744073709551296#64 (by decide) (by decide) (by decide)
  obtain ⟨cG, pG, -, g0, g8, g16⟩ := hd 18446744073709551320#64 (by decide) (by decide) (by decide)
  obtain ⟨cR, pR, -, r0, r8, r16⟩ := hd 18446744073709551344#64 (by decide) (by decide) (by decide)
  obtain ⟨-, w, aV, aP, aF, g, gF, ag, rV, rF, rg⟩ := hL
  refine ⟨hB, ?_, vecT_of3 aV hn a0 a8 a16, ?_, ?_, gluedT_keep g hn g0 g8 g16 hg, ?_, ?_,
    vecT_of3 rV hn r0 r8 r16, ?_, ?_⟩
  · unfold LvW at w ⊢
    rw [kw 18446744073709551152#64 (by decide) (by decide) (by decide),
      kw 18446744073709551016#64 (by decide) (by decide) (by decide),
      kw 18446744073709551112#64 (by decide) (by decide) (by decide),
      kw 18446744073709551040#64 (by decide) (by decide) (by decide),
      kw 18446744073709551024#64 (by decide) (by decide) (by decide),
      kw 18446744073709551104#64 (by decide) (by decide) (by decide),
      kw 18446744073709551120#64 (by decide) (by decide) (by decide),
      kw 18446744073709551096#64 (by decide) (by decide) (by decide),
      kw 18446744073709551032#64 (by decide) (by decide) (by decide),
      kw 18446744073709551160#64 (by decide) (by decide) (by decide),
      kw 18446744073709551080#64 (by decide) (by decide) (by decide)]
    exact w
  · rw [kw 18446744073709551168#64 (by decide) (by decide) (by decide), pA]; exact aP
  · unfold FreshV at aF ⊢; rw [cA, pA]; exact aF
  · unfold FreshV at gF ⊢; rw [cG, pG]; exact gF
  · unfold ApartV at ag ⊢; rw [cA, pA, cG, pG]; exact ag
  · unfold FreshV at rF ⊢; rw [cR, pR]; exact rF
  · unfold ApartV at rg ⊢; rw [cR, pR, cG, pG]; exact rg


end Rv64mc.Proof.Whir.VerifyWhirT

/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidX

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6c5: the level's end (template steps 608 to 623, program
  counters 1216 to 102 or 1250): `memcpy(root, next_root, 32)` (`tr_root`: a call writing the root keeps the
  transcript, the root being apart from it and from its proof), the reloads, then the level loop's head at the next
  level (`VInv (lv + 1)`) or, past the last level, the exit.

  ## Main results

  * `tr_root`, `le_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidW
import Rv64mc.Proof.Runtime.MemcpyT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **A call writing the root keeps the transcript**: from a stack pointer at most `top`, writing at most words
    allocated since the entry or below `top`, or the root's 32 bytes, apart from the transcript and its proof. -/
theorem tr_root {env : Env} {ret top sp : Word} {regs : Reg → Word} {m M X : MachineState} {out' : Word → Prop}
    (hB : BaseM env ret top regs m M) (hO0 : OwnedT env m top (regs .x10)) (hsp : sp.toNat ≤ top.toNat)
    (hlim : env.stackLimit.toNat ≤ top.toNat)
    (hA1 : Apart (regs .x15) 32 (regs .x10) Layouts.Transcript.byteSize)
    (hA2 : Apart (regs .x15) 32 (m.getMem (regs .x10 + 328#64)) Layouts.Proof.byteSize)
    (hf : env.Frame sp out' M X)
    (hout : ∀ a, out' a → ((env.next m).toNat ≤ a.toNat ∧ a.toNat < top.toNat) ∨ InRange (regs .x15) 32 a) :
    TranscriptAtT env X (regs .x10) ∧ X.getMem (regs .x10 + 328#64) = M.getMem (regs .x10 + 328#64) := by
  obtain ⟨hM, hT, -, hP⟩ := hB
  have hw := Rv64mc.Proof.Transcript.SumcheckRoundPolyT.tr_words hO0 hT hP
  have hlay := env.layout
  have hn := hM.1.1
  have hnM := hM.1.2.1
  have hnX := hf.2.1
  have hn1 := hf.1
  have hlT := hT.2.1.lt
  obtain ⟨-, ⟨hP1, hP2⟩⟩ := hO0
  unfold Apart at hA1 hA2
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hA1 hA2 hlT hP1 hP2
  have e320 : (regs .x10 + 320#64).toNat = (regs .x10).toNat + 320 := toNat_add_ofNat (by omega)
  have e328 : (regs .x10 + 328#64).toNat = (regs .x10).toNat + 328 := toNat_add_ofNat (by omega)
  have e8 : (M.getMem (regs .x10 + 328#64) + 8#64).toNat = (m.getMem (regs .x10 + 328#64)).toNat + 8 := by
    rw [hP]; exact toNat_add_ofNat (by omega)
  have e16 : (M.getMem (regs .x10 + 328#64) + 16#64).toNat = (m.getMem (regs .x10 + 328#64)).toNat + 16 := by
    rw [hP]; exact toNat_add_ofNat (by omega)
  have rd : ∀ x : Word, (x = regs .x10 ∨ x = regs .x10 + 320#64 ∨ x = regs .x10 + 328#64 ∨
      x = M.getMem (regs .x10 + 328#64) + 8#64 ∨ x = M.getMem (regs .x10 + 328#64) + 16#64) →
      X.getMem x = M.getMem x := fun x hx => hf.2.2 x fun h => by
    have h1 := hw x hx
    rcases h with h | h | h | h
    · omega
    · omega
    · rw [h] at h1; omega
    · rcases hout x h with h | h
      · omega
      · unfold InRange at h
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · omega
        · rw [e320] at h; omega
        · rw [e328] at h; omega
        · rw [e8] at h; omega
        · rw [e16] at h; omega
  have r328 := rd _ (.inr (.inr (.inl rfl)))
  exact ⟨hT.of_get (rd _ (.inl rfl)) (rd _ (.inr (.inl rfl))) r328 (rd _ (.inr (.inr (.inr (.inl rfl)))))
    (rd _ (.inr (.inr (.inr (.inr rfl))))), r328⟩

set_option rv_sym.heap true in
/-- **The level's end** (steps 608 to 623). -/
theorem le_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 704 + needC ≤ need)
    (hmc : Runtime.MemcpyT.MemcpySpecT env p L.memcpy.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hlv : ∀ R M, VInv env ret top regs m (lv + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 102, ret, top⟩ :: rest, R, M⟩) :
    ∀ R X, KD env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1216, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨h2, h21, h27, hK, hG⟩
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hB := hK.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hb8 : M.getMem (top + 18446744073709551096#64) = regs .x15 := hK.2.1.2.2.2.2.2.2.2.2.2.1
  have hrw : InWin env (M.getMem (top + 18446744073709551096#64)) 32 := hb8 ▸ hpre.2.2.2.2.1
  have hra : (M.getMem (top + 18446744073709551096#64)).toNat % 8 = 0 := hb8 ▸ hpre.2.2.2.2.2.1
  have hrt : top.toNat ≤ (M.getMem (top + 18446744073709551096#64)).toNat := hb8 ▸ hro
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h21 h27)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hK hG)
  clear hK hG
  rv_symT hp stop [102, 1250] with [hL, hlim] using [hmc]
  all_goals
    obtain ⟨hK, hG⟩ := hX.down
    have hlay := env.layout
    have hlt := hrw.lt
    have e1368 : (top + 18446744073709551368#64).toNat = top.toNat - 248 := by tn
    have e912 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  · have h32 : (32#64 : Word).toNat = 32 := rfl
    rw [h32]
    have hTl := hW.top_le
    refine .inr ⟨.inr ⟨by omega, by unfold InWin at hrw; omega⟩, .inr (by omega), ?_, .inr (by omega)⟩
    exact (show InWin env (top + 18446744073709551368#64) 32 from .inr ⟨by omega, by omega⟩).inWindow hW
  all_goals
    have hP' := hP.down
    have hout : ∀ a, CopyOut (updReg (Tactic.rf (R Reg.x0) L.s36.hi (top + 18446744073709550912#64) (R Reg.x3)
        (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9) (M.getMem (top + 18446744073709551096#64))
        (top + 18446744073709551368#64) (32#64) (R Reg.x13) (R Reg.x14) (R Reg.x15) (R Reg.x16) (R Reg.x17)
        (R Reg.x18) (M.getMem (top + 18446744073709551096#64)) (R Reg.x20)
        (M.getMem (top + 18446744073709551152#64) + 1#64) (R Reg.x22) (R Reg.x23) (R Reg.x24) (R Reg.x25)
        (R Reg.x26) (M.getMem (top + 18446744073709551216#64)) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31))
        Reg.x1 (L.base + 2456#64)) M a → InRange (regs .x15) 32 a := fun a ha => by
      simp only [CopyOut, DwordsOf, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        toNat_alignToDword] at ha
      unfold InRange; rw [← hb8]; simp only [BitVec.toNat_ofNat] at ha; omega
    obtain ⟨-, -, -, -, -, -, -, hA1, hA2, -⟩ := hP'
    have hT := tr_root hK.1 hO0 (by tn) (by omega) hA1 hA2 hret1_14 (fun a ha => .inr (hout a ha))
    obtain ⟨B1, rd⟩ := base_call hK.1 hlim htr hro hret1_14 hret1_19 hret1_15 (fun a ha => .inr (.inr (hout a ha)))
      keep1_1 hT.1 hT.2
    have kf : ∀ c : Word, 18446744073709550912 ≤ c.toNat → m1.getMem (top + c) = M.getMem (top + c) :=
      fun c h1 => by
      have e := fr_toNat' (top := top) h1 (by omega)
      exact rd _ (by omega) fun ho => by have := hout _ ho; unfold InRange at this; omega
    have K1 := km_keep hK B1 hret1_14.1 fun c h1 _ => kf c h1
    have G1 := gm_keep hG hret1_14.1 (fun c hc' => kf c (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> decide))
      fun b h1 h2 => by
        have hb := gm_live hG b h1 h2
        refine hret1_14.2.2 b fun hw => ?_
        rcases hw with hw | hw | hw | hw
        · omega
        · omega
        · subst hw; omega
        · have := hout b hw; unfold InRange at this; omega
  · obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13⟩ := hK.2.1
    obtain ⟨-, wm, aV, aP, aF, -, -, -, -, hV⟩ := K1
    refine hlv _ _ ⟨rfl, ?_, hb8, w11, w9, w13, ?_, w3.symm, w4, w5, w6, w7, w8, B1, wm.2.2.2.2.2.2.2.2.2.2.2.1,
      aV, ?_, aP, G1.1, aF, G1.2.1, G1.2.2⟩
    · show M.getMem (top + 18446744073709551152#64) + 1#64 = _
      rw [w1, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat]
    · show lv + 1 < (M.getMem (top + 18446744073709551016#64)).toNat
      refine Nat.lt_of_le_of_ne w2 fun he => hc ?_
      rw [w1, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, BitVec.ofNat_add_ofNat, he]
      exact BitVec.ofNat_toNat _ _ |>.trans (by simp)
    · rw [← hV, kf _ (by decide)]; rfl
  · exact hexit _ _ ⟨rfl, B1⟩


end Rv64mc.Proof.Whir.VerifyWhirT

/-
  Rv64mc.Proof.Whir.VerifyWhirT.FinB

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 7a2, the final level after its `next_scalars`
  (template steps 659 to 668, program counters 1318 to 1336): the `Err` branch to the exit, the folded scalars'
  pointer kept in `x23` and their count spilled at `sp + 0x118`, `grind_check(17)`.

  ## Main definitions

  * `F2Inv`

  ## Main results

  * `sliceE_of_vecT`, `f2_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.FinA
import Rv64mc.Proof.Multilinear.MultilinearEvalET

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Multilinear.MultilinearEvalET (SliceE)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A vector of `E`s gives its elements as a `SliceE`. -/
theorem sliceE_of_vecT {env : Env} {M : MachineState} {a : Word} (h : VecT env M a 16)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) : SliceE env (vecPtr M a) (vecLen M a) := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := h
  have e1 : vecCap M a = M.getMem (rvCapAt a) := rfl
  have e2 : vecPtr M a = M.getMem (rvPtrAt a) := rfl
  rw [← e1, ← e2] at hb
  by_cases h0 : (vecLen M a).toNat = 0
  · exact .inl h0
  · rcases hb with hb | hb
    · omega
    · refine .inr ⟨?_, hb.2.2⟩
      rcases Runtime.VecReprT.BufT.inWin (.inr hb) hnx with h0' | hw
      · omega
      · exact inWin_mono hw (by omega)

/-- The spill `sp + 0x118` lies in the final level's spills. -/
theorem spill_in {t a : Nat} (e : a + 424 = t) : t - 432 ≤ a ∧ a < t - 416 := by omega

/-- **After the final level's `grind_check`** (step 669): the stack pointer, the niche `x19`, the transcript `x20`,
    the level `x18`, `alphas`' length `x27`, the rounds' pointer `x26` and length `x22`; the folded scalars' pointer
    `x23` and count (`sp + 0x118`) a `SliceE`; `FinM`. -/
def F2Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x19 = 18446744073709551615#64 ∧ R .x20 = regs .x10 ∧
    R .x18 = BitVec.ofNat 64 lv ∧
    R .x27 = vecLen M (top + 18446744073709551296#64) ∧ R .x26 = vecPtr M (top + 18446744073709551344#64) ∧
    R .x22 = vecLen M (top + 18446744073709551344#64) ∧
    SliceE env (R .x23) (M.getMem (top + 18446744073709551192#64)) ∧ FinM env ret top regs m lv M

set_option rv_sym.heap true in
/-- **The final level's scalars checked** (steps 659 to 668): `next_scalars`' `Err` to the exit, the pointer kept,
    the count spilled, `grind_check(17)`, to `F2Inv`. -/
theorem f2_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 704 + needG ≤ need)
    (hgc : Transcript.GrindCheckT.specT env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, F2Inv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1338, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, F1Inv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1318, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h20, h18, h27, h26, h22, hF, hV⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 h20
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hV (And.intro h18 (And.intro h27 (And.intro h26 h22)))))
  clear hF hV h18 h27 h26 h22
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [1250, 1338] with [hL, hlim] using [hgc]
  all_goals
    obtain ⟨hF, hV, h18, h27, h26, h22⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  · exact hexit _ _ ⟨rfl, hB⟩
  all_goals
    have hsl := fin_slot (a := top + 18446744073709551192#64) (v := M.getMem (top + 18446744073709551416#64)) hF hO0
      hlim (by tn) (by tn) (.inr (.inl ⟨by tn, by tn⟩))
    have e1 : ∀ x : Word, x.toNat + 8 ≤ top.toNat - 424 ∨ top.toNat ≤ x.toNat →
        (M.setMem (top + 18446744073709551192#64) (M.getMem (top + 18446744073709551416#64))).getMem x =
          M.getMem x := fun x hx =>
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))
  · have o2' := o2
    have o4' := o4
    simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at o2' o4' o3
    rw [e1 (regs .x10 + 328#64) (.inr (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))]
    have hq : ∀ c : Nat, c ≤ 16 → (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c).toNat =
        (M.getMem (regs .x10 + 328#64)).toNat + c := fun c hc => toNat_add_ofNat (by omega)
    rw [e1 (M.getMem (regs .x10 + 328#64) + 16#64)
        (by rw [show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, hq 16 (by omega)]; omega),
      e1 (M.getMem (regs .x10 + 328#64) + 8#64)
        (by rw [show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, hq 8 (by omega)]; omega)]
    exact t9
  obtain ⟨hF1, n1⟩ := hsl
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have o2' := o2
  simp only [Layouts.Transcript.byteSize] at o2'
  obtain ⟨hF2, rd, -⟩ := fin_call hF1 hO0 hlim htr hro hret1_14 hret1_30 hret1_15 (fun a ha => by
    simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Sponge.byteSize, Layouts.Transcript.byteSize, Layouts.Transcript.stream_offset] at ha ⊢
    rcases ha with h | h
    · exact .inr ⟨by omega, by omega⟩
    · subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩) keep1_1 hT1 hret1_29
  have hno : ∀ a : Word, a.toNat < top.toNat → ¬ GrindCheck.Out (updReg (Tactic.rf (R Reg.x0) L.s40.hi
      (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9)
      (regs Reg.x10) (17#64) (R Reg.x12) (R Reg.x13) (R Reg.x14) (R Reg.x15) (R Reg.x16) (R Reg.x17) (R Reg.x18)
      (18446744073709551615#64) (regs Reg.x10) (R Reg.x21) (R Reg.x22) (M.getMem (top + 18446744073709551408#64))
      (R Reg.x24) (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1
      (L.base + 2676#64)) (M.setMem (top + 18446744073709551192#64) (M.getMem (top + 18446744073709551416#64))) a :=
    fun a ha h => by
      simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
        Layouts.Sponge.byteSize, Layouts.Transcript.stream_offset] at h
      rcases h with h | h
      · omega
      · subst h; rw [toNat_add_ofNat (by omega)] at ha; omega
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a := fun a h1 h2 h3 _ =>
    (rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) (hno a (h2.trans_le (Nat.sub_le _ _)))).trans
      (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat fun e => h3 (spill_in (by rw [e]; exact e1192))))
  obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk _ (.inl rfl)
  obtain ⟨-, pR, lR⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk _ (.inr (.inr rfl))
  have hS := sliceE_of_vecT (hV hc) hnM
  obtain ⟨-, -, -, pS, lS⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  have k1192 : m1.getMem (top + 18446744073709551192#64) = M.getMem (top + 18446744073709551416#64) :=
    (rd _ (by omega) (hno _ (by omega))).trans MachineState.getMem_setMem_eq
  rw [pS, lS, show (18446744073709551400#64 : Word) + 8#64 = 18446744073709551408#64 by decide,
    show (18446744073709551400#64 : Word) + 16#64 = 18446744073709551416#64 by decide, ← k1192] at hS
  apply hok
  exact ⟨rfl, rfl, rfl, h18, h27.trans lA.symm, h26.trans pR.symm, h22.trans lR.symm, hS, hF2⟩

end Rv64mc.Proof.Whir.VerifyWhirT

/-
  Rv64mc.Proof.Whir.VerifyWhirT.RoundN

  The round loop of `verify_whir::<verify_stacked_opening::{closure#1}>`, second part: how the round loop's head
  (`RInv`) crosses a call that writes at most the scratch words `[sp + 0x108, sp + 0x180)` and the transcript
  (`rinv_call`, from `rinv_keep` and `glued_rd`), and the round's `next_scalars(4)` (template steps 130 to 137, program
  counters 260 to 276) into the slot `sp + 0x140`, to `NInv`.

  ## Main definitions

  * `NInv`

  ## Main results

  * `glued_rd`, `rinv_keep`, `rinv_call`, `ns_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.RoundA
import Rv64mc.Proof.Transcript.NextScalarsT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **`glued`'s buffer kept by a call** whose `out` lies in the stack or in the transcript. -/
theorem glued_rd {env : Env} {ret top sp : Word} {regs : Reg → Word} {m M X : MachineState} {lv : Nat}
    {out' : Word → Prop} (hLv : LvM env ret top regs m lv M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat ≤ top.toNat) (hf : env.Frame sp out' M X)
    (hout : ∀ a, out' a → env.stackLimit.toNat ≤ a.toNat ∨ InRange (regs .x10) Layouts.Transcript.byteSize a) :
    ∀ b : Word, (vecPtr M (top + 18446744073709551320#64)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
        80 * (vecCap M (top + 18446744073709551320#64)).toNat → X.getMem b = M.getMem b := by
  intro b h1 h2
  have hlay := env.layout
  have hnM := hLv.base.1.1.2.1
  have hn0 := hLv.base.1.1.1
  obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hLv.g.1
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hb
  have hF := hLv.gF
  unfold FreshV at hF
  rcases hb with hb | ⟨-, hb, -⟩
  · omega
  · unfold Env.Live at hb
    have hc : (vecCap M (top + 18446744073709551320#64)).toNat ≠ 0 := by omega
    have hfr : (env.next m).toNat ≤ (vecPtr M (top + 18446744073709551320#64)).toNat :=
      hF.resolve_left fun h => hc (by rw [h]; rfl)
    refine hf.getMem_below_next hnM (by omega) fun ho => ?_
    rcases hout b ho with h | h
    · omega
    · unfold InRange at h
      rcases hO0.1.1 with h' | h' <;> omega

/-- **The round loop's head kept** by a memory with `BaseM`, `NEXT` no lower, agreeing on the level's frame words
    and on `glued`'s buffer, the registers alike. -/
theorem rinv_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv r : Nat}
    {R R' : Reg → Word} (h : RInv env ret top regs m lv r R M) (hB : BaseM env ret top regs m X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hlim : 704 ≤ top.toNat)
    (hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 440 ≤ a.toNat ∧ a.toNat < top.toNat - 320) → X.getMem a = M.getMem a)
    (hg : ∀ b : Word, (vecPtr M (top + 18446744073709551320#64)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
        80 * (vecCap M (top + 18446744073709551320#64)).toNat → X.getMem b = M.getMem b)
    (h2 : R' .x2 = R .x2) (h8 : R' .x8 = R .x8) (h19 : R' .x19 = R .x19) (h27 : R' .x27 = R .x27)
    (h9 : R' .x9 = R .x9) (h18 : R' .x18 = R .x18) :
    RInv env ret top regs m lv r R' X := by
  have kw : ∀ c : Word, 18446744073709551016 ≤ c.toNat → c.toNat < 18446744073709551368 →
      ¬ (18446744073709551176 ≤ c.toNat ∧ c.toNat < 18446744073709551296) →
      X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 h3 => by
    have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    exact hk _ (by rw [e]; omega) (by rw [e]; omega) (by rw [e]; omega)
  have hd : ∀ c : Word, 18446744073709551016 ≤ c.toNat → c.toNat + 16 < 18446744073709551368 →
      (c.toNat + 16 < 18446744073709551176 ∨ 18446744073709551296 ≤ c.toNat) →
      vecCap X (top + c) = vecCap M (top + c) ∧ vecLen X (top + c) = vecLen M (top + c) := fun c h1 h2 h3 => by
    obtain ⟨-, -, cM, -, lM⟩ := Runtime.SavedT.hdr_at top c M
    obtain ⟨-, -, cX, -, lX⟩ := Runtime.SavedT.hdr_at top c X
    have e16 : (c + 16#64).toNat = c.toNat + 16 := by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    rw [cX, cM, lX, lM]
    exact ⟨kw c h1 (by omega) (by omega), kw (c + 16#64) (by omega) (by omega) (by omega)⟩
  obtain ⟨cA, lA⟩ := hd 18446744073709551296#64 (by decide) (by decide) (by decide)
  obtain ⟨cR, lR⟩ := hd 18446744073709551344#64 (by decide) (by decide) (by decide)
  obtain ⟨e2, e8, e19, e27, e9, hr, e18, hlr, ⟨w90, we8⟩, hLv⟩ := h
  refine ⟨h2.trans e2, h8.trans e8, h19.trans e19, by rw [h27, e27, lA], by rw [h9, e9, lA], by rw [cR]; exact hr,
    by rw [h18, e18, cR], by rw [lR]; exact hlr, ⟨?_, ?_⟩, lvm_keep hLv hB hn hlim hk hg⟩
  · rw [kw 18446744073709551056#64 (by decide) (by decide) (by decide)]; exact w90
  · rw [cR, kw 18446744073709551144#64 (by decide) (by decide) (by decide)]; exact we8

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The round loop's head across a call** from `sp` writing at most the scratch words `[sp + 0x108, sp + 0x180)`
    and the transcript, which it leaves `TranscriptAtT` with its proof's address. -/
theorem rinv_call {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv r : Nat}
    {R R' : Reg → Word} {out' : Word → Prop} (h : RInv env ret top regs m lv r R M)
    (hO0 : OwnedT env m top (regs .x10)) (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (htr : top.toNat ≤ (regs .x10).toNat) (hro : top.toNat ≤ (regs .x15).toNat)
    (hf : env.Frame (top + 18446744073709550912#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → (top.toNat - 440 ≤ a.toNat ∧ a.toNat < top.toNat - 320) ∨
      InRange (regs .x10) Layouts.Transcript.byteSize a)
    (hk : ∀ a : Word, top + 18446744073709550912#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hT : TranscriptAtT env X (regs .x10)) (hP : X.getMem (regs .x10 + 328#64) = M.getMem (regs .x10 + 328#64))
    (h2 : R' .x2 = R .x2) (h8 : R' .x8 = R .x8) (h19 : R' .x19 = R .x19) (h27 : R' .x27 = R .x27)
    (h9 : R' .x9 = R .x9) (h18 : R' .x18 = R .x18) :
    RInv env ret top regs m lv r R' X := by
  have hLv := h.2.2.2.2.2.2.2.2.2
  have hlay := env.layout
  obtain ⟨b1, rd1⟩ := base_call hLv.base hlim htr hro hf hc hs (fun a ha => by
    rcases hout a ha with h | h
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inl h)) hk hT hP
  refine rinv_keep h b1 hf.1 (by omega)
    (fun a h1 h2 h3 => rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ho => ?_)
    (glued_rd hLv hO0 (by omega) hf fun a ho => ?_) h2 h8 h19 h27 h9 h18
  · rcases hout a ho with h | h
    · omega
    · unfold InRange at h; omega
  · rcases hout a ho with h | h
    · exact .inl (by omega)
    · exact .inr h

/-- **After `next_scalars(4)`** (step 138): the round loop's head's facts, the slot `sp + 0x140`'s three words in
    `x10`, `x14`, `x11`, a vector of `E`s unless `Err`. -/
def NInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv r : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  RInv env ret top regs m lv r R M ∧ R .x10 = M.getMem (top + 18446744073709551232#64) ∧
    R .x14 = M.getMem (top + 18446744073709551240#64) ∧ R .x11 = M.getMem (top + 18446744073709551248#64) ∧
    (M.getMem (top + 18446744073709551232#64) ≠ 18446744073709551615#64 →
      VecT env M (top + 18446744073709551232#64) 16)

set_option rv_sym.heap true in
/-- **`next_scalars(4)`** (steps 130 to 137) into the slot `sp + 0x140`, from the round loop's head. -/
theorem ns_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 704 + needN ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv r : Nat}
    (hok : ∀ R M, NInv env ret top regs m lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 276, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, RInv env ret top regs m lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h19, h27, h9, hr, h18, hlr, hRd, hLv⟩
  have hB := hLv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h8 h19)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hLv (And.intro hRd (And.intro h27 (And.intro h9 (And.intro hr
    (And.intro h18 hlr))))))
  clear hLv hRd h27 h9 hr h18 hlr
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [276] with [hL, hlim] using [hns]
  obtain ⟨hLv, hRd, h27, h9, hr, h18, hlr⟩ := hX.down
  have hB := hLv.base
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have e384 : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by tn
  have hout : ∀ a, NextScalar.Out Layouts.ResultVecE.byteSize (updReg (Tactic.rf (R Reg.x0) L.s2.hi
      (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (regs Reg.x10) (R Reg.x9)
      (top + 18446744073709551232#64) (regs Reg.x10) (4#64) (R Reg.x13) (R Reg.x14) (R Reg.x15) (R Reg.x16)
      (R Reg.x17) (R Reg.x18) (18446744073709551615#64) (R Reg.x20) (R Reg.x21) (R Reg.x22) (R Reg.x23) (R Reg.x24)
      (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 540#64))
      M a → (top.toNat - 440 ≤ a.toNat ∧ a.toNat < top.toNat - 320) ∨
        InRange (regs .x10) Layouts.Transcript.byteSize a := fun a ha => by
    simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize, Layouts.Transcript.byteSize,
      Layouts.Transcript.stream_offset] at ha ⊢
    rw [e384] at ha
    rcases ha with h | h | h
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
    · have h26 := hret1_26
      simp only [Layouts.Transcript.byteSize] at h26
      subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩
  refine hok _ _ ⟨rinv_call ⟨h2, h8, h19, h27, h9, hr, h18, hlr, hRd, hLv⟩ hO0 hlim htr hro hret1_14 hret1_31
    hret1_15 hout keep1_1 hT1 hret1_29 h2.symm h8.symm h19.symm rfl rfl rfl, rfl, rfl, rfl, hret1_30⟩

end Rv64mc.Proof.Whir.VerifyWhirT

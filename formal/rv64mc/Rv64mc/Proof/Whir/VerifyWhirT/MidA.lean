/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidA

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6a1: the non-final level's `next_scalars(2)` (template
  steps 260 to 264, program counters 520 to 530) into the slot `sp + 0x1e8`, from `BInv`, to `N1`. Also `nm_call`:
  `NM` and `RdW` across a call from `sp` writing at most words at or above `sp + 0x1c8` and the transcript.

  ## Main definitions

  * `PC`: the registers part 6 carries; `N1`

  ## Main results

  * `nm_call`, `ns1_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidKeep
import Rv64mc.Proof.Transcript.NextScalarsT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- **The registers part 6 carries**: the stack pointer, the niche `x19`, the rounds' pointer `x26` and length
    `x22`, `alphas`' length `x27`. -/
def PC (top : Word) (R : Reg → Word) (X : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x19 = 18446744073709551615#64 ∧
    R .x26 = vecPtr X (top + 18446744073709551344#64) ∧ R .x22 = vecLen X (top + 18446744073709551344#64) ∧
    R .x27 = vecLen X (top + 18446744073709551296#64)

/-- `PC` at another memory agreeing on the rounds' and `alphas`' pointer and length words. -/
theorem pc_keep {top : Word} {R R' : Reg → Word} {M X : MachineState} (h : PC top R M)
    (k1 : X.getMem (top + 18446744073709551352#64) = M.getMem (top + 18446744073709551352#64))
    (k2 : X.getMem (top + 18446744073709551360#64) = M.getMem (top + 18446744073709551360#64))
    (k3 : X.getMem (top + 18446744073709551312#64) = M.getMem (top + 18446744073709551312#64))
    (e2 : R' .x2 = R .x2) (e19 : R' .x19 = R .x19) (e26 : R' .x26 = R .x26) (e22 : R' .x22 = R .x22)
    (e27 : R' .x27 = R .x27) : PC top R' X := by
  obtain ⟨-, -, -, pR, lR⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 M
  obtain ⟨-, -, -, pR', lR'⟩ := Runtime.SavedT.hdr_at top 18446744073709551344#64 X
  obtain ⟨-, -, -, -, lA⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
  obtain ⟨-, -, -, -, lA'⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 X
  simp only [BitVec.reduceAdd] at pR lR pR' lR' lA lA'
  obtain ⟨h2, h19, h26, h22, h27⟩ := h
  exact ⟨e2.trans h2, e19.trans h19, by rw [e26, h26, pR, pR', k1], by rw [e22, h22, lR, lR', k2],
    by rw [e27, h27, lA, lA', k3]⟩

/-- **`NM` and `RdW` across a call** from `sp` writing at most words at or above `top - 248` below the slots and the
    transcript, which it leaves `TranscriptAtT` with its proof's address: also every frame word below `top - 248`
    kept, and `base_call`'s second output. -/
theorem nm_call {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv : Nat}
    {out' : Word → Prop} (h : NM env ret top regs m lv M) (hRd : RdW top lv M)
    (hO0 : OwnedT env m top (regs .x10)) (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (htr : top.toNat ≤ (regs .x10).toNat) (hro : top.toNat ≤ (regs .x15).toNat)
    (hf : env.Frame (top + 18446744073709550912#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → (top.toNat ≤ a.toNat + 248 ∧ a.toNat + 104 < top.toNat) ∨
      InRange (regs .x10) Layouts.Transcript.byteSize a)
    (hk : ∀ a : Word, top + 18446744073709550912#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hT : TranscriptAtT env X (regs .x10)) (hP : X.getMem (regs .x10 + 328#64) = M.getMem (regs .x10 + 328#64)) :
    NM env ret top regs m lv X ∧ RdW top lv X ∧
      (∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat < 18446744073709551368 →
        X.getMem (top + c) = M.getMem (top + c)) ∧
      ∀ a : Word, top.toNat - 704 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a := by
  have hlay := env.layout
  obtain ⟨b1, rd1⟩ := base_call h.lv.base hlim htr hro hf hc hs (fun a ha => by
    rcases hout a ha with h | h
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inl h)) hk hT hP
  have FH := fr_hi_m (by omega) rd1 fun a ha => by
    rcases hout a ha with h | h
    · omega
    · unfold InRange at h; omega
  have hg := glued_rd h.lv hO0 (by omega) hf fun a ho => by
    rcases hout a ho with h | h
    · exact .inl (by omega)
    · exact .inr h
  refine ⟨nm_keep_m h b1 hf.1 (fun c h1 h2 _ => FH c (by omega) h2) hg,
    rdw_keep_m hRd (FH _ (by decide) (by decide)) (FH _ (by decide) (by decide)) (FH _ (by decide) (by decide)),
    FH, rd1⟩

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **After `next_scalars(2)`** (step 265): `PC`, `RdW`, `NM`, the slot `sp + 0x1e8` a vector of `E`s unless
    `Err`. -/
def N1 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (X : MachineState) : Prop :=
  PC top R X ∧ RdW top lv X ∧ NM env ret top regs m lv X ∧
    (X.getMem (top + 18446744073709551400#64) ≠ 18446744073709551615#64 →
      VecT env X (top + 18446744073709551400#64) 16)

/-- `BInv`'s facts part 6 carries. -/
theorem of_binv {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {lv : Nat} {R : Reg → Word}
    {X : MachineState} (h : BInv env ret top regs m lv R X) :
    PC top R X ∧ RdW top lv X ∧ NM env ret top regs m lv X := by
  obtain ⟨h2, h19, -, -, -, -, -, -, -, h26, h22, -, h27, -, s1, -, -, s2, -, -, hRd, hLv⟩ := h
  exact ⟨⟨h2, h19, h26, h22, h27⟩, hRd, ⟨hLv, s1, s2⟩⟩

set_option rv_sym.heap true in
/-- **`next_scalars(2)`** (steps 260 to 264) into the slot `sp + 0x1e8`, from `BInv` at a non-final level. -/
theorem ns1_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 704 + needN ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hok : ∀ R X, N1 env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 530, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, BInv env ret top regs m lv R X ∧
      X.getMem (top + 18446744073709551152#64) ≠ X.getMem (top + 18446744073709551128#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 520, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨hBI, -⟩
  obtain ⟨⟨h2, h19, h26, h22, h27⟩, hRd, hN⟩ := of_binv hBI
  clear hBI
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hw8 : M.getMem (top + 18446744073709551160#64) = regs .x10 := hN.lv.w.2.2.2.2.2.2.2.2.2.2.2.1
  have hR := And.intro h2 (And.intro h19 hw8)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 h27))))
  clear hN hRd h26 h22 h27
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rw [← hw8] at t1 t2 t3 t4 t5 t6 t7 t8 t9 o1 o2 o3 o4
  rv_symT hp stop [530] with [hL, hlim] using [hns]
  rw [hw8] at *
  obtain ⟨hN, hRd, h26, h22, h27⟩ := hX.down
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  obtain ⟨hN1, hRd1, FH, -⟩ := nm_call hN hRd hO0 hlim htr hro hret1_14 hret1_31 hret1_15 (fun a ha => by
    simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize, Layouts.Transcript.byteSize,
      Layouts.Transcript.stream_offset] at ha ⊢
    rw [e400] at ha
    rcases ha with h | h | h
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
    · have h26 := hret1_26
      simp only [Layouts.Transcript.byteSize] at h26
      subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩) keep1_1 hT1 hret1_29
  refine hok _ _ ⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (FH _ (by decide) (by decide)) (FH _ (by decide) (by decide))
    (FH _ (by decide) (by decide)) h2.symm h19.symm rfl rfl rfl, hRd1, hN1, hret1_30⟩

end Rv64mc.Proof.Whir.VerifyWhirT

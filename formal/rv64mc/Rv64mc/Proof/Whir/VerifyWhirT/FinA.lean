/-
  Rv64mc.Proof.Whir.VerifyWhirT.FinA

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 7, the final level: what memory keeps through it
  (`FinM`: the level's facts `LvM` and the subspace's two vectors at `sp + 0x140`, `sp + 0x158`), how it crosses a call
  writing at most frame words at or above `sp + 0x1c8` and the transcript (`fin_call`) and a store into a frame word it
  does not read (`fin_slot`), and the first step: `next_scalars((1 << mu) + fold_count)` (template steps 649 to 658,
  program counters 1298 to 1316) into the slot `sp + 0x1e8`.

  ## Main definitions

  * `FinM`, `F1Inv`

  ## Main results

  * `fin_keep`, `fin_call`, `fin_slot`, `f1_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.After

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **What memory keeps through the final level**: `LvM` and the subspace's two vectors of `usize` (`sp + 0x140`,
    `sp + 0x158`), which `Subspace::at` reads. -/
def FinM (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (X : MachineState) : Prop :=
  LvM env ret top regs m lv X ∧ VecT env X (top + 18446744073709551232#64) 8 ∧
    VecT env X (top + 18446744073709551256#64) 8

/-- A frame offset `c` read as an address `top + c` of the frame, as a number. -/
theorem fr_toNat_f {top c : Word} (h1 : 704 ≤ top.toNat) (h2 : 18446744073709550912 ≤ c.toNat) :
    (top + c).toNat + 18446744073709551616 = top.toNat + c.toNat := by
  rw [BitVec.toNat_add]; have := c.isLt; omega

/-- A word of the final level's scratch (the five spills `sp + 0x110` to `sp + 0x138` but `mu`) lies in the round
    loop's scratch. -/
theorem in_scr5 {t a : Nat} (h : ¬ (t - 440 ≤ a ∧ a < t - 320)) :
    ¬ (t - 432 ≤ a ∧ a < t - 416) ∧ ¬ (t - 408 ≤ a ∧ a < t - 384) := by
  refine ⟨fun ⟨h1, h2⟩ => h ⟨(Nat.sub_le_sub_left (by decide) _).trans h1,
    h2.trans_le (Nat.sub_le_sub_left (by decide) _)⟩, fun ⟨h1, h2⟩ => h ⟨(Nat.sub_le_sub_left (by decide) _).trans h1,
    h2.trans_le (Nat.sub_le_sub_left (by decide) _)⟩⟩

/-- **`FinM` kept** by a memory with `BaseM`, `NEXT` no lower, agreeing on the frame words of `[top - 600, top - 248)`
    but the final level's spills (`[top - 432, top - 416)` and `[top - 408, top - 384)`) and on `glued`'s buffer. -/
theorem fin_keep {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv : Nat}
    (hF : FinM env ret top regs m lv M) (hB : BaseM env ret top regs m X)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hlim : 704 ≤ top.toNat)
    (hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → X.getMem a = M.getMem a)
    (hg : ∀ b : Word, (vecPtr M (top + 18446744073709551320#64)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
        80 * (vecCap M (top + 18446744073709551320#64)).toNat → X.getMem b = M.getMem b) :
    FinM env ret top regs m lv X := by
  obtain ⟨hL, h1, h2⟩ := hF
  have kw : ∀ c : Word, 18446744073709551232 ≤ c.toNat → c.toNat < 18446744073709551280 →
      X.getMem (top + c) = M.getMem (top + c) := fun c c1 c2 => by
    have e := fr_toNat_f (c := c) hlim (by omega)
    exact hk _ (by omega) (by omega) (by omega) (by omega)
  refine ⟨lvm_keep hL hB hn hlim (fun a a1 a2 a3 => hk a a1 a2 (in_scr5 a3).1 (in_scr5 a3).2) hg,
    vecT_of3 h1 hn (kw _ (by decide) (by decide)) (kw _ (by decide) (by decide)) (kw _ (by decide) (by decide)),
    vecT_of3 h2 hn (kw _ (by decide) (by decide)) (kw _ (by decide) (by decide)) (kw _ (by decide) (by decide))⟩

/-- **`FinM` across a call** from `sp` writing at most frame words of `[top - 248, top - 104)` and the transcript,
    which it leaves `TranscriptAtT` with its proof's address; every other frame word read as before. -/
theorem fin_call {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState} {lv : Nat}
    {out' : Word → Prop} (hF : FinM env ret top regs m lv M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (htr : top.toNat ≤ (regs .x10).toNat) (hro : top.toNat ≤ (regs .x15).toNat)
    (hf : env.Frame (top + 18446744073709550912#64) out' M X) (hc : X.code = M.code) (hs : env.Static X)
    (hout : ∀ a, out' a → (top.toNat - 248 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨
      InRange (regs .x10) Layouts.Transcript.byteSize a)
    (hk : ∀ a : Word, top + 18446744073709550912#64 ≤ a → ¬ out' a → X.getMem a = M.getMem a)
    (hT : TranscriptAtT env X (regs .x10)) (hP : X.getMem (regs .x10 + 328#64) = M.getMem (regs .x10 + 328#64)) :
    FinM env ret top regs m lv X ∧ (∀ a : Word, top.toNat - 704 ≤ a.toNat → ¬ out' a → X.getMem a = M.getMem a) ∧
      ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat < top.toNat - 248 → X.getMem a = M.getMem a := by
  have hLv := hF.1
  have hlay := env.layout
  obtain ⟨b1, rd1⟩ := base_call hLv.base hlim htr hro hf hc hs (fun a ha => by
    rcases hout a ha with h | h
    · exact .inl ⟨(Nat.sub_le_sub_left (by decide) _).trans h.1, h.2⟩
    · exact .inr (.inl h)) hk hT hP
  refine ⟨fin_keep hF b1 hf.1 (by omega)
    (fun a h1 h2 _ _ => rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ho => ?_)
    (glued_rd hLv hO0 (by omega) hf fun a ho => ?_), rd1, fun a h1 h2 => rd1 a h1 fun ho => ?_⟩
  · rcases hout a ho with h | h
    · omega
    · unfold InRange at h; omega
  · rcases hout a ho with h | h
    · exact .inl (by omega)
    · exact .inr h
  · rcases hout a ho with h | h
    · exact absurd h.1 (Nat.not_le.2 h2)
    · unfold InRange at h; omega

/-- **`FinM` across a store into a frame word** below the slots that it does not read: below `top - 600`, in the
    final level's spills, or at or above `top - 248`. -/
theorem fin_slot {env : Env} {ret top a v : Word} {regs : Reg → Word} {m M : MachineState} {lv : Nat}
    (hF : FinM env ret top regs m lv M) (hO0 : OwnedT env m top (regs .x10))
    (hlim : env.stackLimit.toNat + 704 ≤ top.toNat) (hlo : top.toNat - 704 ≤ a.toNat) (hhi : a.toNat + 112 ≤ top.toNat)
    (ha : a.toNat + 600 < top.toNat ∨ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) ∨
      (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) ∨ top.toNat - 248 ≤ a.toNat) :
    FinM env ret top regs m lv (M.setMem a v) ∧ env.next (M.setMem a v) = env.next M := by
  have hB := hF.1.base
  have hlay := env.layout
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hB.1.1.1 hB.1.1.2.1
  obtain ⟨b2, n2⟩ := base_slot hB hO0 hlim hnx hlo (by omega)
  have kS : ∀ b : Word, b ≠ a → (M.setMem a v).getMem b = M.getMem b := fun b h => MachineState.getMem_setMem_ne h
  refine ⟨fin_keep hF b2 (by rw [n2]) (by omega) (fun b h1 h2 h3 h4 => kS b (Tactic.ne_of_toNat ?_)) ?_, n2⟩
  · intro e
    rw [e] at h1 h2 h3 h4
    rcases ha with h | h | h | h
    · omega
    · exact h3 h
    · exact h4 h
    · omega
  · intro b h1 h2
    have hgl := hF.1.g.1.2.1.2.2.1
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq] at hgl
    have hn1 := hB.1.1.2.1
    rcases hgl with h | ⟨-, h, -⟩
    · omega
    · unfold Env.Live at h
      exact kS b (Tactic.ne_of_toNat (by omega))

/-- **After `next_scalars` of the final level** (step 659): the stack pointer, the transcript `x20`, the level `x18`,
    `alphas`' length `x27`, the rounds' pointer `x26` and length `x22`; `FinM`; the slot `sp + 0x1e8` a vector of
    `E`s unless `Err`. -/
def F1Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ R .x20 = regs .x10 ∧ R .x18 = BitVec.ofNat 64 lv ∧
    R .x27 = vecLen M (top + 18446744073709551296#64) ∧ R .x26 = vecPtr M (top + 18446744073709551344#64) ∧
    R .x22 = vecLen M (top + 18446744073709551344#64) ∧ FinM env ret top regs m lv M ∧
    (M.getMem (top + 18446744073709551400#64) ≠ 18446744073709551615#64 →
      VecT env M (top + 18446744073709551400#64) 16)

/-- A word of `[top - 320, top - 248)` (the vectors' headers) is a frame word `FinM` reads, not a spill. -/
theorem hdr_fw {t a : Nat} (h1 : t ≤ a + 320) (h2 : a + 248 < t) (h3 : 704 ≤ t) :
    t - 600 ≤ a ∧ a < t - 248 ∧ ¬ (t - 432 ≤ a ∧ a < t - 416) ∧ ¬ (t - 408 ≤ a ∧ a < t - 384) := by
  omega

/-- Three frame vectors' headers kept by a memory agreeing on the frame words of `[top - 600, top - 248)` but the
    final level's spills. -/
theorem hdrs_keep {top : Word} {M X : MachineState} (hlim : 704 ≤ top.toNat)
    (hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → X.getMem a = M.getMem a)
    (c : Word) (hc : c = 18446744073709551296#64 ∨ c = 18446744073709551320#64 ∨ c = 18446744073709551344#64) :
    vecCap X (top + c) = vecCap M (top + c) ∧ vecPtr X (top + c) = vecPtr M (top + c) ∧
      vecLen X (top + c) = vecLen M (top + c) := by
  obtain ⟨-, -, cM, pM, lM⟩ := Runtime.SavedT.hdr_at top c M
  obtain ⟨-, -, cX, pX, lX⟩ := Runtime.SavedT.hdr_at top c X
  have kw : ∀ d : Word, 18446744073709551296 ≤ d.toNat → d.toNat < 18446744073709551368 →
      X.getMem (top + d) = M.getMem (top + d) := fun d d1 d2 => by
    have e := fr_toNat_f (c := d) hlim (by omega)
    obtain ⟨f1, f2, f3, f4⟩ := hdr_fw (t := top.toNat) (a := (top + d).toNat) (by omega) (by omega) (by omega)
    exact hk _ f1 f2 f3 f4
  rw [cX, cM, pX, pM, lX, lM]
  rcases hc with rfl | rfl | rfl <;>
    exact ⟨kw _ (by decide) (by decide), kw _ (by decide) (by decide), kw _ (by decide) (by decide)⟩

set_option rv_sym.heap true in
/-- **The final level's `next_scalars`** (steps 649 to 658): `(1 << mu) + fold_count` scalars into the slot
    `sp + 0x1e8`, from `BInv` at the final level, to `F1Inv`. -/
theorem f1_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 704 + needN ≤ need)
    (hns : Transcript.NextScalarsT.specT env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hok : ∀ R M, F1Inv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1318, ret, top⟩ :: rest, R, M⟩) :
    ∀ R X, BInv env ret top regs m lv R X ∧
      X.getMem (top + 18446744073709551152#64) = X.getMem (top + 18446744073709551128#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨⟨h2, -, -, h18, -, -, -, -, -, h26, h22, -, h27, -, hV1, -, -, hV2, -, -, -, hLv⟩, hfin⟩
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
  have hx18 : R .x18 = BitVec.ofNat 64 lv := by rw [h18, ← hfin]; exact hLv.w.1
  have hx8 := hLv.w.2.2.2.2.2.2.2.2.2.2.2.1
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro (And.intro hLv (And.intro hV1 hV2)) (And.intro hx18 (And.intro h26
    (And.intro h22 h27))))
  clear hLv hV1 hV2 hx18 h26 h22 h27 h18 hfin
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  have htr' := htr
  rw [← hx8] at t1 t2 t3 t4 t5 t6 t7 t8 t9 o1 o2 o3 o4 htr'
  rv_symT hp stop [1318] with [hL, hlim] using [hns]
  obtain ⟨hF, hx18, h26, h22, h27⟩ := hX.down
  rw [hx8] at hret1_14 hret1_16 hret1_17 hret1_18 hret1_19 hret1_20 hret1_21 hret1_22 hret1_23
  rw [hx8] at hret1_24 hret1_26 hret1_29 keep1_1
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have e400 : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
  have hout : ∀ a, NextScalar.Out Layouts.ResultVecE.byteSize (updReg (Tactic.rf (R Reg.x0) L.s39.hi
      (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9)
      (top + 18446744073709551400#64) (regs Reg.x10)
      (1#64 <<< (X.getMem (top + 18446744073709551200#64) &&& 63#64).toNat + R Reg.x11) (R Reg.x13) (R Reg.x14)
      (R Reg.x15) (R Reg.x16) (R Reg.x17) (R Reg.x18) (R Reg.x19) (regs Reg.x10) (R Reg.x25) (R Reg.x22) (R Reg.x23)
      (R Reg.x24) (1#64 <<< (X.getMem (top + 18446744073709551200#64) &&& 63#64).toNat) (R Reg.x26) (R Reg.x27)
      (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 2636#64)) X a →
      (top.toNat - 248 ≤ a.toNat ∧ a.toNat + 104 < top.toNat) ∨
        InRange (regs .x10) Layouts.Transcript.byteSize a := fun a ha => by
    simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize, Layouts.Transcript.byteSize,
      Layouts.Transcript.stream_offset] at ha ⊢
    rcases ha with h | h | h
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
    · have h26 := hret1_26
      simp only [Layouts.Transcript.byteSize] at h26
      subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩
  obtain ⟨hF1, rd, -⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_31 hret1_15 hout keep1_1 hT1 hret1_29
  have hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = X.getMem a :=
    fun a h1 h2 _ _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ho => by
      rcases hout a ho with h | h
      · omega
      · unfold InRange at h; omega
  obtain ⟨-, -, lA⟩ := hdrs_keep (by omega) hk _ (.inl rfl)
  obtain ⟨-, pR, lR⟩ := hdrs_keep (by omega) hk _ (.inr (.inr rfl))
  apply hok
  exact ⟨rfl, hx8, hx18, h27.trans lA.symm, h26.trans pR.symm, h22.trans lR.symm, hF1, hret1_30⟩

end Rv64mc.Proof.Whir.VerifyWhirT

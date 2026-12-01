/-
  Rv64mc.Proof.Whir.VerifyWhirB.FinAB

  The final level's first four calls in `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort proof
  (template steps 649 to 710, `VerifyWhirT.f1_ok`'s to `f4_ok`'s): `next_scalars(2^mu + F)` with no abort (`NsW`),
  the count `cN` (`mu` from the frame word `sp + 0x120`, `F` the rounds' capacity, `cnt_word`) and `x25 = 2^mu`;
  `grind_check(17)` (`GcW`), the folded scalars' count spilled; `sample_queries(q)` (`SqW`), the bound check's panic
  dead and the ground tag restored (`q ≥ 1`); `merkle` (`MkW`) at `leafN lv F` words, its rows. Each part carries
  `RB` with the budget of its stage (`finK_eq`, `fA`, `fS`, `fM`).

  ## Main results

  * `one_shl_eq`, `cnt_word`, `live_of_vecT`, `spill_scr`, `spill_ne_scr`, `f1_okB`, `f2_okB`, `f3_okB`, `f4_okB`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.FinDefs
import Rv64mc.Proof.Whir.VerifyWhirB.MidA
import Rv64mc.Proof.Whir.VerifyWhirB.MidD
import Rv64mc.Proof.Whir.VerifyWhirB.MidG

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (BInv F1Inv F2Inv F3Inv F4Inv FinM fin_call fin_slot hdrs_keep)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `1 << (w & 63)` is `2^k` for a word `w` of value `k < 64`. -/
theorem one_shl_eq {w : Word} {k : Nat} (hw : w.toNat = k) (hk : k < 64) :
    (1#64 <<< (w &&& 63#64).toNat : Word) = BitVec.ofNat 64 (2 ^ k) := by
  have e : (w &&& 63#64).toNat = k := by
    rw [BitVec.toNat_and, hw]
    have := Nat.and_two_pow_sub_one_eq_mod k 6
    rw [show (63#64 : Word).toNat = 2 ^ 6 - 1 from rfl, this, Nat.mod_eq_of_lt (by omega)]
  apply BitVec.eq_of_toNat_eq
  rw [e, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp

/-- **The final level's count** `(1 << mu) + F` as a number. -/
theorem cnt_word {w f : Word} {k F : Nat} (hw : w.toNat = k) (hk : k ≤ 30) (hf : f.toNat = F) (hF : F ≤ 6) :
    ((1#64 <<< (w &&& 63#64).toNat) + f).toNat = 2 ^ k + F := by
  have h2 : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by decide) hk
  rw [one_shl_eq hw (by omega), BitVec.toNat_add, BitVec.toNat_ofNat, hf,
    Nat.mod_eq_of_lt (a := 2 ^ k) (by omega), Nat.mod_eq_of_lt (by omega)]

set_option rv_sym.heap true in
/-- **The final level's `next_scalars` with no abort** (steps 649 to 658): `(1 << mu) + F` scalars into the slot
    `sp + 0x1e8`, from `BInvB` at the final level with `finK` left, to `Fi1B` with `fA` left. -/
theorem f1_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 704 + needN ≤ need) (hns : NsW env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    (hok : ∀ R X, Fi1B env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1318, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, BInvB env ret top regs m fp N0 lv (finK regs m lv) R X ∧
      X.getMem (top + 18446744073709551152#64) = X.getMem (top + 18446744073709551128#64) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, X⟩ := by
  rintro R X ⟨hBB, hfin⟩
  have hlast := fin_last hBB hfin
  obtain ⟨hBI, hXL, hg, hal, hXB, -⟩ := hBB
  obtain ⟨h2, -, -, h18, h11, -, h10, h9, -, h26, h22, hfull, h27, h200, hV1, hl1, -, hV2, hl2, -, hRd, hLv⟩ := hBI
  obtain ⟨-, -, hlvL, hcap, -, -, -⟩ := xl_get hXL
  have hlen := DeriveConfigW.length_foldsOf (LOf regs)
  have hadm := DeriveConfigW.adm hLv.w.2.2.2.2.2.2.2.1
  have hL30 : LOf regs ≤ 30 := hadm.2.1
  have hF46 := folds_le (LOf regs) lv hlvL
  have hrl : (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv := by rw [hfull]; exact hcap
  have hF : (X.getMem (top + 18446744073709551144#64)).toNat = FOf (LOf regs) lv := by rw [← hRd.2]; exact hcap
  have hx9 : (R .x9).toNat = leafN lv (FOf (LOf regs) lv) := by
    have e144 : X.getMem (top + 18446744073709551144#64) = BitVec.ofNat 64 (FOf (LOf regs) lv) := by
      apply BitVec.eq_of_toNat_eq
      rw [hF, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [h9, h10, hLv.w.1, e144]
    exact leaf_word (by omega) hF46.1 hF46.2
  have hmu0 : (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv := by
    have hfs := fold_sum hlvL hadm.1
    rw [h200, hLv.w.2.2.2.2.2.2.2.2.1, BitVec.toNat_sub]
    change _ = (regs .x11).toNat - (aOf (regs .x11).toNat lv + FOf (regs .x11).toNat lv)
    have := (regs .x11).isLt
    have hal' : (vecLen X (top + 18446744073709551296#64)).toNat =
        aOf (regs .x11).toNat lv + FOf (regs .x11).toNat lv := hal
    rw [hal']
    change (aOf (regs .x11).toNat lv + FOf (regs .x11).toNat lv) + 2 ≤ (regs .x11).toNat at hfs
    omega
  have hmuL : muOf regs lv ≤ 30 := by unfold muOf; omega
  have hcnt : ((1#64 <<< (X.getMem (top + 18446744073709551200#64) &&& 63#64).toNat) + R .x11).toNat =
      cN regs lv := cnt_word hmu0 hmuL (by rw [h11]; exact hF) hF46.2
  have h25 : (1#64 <<< (X.getMem (top + 18446744073709551200#64) &&& 63#64).toNat : Word) =
      BitVec.ofNat 64 (2 ^ muOf regs lv) := one_shl_eq hmu0 (by omega)
  have hmu : (X.getMem (top + 18446744073709551200#64)).toNat = muOf regs lv ∧
      (vecLen X (top + 18446744073709551232#64)).toNat = muOf regs lv + 1 ∧
      (vecLen X (top + 18446744073709551256#64)).toNat = muOf regs lv + 1 ∧
      (vecLen X (top + 18446744073709551344#64)).toNat = FOf (LOf regs) lv :=
    ⟨hmu0, by rw [hl1, hmu0], by rw [hl2, hmu0], hrl⟩
  have hB := hLv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hsp := sp_base hB hpre hre hnx (by omega) hCB.sp
  have hbN : (env.next X).toNat + nsN (cN regs lv) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hXB
    rw [finK_eq] at hb
    generalize fA regs m lv = P at hb
    generalize nsN (cN regs lv) = S at hb ⊢
    omega
  have hP := PLift.up hpre
  clear hpre
  have hx18 : R .x18 = BitVec.ofNat 64 lv := by rw [h18, ← hfin]; exact hLv.w.1
  have hx8 := hLv.w.2.2.2.2.2.2.2.2.2.2.2.1
  rv_introT h2
  have hX := PLift.up (And.intro (And.intro hLv (And.intro hV1 hV2)) (And.intro hx18 (And.intro h26
    (And.intro h22 (And.intro h27 (And.intro hXL (And.intro hal (And.intro hXB (And.intro hmu hx9)))))))))
  clear hLv hV1 hV2 hx18 h26 h22 h27 h18 hfin hXL hal hXB hmu hx9
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rw [← hx8] at t1 t2 t3 t4 t5 t6 t7 t8 t9 o1 o2 o3 o4 hsp hg
  rv_symT hp stop [1318] with [hL, hlim] using [hns]
  · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hg
  · rw [nsN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hcnt)]
    exact hbN
  rw [hx8] at *
  obtain ⟨hF, hx18, h26, h22, h27, hXL, hal, hXB, hmu, hx9⟩ := hX.down
  have hlay := env.layout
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
  obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_34 hret1_15 hout keep1_1 hT1 hret1_29
  have hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = X.getMem a :=
    fun a h1 h2 _ _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  obtain ⟨-, -, lA⟩ := hdrs_keep (by omega) hk _ (.inl rfl)
  obtain ⟨-, pR, lR⟩ := hdrs_keep (by omega) hk _ (.inr (.inr rfl))
  have kF : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat < 18446744073709551368 →
      m1.getMem (top + c) = X.getMem (top + c) := fun c h1 h2 => by
    have e := VerifyWhirT.fr_toNat_f (c := c) (by omega : 704 ≤ top.toNat) h1
    exact rd _ (by omega) (by omega)
  have hn1 := hret1_33
  rw [nsN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hcnt)] at hn1
  refine hok _ _ ⟨⟨rfl, hx8, hx18, h27.trans lA.symm, h26.trans pR.symm, h22.trans lR.symm, hF1, hret1_30⟩,
    ?_, hret1_31,
    ⟨by rw [kF _ (by decide) (by decide)]; exact hmu.1,
      by rw [len_keep (kF (18446744073709551232#64 + 16#64) (by decide) (by decide))]; exact hmu.2.1,
      by rw [len_keep (kF (18446744073709551256#64 + 16#64) (by decide) (by decide))]; exact hmu.2.2.1,
      by rw [len_keep (kF (18446744073709551344#64 + 16#64) (by decide) (by decide))]; exact hmu.2.2.2⟩,
    h25, hx9, fun h => by
      have := hret1_32 h
      rw [show top + 18446744073709551400#64 + 16#64 = top + 18446744073709551416#64 by
        rw [BitVec.add_assoc]; rfl] at this
      exact this.trans hcnt⟩
  refine rb_frame ⟨hXL, hal, hXB⟩ hF.1.g.1 hret1_14 (fun b hb => ?_) ?_ (by omega)
    fun a h1 h2 _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  · rcases hout b hb with h | h
    · omega
    · unfold InRange at h; omega
  · rw [finK_eq]
    exact Nat.le_trans (Nat.add_le_add_right hn1 _) (Nat.le_of_eq (Nat.add_assoc _ _ _))

/-- A vector's elements live: its buffer below `NEXT`, unless empty. -/
theorem live_of_vecT {env : Env} {M : MachineState} {a : Word} {s : Nat} (h : VecT env M a s)
    (hn : (vecLen M a).toNat ≠ 0) : (vecPtr M a).toNat + s * (vecLen M a).toNat ≤ (env.next M).toNat := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := h
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
    ← Runtime.VecHdrT.vecPtr_eq] at hb
  rcases hb with hb | ⟨-, hb, -⟩
  · omega
  · unfold Env.Live at hb
    have : s * (vecLen M a).toNat ≤ (vecCap M a).toNat * s := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hl
    omega

/-- The spill `sp + 0x118` lies in the round loop's scratch. -/
theorem spill_scr {t a : Nat} (e : a = t - 424) (h : 704 ≤ t) : t - 440 ≤ a ∧ a < t - 320 := by omega

set_option rv_sym.heap true in
/-- **The final level's scalars checked with no abort** (steps 659 to 668): `next_scalars`' `Err` to the exit, the
    pointer kept, the count `cN` spilled, `grind_check(17)`, to `Fi2B`. -/
theorem f2_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needG : Nat} (hnG : 704 + needG ≤ need) (hgc : GcW env p L.grindCheck.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ VerifyWhirT.BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R X, Fi2B env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1338, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, Fi1B env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1318, ret, top⟩ :: rest, R, X⟩ := by
  intro R M ⟨⟨h2, h20, h18, h27, h26, h22, hF, hV⟩, hRB, hg, hFV, h25, hx9, hcn⟩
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
  have hX := PLift.up (And.intro hF (And.intro hV (And.intro h18 (And.intro h27 (And.intro h26 (And.intro h22
    (And.intro hRB (And.intro hg (And.intro hFV (And.intro h25 (And.intro hx9 hcn)))))))))))
  clear hF hV h18 h27 h26 h22 hRB hg hFV h25 hx9 hcn
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [1250, 1338] with [hL, hlim] using [hgc]
  all_goals
    obtain ⟨hF, hV, h18, h27, h26, h22, hRB, hg, hFV, h25, hx9, hcn⟩ := hX.down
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
  · exact hg
  · exact sp_base hsl.1.1.base hP.down hre hnx (by omega) hCB.sp
  obtain ⟨hF1, n1⟩ := hsl
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have o2' := o2
  simp only [Layouts.Transcript.byteSize] at o2'
  have hgo : ∀ a, GrindCheck.Out (updReg (Tactic.rf (R Reg.x0) L.s40.hi
      (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9)
      (regs Reg.x10) (17#64) (R Reg.x12) (R Reg.x13) (R Reg.x14) (R Reg.x15) (R Reg.x16) (R Reg.x17) (R Reg.x18)
      (18446744073709551615#64) (regs Reg.x10) (R Reg.x21) (R Reg.x22) (M.getMem (top + 18446744073709551408#64))
      (R Reg.x24) (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1
      (L.base + 2676#64)) (M.setMem (top + 18446744073709551192#64) (M.getMem (top + 18446744073709551416#64))) a →
      InRange (regs .x10) Layouts.Transcript.byteSize a := fun a ha => by
    simp only [GrindCheck.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Sponge.byteSize, Layouts.Transcript.byteSize, Layouts.Transcript.stream_offset] at ha ⊢
    rcases ha with h | h
    · exact ⟨by omega, by omega⟩
    · subst h; rw [toNat_add_ofNat (by omega)]; exact ⟨by omega, by omega⟩
  obtain ⟨hF2, rd, -⟩ := fin_call hF1 hO0 hlim htr hro hret1_14 hret1_32 hret1_15 (fun a ha => .inr (hgo a ha))
    keep1_1 hT1 hret1_29
  have hno : ∀ a : Word, a.toNat < top.toNat → ¬ GrindCheck.Out (updReg (Tactic.rf (R Reg.x0) L.s40.hi
      (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (R Reg.x8) (R Reg.x9)
      (regs Reg.x10) (17#64) (R Reg.x12) (R Reg.x13) (R Reg.x14) (R Reg.x15) (R Reg.x16) (R Reg.x17) (R Reg.x18)
      (18446744073709551615#64) (regs Reg.x10) (R Reg.x21) (R Reg.x22) (M.getMem (top + 18446744073709551408#64))
      (R Reg.x24) (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1
      (L.base + 2676#64)) (M.setMem (top + 18446744073709551192#64) (M.getMem (top + 18446744073709551416#64))) a :=
    fun a ha h => by have := hgo a h; unfold InRange at this; omega
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have kS : ∀ a : Word, a.toNat ≠ top.toNat - 424 →
      (M.setMem (top + 18446744073709551192#64) (M.getMem (top + 18446744073709551416#64))).getMem a = M.getMem a :=
    fun a ha => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))
  have hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a := fun a h1 h2 h3 _ =>
    (rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) (hno a (h2.trans_le (Nat.sub_le _ _)))).trans
      (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat fun e => h3 (VerifyWhirT.spill_in (by rw [e]; exact e1192))))
  have kF : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat < 18446744073709551368 →
      c ≠ 18446744073709551192#64 → m1.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 h3 => by
    have e := VerifyWhirT.fr_toNat_f (c := c) (by omega : 704 ≤ top.toNat) h1
    rw [rd _ (by omega) (hno _ (by omega))]
    refine kS _ fun h => h3 (BitVec.eq_of_toNat_eq ?_)
    rw [BitVec.toNat_ofNat]; omega
  obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk _ (.inl rfl)
  obtain ⟨-, pR, lR⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk _ (.inr (.inr rfl))
  have hS := VerifyWhirT.sliceE_of_vecT (hV hc) hnM
  have hcN := hcn hc
  have hlv := live_of_vecT (hV hc)
  obtain ⟨-, -, -, pS, lS⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  have k1192 : m1.getMem (top + 18446744073709551192#64) = M.getMem (top + 18446744073709551416#64) :=
    (rd _ (by omega) (hno _ (by omega))).trans MachineState.getMem_setMem_eq
  rw [pS, lS, show (18446744073709551400#64 : Word) + 8#64 = 18446744073709551408#64 by decide,
    show (18446744073709551400#64 : Word) + 16#64 = 18446744073709551416#64 by decide] at hS hlv
  rw [← k1192] at hS
  have hcp : 0 < cN regs lv := by have := Nat.two_pow_pos (muOf regs lv); unfold cN; omega
  have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by have := hret1_14.1; rwa [n1] at this
  have hF1' : env.Frame top Tactic.F M
      (M.setMem (top + 18446744073709551192#64) (M.getMem (top + 18446744073709551416#64))) :=
    VerifyWhirT.fr_store (Env.Frame.refl hnM) (by tn) (by tn)
  have h704 : 704 ≤ top.toNat := by omega
  have hRB1 := rb_frame (k' := fA regs m lv) hRB hF.1.g.1 hF1' (fun _ h => h.elim) (Nat.le_of_eq (by rw [n1])) h704
    fun a _ _ h3 => kS a fun e => h3 (spill_scr e h704)
  have hb31 : (env.next m1).toNat ≤ (env.next M).toNat := by simpa using hret1_31
  refine hok _ _ ⟨⟨rfl, rfl, rfl, h18, h27.trans lA.symm, h26.trans pR.symm, h22.trans lR.symm, hS, hF2⟩,
    rb_frame hRB1 hF1.1.g.1 hret1_14 (fun b hb => by have := hgo b hb; unfold InRange at this; omega)
      (by rw [n1]; exact Nat.add_le_add_right hb31 _) h704
      fun a h1 h2 _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) (hno a (h2.trans_le (Nat.sub_le _ _))),
    ⟨by rw [kF _ (by decide) (by decide) (by decide)]; exact hFV.1,
      by rw [len_keep (kF (18446744073709551232#64 + 16#64) (by decide) (by decide) (by decide))]; exact hFV.2.1,
      by rw [len_keep (kF (18446744073709551256#64 + 16#64) (by decide) (by decide) (by decide))]; exact hFV.2.2.1,
      by rw [len_keep (kF (18446744073709551344#64 + 16#64) (by decide) (by decide) (by decide))]
         exact hFV.2.2.2⟩,
    h25, hx9, ⟨by rw [k1192]; exact hcN, ?_⟩⟩
  have := hlv (by rw [hcN]; exact Nat.pos_iff_ne_zero.1 hcp)
  rw [hcN] at this
  exact this.trans hn1

set_option rv_sym.heap true in
/-- **The final level's queries sampled with no abort** (steps 669 to 692): `grind_check`'s `Err` to the exit, the
    level's query count `q` (the panic past the queries' slice dead), `sample_queries(q)` with `sqN q` of heap, to
    `Fi3B` with the tag restored. -/
theorem f3_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needP : Nat} (hnS : 704 + needS ≤ need) (hnP : 704 + needP ≤ need)
    (hsq : SqW env p L.sampleQueries.idx needS) (hpb : Aborts env p L.panicBoundsCheck.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ VerifyWhirT.BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R X, Fi3B env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1388, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, Fi2B env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1338, ret, top⟩ :: rest, R, X⟩ := by
  intro R M ⟨⟨h2, h19, h20, h18, h27, h26, h22, hS, hF⟩, hRB, hFV, h25, hx9, hFd⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hsp := sp_base hB hpre hre hnx (by omega) hCB.sp
  have hx8 := hF.1.w.2.2.2.2.2.2.2.2.2.2.2.1
  have hQ := hF.1.w.2.2.2.2.2.2.2.1
  have hlv := hF.1.w.2.1
  have hql := hF.1.w.2.2.1
  have hlvL := (xl_get hRB.1).2.2.1
  have hq0 := q_pos hQ hlvL
  have hqw : (M.getMem (M.getMem (top + 18446744073709551104#64) + BitVec.ofNat 64 lv <<< 3)).toNat =
      qOf regs lv := by
    obtain ⟨qs, hqs, hqll, hd⟩ := hQ
    have hlt : lv < (qs.map (BitVec.ofNat 64)).length := by
      rw [List.length_map]; rw [← hql, hqll] at hlv; simp only [BitVec.toNat_ofNat] at hlv
      exact lt_of_lt_of_le hlv (Nat.mod_le _ _)
    rw [VerifyWhirT.shl3_eq, Spec.Whir.DataWords.getMem hd hs0 hlt, List.getElem_map]
    rw [List.length_map] at hlt
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (qs_bound hqs _ (List.getElem_mem hlt)).2]
    simp only [qOf, qsOf, hqs, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  have hbS : (env.next M).toNat + sqN (qOf regs lv) ≤ env.heapEnd.toNat := by
    have hb := xb_fit hRB.2.2
    change _ + (sqN (qOf regs lv) + fS regs m lv) ≤ _ at hb
    generalize fS regs m lv = P at hb
    generalize sqN (qOf regs lv) = S at hb ⊢
    omega
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h19 (And.intro h20 h18))
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h27 (And.intro h26 (And.intro h22 (And.intro hRB
    (And.intro hFV (And.intro h25 (And.intro hx9 hFd)))))))))
  clear hF hS h27 h26 h22 hRB hFV h25 hx9 hFd
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  have htr' := htr
  rw [← hx8] at t1 t2 t3 t4 t5 t6 t7 t8 t9 o1 o2 o3 o4 htr' hsp
  rv_symT hp stop [1250, 1388] with [hL, hlim] using [hsq, hpb]
  all_goals
    obtain ⟨hF, hS, h27, h26, h22, hRB, hFV, h25, hx9, hFd⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
  all_goals try (apply hexit; exact ⟨rfl, hB⟩)
  all_goals try
    have hj : lv < (M.getMem (top + 18446744073709551112#64)).toNat := by
      have := BitVec.lt_def.1 hc
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlv.trans (BitVec.isLt _))] at this
    have hq := VerifyWhirT.q_ld hW hQ hj
    first | exact hq.1 | exact hq.2
  · intro _ _ _ _ _ _
    exfalso
    have := BitVec.le_def.1 hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hlv.trans (BitVec.isLt _)), hql] at this
    omega
  · rw [sqN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hqw)]
    exact hbS
  rw [hx8] at *
  have hT1 : TranscriptAtT env m2 (regs .x10) :=
    ⟨⟨hret2_16, hret2_17, hret2_18, hret2_19⟩, hret2_20, hret2_21, hret2_22, hret2_23, hret2_24⟩
  obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret2_14 hret2_33 hret2_15
    (fun a ha => VerifyWhirT.slot_out (top := top) (by decide) (by omega) rfl rfl hret2_26 ha) keep2_1 hT1 hret2_29
  have hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m2.getMem a = M.getMem a := fun a h1 h2 _ _ =>
    rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m2) (by omega) hk _ (.inl rfl)
  obtain ⟨-, pR, lR⟩ := hdrs_keep (top := top) (M := M) (X := m2) (by omega) hk _ (.inr (.inr rfl))
  have kF : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat < 18446744073709551368 →
      m2.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    have e := VerifyWhirT.fr_toNat_f (c := c) (by omega : 704 ≤ top.toNat) h1
    exact rd _ (by omega) (by omega)
  have k1192 := kF 18446744073709551192#64 (by decide) (by decide)
  have hn2 : (env.next M).toNat ≤ (env.next m2).toNat := hret2_14.1
  have hb2 := hret2_32
  rw [sqN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hqw)] at hb2
  obtain ⟨-, -, -, -, le2⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 m2
  simp only [BitVec.reduceAdd] at le2
  refine hok _ _ ⟨⟨rfl, rfl, h27.trans lA.symm, h26.trans pR.symm, h22.trans lR.symm, by rw [k1192]; exact hS, hF1,
      fun h => (hret2_30 h).1⟩,
    rb_frame hRB hF.1.g.1 hret2_14 (fun b hb => ?_) ?_ (by omega) fun a h1 h2 _ =>
      rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2,
    ⟨by rw [kF _ (by decide) (by decide)]; exact hFV.1,
      by rw [len_keep (kF (18446744073709551232#64 + 16#64) (by decide) (by decide))]; exact hFV.2.1,
      by rw [len_keep (kF (18446744073709551256#64 + 16#64) (by decide) (by decide))]; exact hFV.2.2.1,
      by rw [len_keep (kF (18446744073709551344#64 + 16#64) (by decide) (by decide))]; exact hFV.2.2.2⟩,
    h25, rfl, hx9, ⟨by rw [k1192]; exact hFd.1, le_trans hFd.2 hn2⟩,
    fun h => ⟨hret2_31 (by rw [hqw]; omega) h, by rw [← le2, (hret2_30 h).2]; exact hqw⟩⟩
  · rcases VerifyWhirT.slot_out (top := top) (tr := regs .x10) (by decide) (by omega) rfl rfl hret2_26 hb with h | h
    · omega
    · unfold InRange at h; omega
  · change _ ≤ _ + (sqN (qOf regs lv) + fS regs m lv)
    generalize fS regs m lv = P
    generalize sqN (qOf regs lv) = S at hb2 ⊢
    omega

/-- A spill `s = t - c` of the final level lies in the round loop's scratch. -/
theorem spill_ne_scr {t a s c : Nat} (e : s + c = t) (hc1 : 320 < c) (hc2 : c ≤ 440)
    (h : ¬ (t - 440 ≤ a ∧ a < t - 320)) : a ≠ s := by
  omega

-- The run over the two spills and `merkle`, with the B facts carried, exceeds the default budget.
set_option maxHeartbeats 365000 in
set_option rv_sym.heap true in
/-- **The final level's openings with no abort** (steps 694 to 710): `sample_queries`' `Err` to the exit, the
    spills, `merkle` over the `q` queries at `leafN lv F` words into `sp + 0x1e8`, to `Fi4B` with its rows. -/
theorem f4_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM : Nat} (hnM' : 704 + needM ≤ need) (hmk : MkW env p L.merkle.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ VerifyWhirT.BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R X, Fi4B env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1422, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, Fi3B env ret top regs m fp N0 lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1388, ret, top⟩ :: rest, R, X⟩ := by
  intro R M ⟨⟨h2, h20, h27, h26, h22, hS, hF, hV⟩, hRB, hFV, h25, h18, hx9, hFd, hGq⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hrw : Runtime.MemsetT.InWin env (regs .x15) 32 := hpre.2.2.2.2.1
  have hx15 := hF.1.w.2.2.2.2.2.2.2.2.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hOp := VerifyWhirT.base_openings hB hpre hre hnx (by omega)
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h20 h18)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h27 (And.intro h26 (And.intro h22 (And.intro hV
    (And.intro hRB (And.intro hFV (And.intro h25 (And.intro hx9 (And.intro hFd hGq)))))))))))
  clear hF hS h27 h26 h22 hV hRB hFV h25 hx9 hFd hGq
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  have hro' := hro
  rw [← hx15] at hrw hro'
  rv_symT hp stop [1250, 1422] with [hL, hlim] using [hmk]
  all_goals
    obtain ⟨hF, hS, h27, h26, h22, hV, hRB, hFV, h25, hx9, hFd, hGq⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
  all_goals try (apply hexit; exact ⟨rfl, hB⟩)
  all_goals
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
    have hs1 := fin_slot (a := top + 18446744073709551208#64) (v := R Reg.x21) hF hO0 hlim (by tn) (by tn)
      (.inr (.inr (.inl ⟨by tn, by tn⟩)))
    have hs2 := fin_slot (a := top + 18446744073709551216#64) (v := R Reg.x27) hs1.1 hO0 hlim (by tn) (by tn)
      (.inr (.inr (.inl ⟨by tn, by tn⟩)))
    obtain ⟨-, -, -, pS, lS⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
    simp only [BitVec.reduceAdd] at pS lS
    have hq : (M.getMem (top + 18446744073709551416#64)).toNat = 0 ∨
        (Runtime.MemsetT.InWin env (M.getMem (top + 18446744073709551408#64))
          (8 * (M.getMem (top + 18446744073709551416#64)).toNat) ∧
          (M.getMem (top + 18446744073709551408#64)).toNat % 8 = 0) := by
      have := VerifyWhirT.sliceU_of_vecT (hV hc) hnM
      rwa [pS, lS] at this
    have hq' : (M.getMem (top + 18446744073709551416#64)).toNat = qOf regs lv := (hGq hc).2
  · exact hs2.1.1.base.2.1.2.2.2.2.2
  · exact VerifyWhirT.base_openings hs2.1.1.base hP.down hre hnx (by omega)
  · exact hq
  · have hfit := xb_fit hRB.2.2
    rw [mkN_eq (q := qOf regs lv) (W := leafN lv (FOf (LOf regs) lv))
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hq')
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hx9)]
    change _ + (mkN (qOf regs lv) (leafN lv (FOf (LOf regs) lv)) + fM regs m lv) ≤ _ at hfit
    generalize fM regs m lv = K at hfit
    generalize mkN (qOf regs lv) (leafN lv (FOf (LOf regs) lv)) = P at hfit ⊢
    omega
  · exact sp_base hs2.1.1.base hP.down hre hnx (by omega) hCB.sp
  · rcases Nat.eq_zero_or_pos (M.getMem (top + 18446744073709551416#64)).toNat with h0 | h0
    · exact .inl h0
    · refine .inr (.inl ?_)
      have := live_of_vecT (hV hc) (by rw [lS]; omega)
      rw [pS, lS] at this
      rw [hs2.2, hs1.2]
      exact this
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  obtain ⟨hF1, -, rd⟩ := fin_call hs2.1 hO0 hlim htr hro hret1_14 hret1_33 hret1_15
    (fun a ha => VerifyWhirT.merkle_out (top := top) (by omega) rfl rfl hret1_26 ha) keep1_1 hT1 hret1_29
  have h704 : 704 ≤ top.toNat := by omega
  have e1208 : (top + 18446744073709551208#64).toNat + 408 = top.toNat := by tn
  have e1216 : (top + 18446744073709551216#64).toNat + 400 = top.toNat := by tn
  have hk : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a :=
    fun a h1 h2 _ h4 => by
      rw [rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2,
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (VerifyWhirT.spill_ne e1216 (by decide) (by decide) h4)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (VerifyWhirT.spill_ne e1208 (by decide) (by decide) h4))]
  obtain ⟨-, -, lA⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk _ (.inl rfl)
  obtain ⟨-, pR, lR⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk _ (.inr (.inr rfl))
  have kF : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat < 18446744073709551368 →
      c ≠ 18446744073709551208#64 → c ≠ 18446744073709551216#64 → m1.getMem (top + c) = M.getMem (top + c) :=
    fun c h1 h2 h3 h4 => by
      have e := VerifyWhirT.fr_toNat_f (c := c) h704 h1
      rw [rd (top + c) (by omega) (by omega), Transcript.getMem_setMem_off h4, Transcript.getMem_setMem_off h3]
  have k1192 := kF 18446744073709551192#64 (by decide) (by decide) (by decide) (by decide)
  have k1216 : m1.getMem (top + 18446744073709551216#64) = R .x27 := by
    rw [rd (top + 18446744073709551216#64) (by omega) (by omega)]
    simp (disch := decide) only [MachineState.getMem_setMem_eq]
  have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by
    have := hret1_14.1; rwa [hs2.2, hs1.2] at this
  have hFs : env.Frame top Tactic.F M
      ((M.setMem (top + 18446744073709551208#64) (R Reg.x21)).setMem (top + 18446744073709551216#64) (R Reg.x27)) :=
    VerifyWhirT.fr_store (VerifyWhirT.fr_store (Env.Frame.refl hnM) (by tn) (by tn)) (by tn) (by tn)
  have hRBs := rb_frame (k' := fS regs m lv) hRB hF.1.g.1 hFs (fun _ h => h.elim)
    (Nat.le_of_eq (by rw [hs2.2, hs1.2])) h704 fun a _ _ h3 => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (spill_ne_scr e1216 (by decide) (by decide) h3)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (spill_ne_scr e1208 (by decide) (by decide) h3))]
  have hb1 := hret1_32
  rw [mkN_eq (q := qOf regs lv) (W := leafN lv (FOf (LOf regs) lv))
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hq')
    (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hx9)] at hb1
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  have gr : Ground m1 (regs .x10) false := by
    have hg := (hGq hc).1
    unfold Ground at hg ⊢
    rw [keep1_1 _ (Tactic.le_of_toNat (by tn)) fun ho => ?_, get_slot_hi (by decide) h704 htr,
      get_slot_hi (by decide) h704 htr]
    · exact hg
    simp only [Merkle.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.ResultVecE.byteSize, Layouts.Transcript.opening_offset, e400] at ho
    rcases ho with h | h
    · omega
    · have h26 := hret1_26
      simp only [Layouts.Transcript.byteSize] at h26
      have := congrArg BitVec.toNat h
      rw [toNat_add_ofNat (by omega)] at this
      omega
  have e16 : top + 18446744073709551400#64 + 16#64 = top + 18446744073709551416#64 := by
    rw [BitVec.add_assoc]; rfl
  have e8 : top + 18446744073709551400#64 + 8#64 = top + 18446744073709551408#64 := by
    rw [BitVec.add_assoc]; rfl
  refine hok _ _ ⟨⟨rfl, rfl, rfl, h26.trans pR.symm, h22.trans lR.symm, by rw [k1192]; exact hS, hq,
      by rw [k1216, h27, lA], hF1, hret1_30⟩,
    rb_frame hRBs hs2.1.1.g.1 hret1_14 (fun b hb => ?_) ?_ h704 (fun a h1 h2 _ =>
      rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2), gr,
    ⟨by rw [kF _ (by decide) (by decide) (by decide) (by decide)]; exact hFV.1,
      by rw [len_keep (kF (18446744073709551232#64 + 16#64) (by decide) (by decide) (by decide) (by decide))]
         exact hFV.2.1,
      by rw [len_keep (kF (18446744073709551256#64 + 16#64) (by decide) (by decide) (by decide) (by decide))]
         exact hFV.2.2.1,
      by rw [len_keep (kF (18446744073709551344#64 + 16#64) (by decide) (by decide) (by decide) (by decide))]
         exact hFV.2.2.2⟩,
    h25, rfl, ⟨by rw [k1192]; exact hFd.1, le_trans hFd.2 hn1⟩, hq', fun h => ?_⟩
  · rcases VerifyWhirT.merkle_out (top := top) (tr := regs .x10) (by omega) rfl rfl hret1_26 hb with h | h
    · omega
    · unfold InRange at h; omega
  · rw [hs2.2, hs1.2]
    change _ ≤ _ + (mkN (qOf regs lv) (leafN lv (FOf (LOf regs) lv)) + fM regs m lv)
    generalize fM regs m lv = K
    generalize mkN (qOf regs lv) (leafN lv (FOf (LOf regs) lv)) = P at hb1 ⊢
    omega
  · obtain ⟨hl, hr⟩ := hret1_31 h
    simp only [e16, e8] at hl hr
    refine ⟨hl.trans hq', fun j hj => ?_⟩
    rw [hr j (by rw [hq']; exact hj)]
    exact hx9

end Rv64mc.Proof.Whir.VerifyWhirB

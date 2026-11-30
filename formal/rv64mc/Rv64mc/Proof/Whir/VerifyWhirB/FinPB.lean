/-
  Rv64mc.Proof.Whir.VerifyWhirB.FinPB

  The final level's glued loop and final evaluation in `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort
  proof (template steps 824 to 875, `VerifyWhirT.f15_ok`'s, `f16_ok`'s, `gloop`'s and `f17_ok`'s): per glued claim,
  the bound `fold_start <= point.len()` (its `slice_index_fail` dead: `fold_start` is at most the alphas drawn, at most
  `log_n`, by `GOk`), `GluedWeight::evaluate` with no abort (`GwW`), its precondition from `GOk` and its budget from
  `GBud` (the claim's `gwN`, the next term of `gSum`), `E::mul`; past the loop the bound `1 << mu <= folded.len()`
  (its `slice_index_fail` dead: the folded scalars number `2^mu + F`), `multilinear_eval` with no abort (`MeW`, the
  budget `GBud` leaves at `d = glued.len()`), `E::mul`, the exit.

  ## Main results

  * `fvals_keep`, `f15_okB`, `f16_okB`, `gloopB`, `f17_okB`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.FinDefs
import Rv64mc.Proof.Whir.VerifyWhirB.MidA

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Multilinear.MultilinearEvalET (SliceE)
open Rv64mc.Proof.Whir.DeriveConfigW (foldsOf)
open Rv64mc.Proof.Whir.VerifyWhirT (BaseM GLInv Fc3Inv GwPre MePre fin_call tr_frame fr_out hdrs_keep dec80 inc80
  glued_live own_lower ownSlice_mono sliceE_le shl_w)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The final level's values kept** by a memory with `NEXT` no lower agreeing on the frame words below
    `top - 248`. -/
theorem fvals_keep {env : Env} {top : Word} {regs : Reg → Word} {lv : Nat} {M X : MachineState}
    (hlim : 704 ≤ top.toNat) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat < top.toNat - 248 → X.getMem a = M.getMem a) :
    (FVB top regs lv M → FVB top regs lv X) ∧ (∀ p, FdB env top regs lv M p → FdB env top regs lv X p) ∧
      (∀ p, ChB env top regs lv M p → ChB env top regs lv X p) ∧
      X.getMem (top + 18446744073709551184#64) = M.getMem (top + 18446744073709551184#64) := by
  have kw : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat < 18446744073709551368 →
      X.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => by
    have e : (top + c).toNat = top.toNat + c.toNat - 18446744073709551616 := by
      rw [BitVec.toNat_add]; have := c.isLt; omega
    exact hk _ (by rw [e]; omega) (by rw [e]; omega)
  have kl : ∀ c : Word, 18446744073709550912 ≤ c.toNat → c.toNat + 16 < 18446744073709551368 →
      vecLen X (top + c) = vecLen M (top + c) := fun c h1 h2 =>
    len_keep (kw _ (by rw [BitVec.toNat_add]; simp; omega) (by rw [BitVec.toNat_add]; simp; omega))
  refine ⟨fun ⟨a, b, c, d⟩ => ⟨by rw [kw _ (by decide) (by decide)]; exact a,
    by rw [kl _ (by decide) (by decide)]; exact b, by rw [kl _ (by decide) (by decide)]; exact c,
    by rw [kl _ (by decide) (by decide)]; exact d⟩, fun p ⟨a, b⟩ => ⟨by rw [kw _ (by decide) (by decide)]; exact a,
    by omega⟩, fun p ⟨a, b⟩ => ⟨by rw [kw _ (by decide) (by decide)]; exact a, by omega⟩,
    kw _ (by decide) (by decide)⟩

/-- **The first `k` glued claims' evaluation budgets kept** by a memory agreeing on `glued`'s pointer and buffer. -/
theorem gsum_keep_le {env : Env} {M X : MachineState} {h : Word} {k : Nat} (hG : VecT env M h 80)
    (hp : vecPtr X h = vecPtr M h)
    (hg : ∀ b : Word, (vecPtr M h).toNat ≤ b.toNat → b.toNat < (vecPtr M h).toNat + 80 * (vecCap M h).toNat →
      X.getMem b = M.getMem b) (hk : k ≤ (vecLen M h).toNat) :
    gSum X (vecPtr X h) k = gSum M (vecPtr M h) k := by
  rw [hp]
  obtain ⟨-, ⟨-, -, hb', -⟩, hlc⟩ := hG
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
    ← Runtime.VecHdrT.vecPtr_eq] at hb'
  refine gSum_congr fun j hj => ?_
  have hjc : j < (vecCap M h).toNat := by omega
  rcases hb' with hb' | ⟨-, hb', -⟩
  · omega
  unfold Env.Live at hb'
  have hlay := env.layout
  have hnx := env.heapEnd.isLt
  have e : (vecPtr M h + BitVec.ofNat 64 (80 * j)).toNat = (vecPtr M h).toNat + 80 * j :=
    toNat_add_ofNat (by omega)
  have kc : ∀ c : Nat, c ≤ 72 → X.getMem (vecPtr M h + BitVec.ofNat 64 (80 * j) + BitVec.ofNat 64 c) =
      M.getMem (vecPtr M h + BitVec.ofNat 64 (80 * j) + BitVec.ofNat 64 c) := fun c hc =>
    hg _ (by rw [toNat_add_ofNat (by omega), e]; omega) (by rw [toNat_add_ofNat (by omega), e]; omega)
  exact gwN_of_words (by simpa using kc 0 (by omega)) (kc 16 (by omega)) (kc 48 (by omega))

/-- `glued`'s length. -/
abbrev glen (top : Word) (X : MachineState) : Nat := (vecLen X (top + 18446744073709551320#64)).toNat

set_option rv_sym.heap true in
/-- **A glued claim evaluated with no abort** (steps 824 to 834): its `fold_start` at most the point's length (the
    `slice_index_fail` dead), `GluedWeight::evaluate` with the claim's `gwN`, to pc 1670 with one more claim evaluated.
-/
theorem f15_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needW needF : Nat} (hnW : 704 + needW ≤ need) (hnF : 704 + needF ≤ need)
    (hgw : GwW env p L.evaluate.idx needW) (hsif : Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {lv n : Nat}
    (hlast : lv + 1 = (foldsOf (LOf regs)).length)
    (hok : ∀ R X, GLB env ret top regs m lv n (glen top X - n + 1) R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1670, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, GLB env ret top regs m lv n (glen top X - n) R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1648, ret, top⟩ :: rest, R, X⟩ := by
  have hgw' : HoldsT env p L.evaluate.idx needW
      (fun r m => GwPre env r m ∧ (m.getMem (r .x11) = 18446744073709551615#64 → m.getMem (r .x11 + 24#64) = r .x13) ∧
        (m.getMem (r .x11) ≠ 18446744073709551615#64 →
          InducedWeightB.PlacedS env m (m.getMem (r .x11 + 8#64)) (m.getMem (r .x11 + 16#64)) 8 ∧
          InducedWeightB.PlacedS env m (m.getMem (r .x11 + 32#64)) (m.getMem (r .x11 + 40#64)) 16) ∧
        Fits env GluedWeightEvaluateB.gwBudget r m)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + GluedWeightEvaluateB.gwBudget regs m)
      (Spec.Whir.SretOut Layouts.ResultE.byteSize) := by
    unfold GwPre; exact hgw
  intro R M ⟨⟨h2, hn, hnl, h8, h22, hC, hO, hS, hF⟩, hV, h25, hFd, hCh, h19, hGO, hGB⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hd : glen top M - n < glen top M := by unfold glen; omega
  have hG := hF.1.g.2 _ hd
  have hGk := hGO _ hd
  rw [← h22] at hG hGk
  have hgw := hG.1
  have hga := hG.2.1
  -- the claim's `fold_start` at most `log_n`
  have hLv := hF.1
  have hadm := DeriveConfigW.adm hLv.w.2.2.2.2.2.2.2.1
  have hfs := fold_sum (show lv < (foldsOf (LOf regs)).length by omega) hadm.1
  have hfsL : (M.getMem (R .x22 + 72#64)).toNat ≤ (R .x19).toNat := by
    have := hGk.1; rw [h19]; change _ ≤ (regs .x11).toNat at hfs ⊢; omega
  -- the claim's evaluation budget
  have hbud : (env.next M).toNat + gwN M (R .x22) ≤ env.heapEnd.toNat := by
    have e := gSum_mono (X := M) (p := vecPtr M (top + 18446744073709551320#64)) (show glen top M - n + 1 ≤ glen top M
      by unfold glen; omega)
    unfold GBud at hGB
    simp only [gSum] at e
    rw [← h22] at e
    change _ + _ + gSum _ _ (glen top M) ≤ _ + gSum _ _ (glen top M - n) at hGB
    generalize gSum M (vecPtr M (top + 18446744073709551320#64)) (glen top M) = A at hGB e
    generalize gSum M (vecPtr M (top + 18446744073709551320#64)) (glen top M - n) = B at hGB e
    generalize gwN M (R .x22) = C at e ⊢
    generalize mleN (muOf regs lv) = D at hGB
    omega
  have hP := PLift.up hpre
  clear hpre
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro hC (And.intro hO (And.intro hn (And.intro hnl
    (And.intro h8 (And.intro h22 (And.intro hG (And.intro hV (And.intro h25 (And.intro hFd (And.intro hCh
    (And.intro h19 (And.intro hGO (And.intro hGB (And.intro hGk (And.intro hfsL hbud))))))))))))))))))
  clear hF hS hC hO hB hn hnl h8 hG h22 hV h25 hFd hCh h19 hGO hGB hGk hfsL hbud hLv
  rv_symT hp stop [1670] with [hL, hlim] using [hgw', hsif]
  all_goals
    obtain ⟨hF, hS, hC, hO, hn, hnl, h8, h22, hG, hV, h25, hFd, hCh, h19, hGO, hGB, hGk, hfsL, hbud⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
  · intro _ _ _ _ _ _
    exfalso
    exact absurd hfsL (by have := BitVec.lt_def.1 hc; omega)
  · unfold GwPre GluedWeightEvaluateT.PreT
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x13,
      reduceCtorEq, ite_false]
    have htl := hW.top_le
    have a400 : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
    have a912 : (top + 18446744073709550912#64).toNat + 704 = top.toNat := by tn
    have hgl := glued_live hF.1.g.1 hn hnl
    rw [← h22] at hgl
    have hw := hG.1
    unfold InWin at hw
    have hle := BitVec.le_def.1 hc
    have hd := hO.drop hle
    rw [← BitVec.toNat_sub_of_le hc, show (BitVec.ofNat 64 (16 * (M.getMem (R Reg.x22 + 72#64)).toNat) : Word) =
      M.getMem (R Reg.x22 + 72#64) <<< 4 by rw [shl_w]; rfl] at hd
    refine ⟨.inr ⟨by omega, by omega⟩, by omega, ⟨.inr (by omega), by omega⟩, VerifyWhirT.inWin_mono hG.1 (by decide),
      hG.2.1, ⟨.inl (by omega), by omega⟩, hd, fun h => own_lower (hG.2.2.1 h) (by omega), hG.2.2.2⟩
  · intro h
    have e := hGk.2.1 h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le hc]
    omega
  · exact fun h => ⟨(hGk.2.2 h).1, (hGk.2.2 h).2.1⟩
  · rw [gwBudget_eq]
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact hbud
  have hout := fun a (ha : InRange (top + 18446744073709551400#64) Layouts.ResultE.byteSize a) =>
    fr_out (top := top) (by omega) (by decide) (by decide) ha
  have hT := tr_frame hB hO0 (by tn) (by omega) hret2_14 fun a ha => by have := hout a ha; omega
  obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret2_14 hret2_17 hret2_15 (fun a ha => .inl (hout a ha))
    keep2_1 hT.1 hT.2
  have e1000 : (top + 18446744073709551000#64).toNat + 616 = top.toNat := by tn
  have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have k1000 := rd (top + 18446744073709551000#64) (by omega) (by omega)
  have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
  have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
  have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
      ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
      ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m2.getMem a = M.getMem a := fun a h1 h2 _ _ =>
    rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
  obtain ⟨-, pG, lG⟩ := hdrs_keep (top := top) (M := M) (X := m2) (by omega) hk' _ (.inr (.inl rfl))
  have hn2 : (env.next M).toNat ≤ (env.next m2).toNat := hret2_14.1
  obtain ⟨kV, kFd, kCh, k184⟩ := fvals_keep (regs := regs) (lv := lv) (by omega) hn2 rd
  have hbuf := buf_frame hF.1.g.1 hret2_14 fun b hb => by have := hout b hb; omega
  have hgs := gsum_keep hF.1.g.1 lG pG hbuf
  have hb2 := hret2_16
  rw [gwBudget_eq] at hb2
  simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hb2
  apply hok
  refine ⟨⟨rfl, hn, by rw [lG]; exact hnl, h8, by rw [pG, lG]; exact h22, by rw [k1000]; exact hC,
    ownSlice_mono hO hn2, by rw [k1184, k1192]; exact hS, hF1⟩, kV hV, h25, by rw [k184]; exact kFd _ hFd,
    kCh _ hCh, h19, fun j hj => ?_, ?_⟩
  · rw [lG] at hj
    rw [pG]
    obtain ⟨-, ⟨-, -, hb, -⟩, -⟩ := hF.1.g.1
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
      ← Runtime.VecHdrT.vecPtr_eq] at hb
    have hlc := hF.1.g.1.2.2
    have hjc : j < (vecCap M (top + 18446744073709551320#64)).toNat := by
      have : (vecLen M (top + 18446744073709551320#64)).toNat ≤ (vecCap M (top + 18446744073709551320#64)).toNat :=
        hlc
      omega
    rcases hb with hb | ⟨-, hb, -⟩
    · omega
    unfold Env.Live at hb
    have hnx := env.heapEnd.isLt
    have e : (vecPtr M (top + 18446744073709551320#64) + BitVec.ofNat 64 (80 * j)).toNat =
        (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * j := toNat_add_ofNat (by omega)
    refine gOk_of_words (hGO j hj) hn2 (Nat.le_refl _) fun c hc _ => hbuf _ ?_ ?_
    · rw [toNat_add_ofNat (by omega), e]; omega
    · rw [toNat_add_ofNat (by omega), e]; omega
  · unfold GBud at hGB ⊢
    unfold glen at hGB ⊢
    rw [hgs, lG, gsum_keep_le hF.1.g.1 pG hbuf (by omega)]
    simp only [gSum]
    rw [← h22]
    · generalize gSum M (vecPtr M (top + 18446744073709551320#64)) (vecLen M (top + 18446744073709551320#64)).toNat
        = A at hGB ⊢
      generalize gSum M (vecPtr M (top + 18446744073709551320#64))
        ((vecLen M (top + 18446744073709551320#64)).toNat - n) = B at hGB ⊢
      generalize gwN M (R .x22) = C at hb2 ⊢
      generalize mleN (muOf regs lv) = D at hGB ⊢
      omega

/-- **The glued loop's facts kept** by a memory with `NEXT` no lower and no higher, agreeing on the frame words below
    `top - 248`, on `glued`'s header and buffer. -/
theorem gl_keep {env : Env} {top : Word} {regs : Reg → Word} {lv d : Nat} {M X : MachineState} {p : Word}
    (hlim : 704 ≤ top.toNat) (hG : VecT env M (top + 18446744073709551320#64) 80)
    (hn : (env.next M).toNat ≤ (env.next X).toNat) (hn' : (env.next X).toNat ≤ (env.next M).toNat)
    (hk : ∀ a : Word, top.toNat - 704 ≤ a.toNat → a.toNat < top.toNat - 248 → X.getMem a = M.getMem a)
    (lG : vecLen X (top + 18446744073709551320#64) = vecLen M (top + 18446744073709551320#64))
    (pG : vecPtr X (top + 18446744073709551320#64) = vecPtr M (top + 18446744073709551320#64))
    (hbuf : ∀ b : Word, (vecPtr M (top + 18446744073709551320#64)).toNat ≤ b.toNat →
      b.toNat < (vecPtr M (top + 18446744073709551320#64)).toNat +
        80 * (vecCap M (top + 18446744073709551320#64)).toNat → X.getMem b = M.getMem b)
    (hV : FVB top regs lv M) (hFd : FdB env top regs lv M (M.getMem (top + 18446744073709551184#64)))
    (hCh : ChB env top regs lv M p)
    (hGO : ∀ j, j < glen top M → GOk env M (LOf regs) (aOf (LOf regs) lv + FOf (LOf regs) lv)
      (vecPtr M (top + 18446744073709551320#64) + BitVec.ofNat 64 (80 * j)))
    (hGB : GBud env top (muOf regs lv) d M) (hd : d ≤ glen top M) :
    FVB top regs lv X ∧ FdB env top regs lv X (X.getMem (top + 18446744073709551184#64)) ∧
      ChB env top regs lv X p ∧
      (∀ j, j < glen top X → GOk env X (LOf regs) (aOf (LOf regs) lv + FOf (LOf regs) lv)
        (vecPtr X (top + 18446744073709551320#64) + BitVec.ofNat 64 (80 * j))) ∧
      GBud env top (muOf regs lv) d X := by
  obtain ⟨kV, kFd, kCh, k184⟩ := fvals_keep (regs := regs) (lv := lv) hlim hn hk
  have hgs := gsum_keep hG lG pG hbuf
  have hgd := gsum_keep_le hG pG hbuf hd
  refine ⟨kV hV, by rw [k184]; exact kFd _ hFd, kCh _ hCh, fun j hj => ?_, ?_⟩
  · unfold glen at hj
    rw [lG] at hj
    rw [pG]
    obtain ⟨-, ⟨-, -, hb, -⟩, hlc⟩ := hG
    rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
      ← Runtime.VecHdrT.vecPtr_eq] at hb
    have hjc : j < (vecCap M (top + 18446744073709551320#64)).toNat := by
      have : (vecLen M (top + 18446744073709551320#64)).toNat ≤ (vecCap M (top + 18446744073709551320#64)).toNat :=
        hlc
      omega
    rcases hb with hb | ⟨-, hb, -⟩
    · omega
    unfold Env.Live at hb
    have hlay := env.layout
    have hnx := env.heapEnd.isLt
    have e : (vecPtr M (top + 18446744073709551320#64) + BitVec.ofNat 64 (80 * j)).toNat =
        (vecPtr M (top + 18446744073709551320#64)).toNat + 80 * j := toNat_add_ofNat (by omega)
    refine gOk_of_words (hGO j hj) hn (Nat.le_refl _) fun c hc _ => hbuf _ ?_ ?_
    · rw [toNat_add_ofNat (by omega), e]; omega
    · rw [toNat_add_ofNat (by omega), e]; omega
  · unfold GBud at hGB ⊢
    rw [hgs, hgd]
    omega

/-- A vector of 80-byte elements' bytes fit a word. -/
theorem len80_lt {env : Env} {M : MachineState} {h : Word} (hG : VecT env M h 80) :
    80 * (vecLen M h).toNat < 2 ^ 64 := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hlc⟩ := hG
  rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← Runtime.VecHdrT.vecCap_eq,
    ← Runtime.VecHdrT.vecPtr_eq] at hb
  have hl : (vecLen M h).toNat ≤ (vecCap M h).toNat := hlc
  rcases hb with hb | ⟨-, hb, -⟩
  · omega
  unfold Env.Live at hb
  have := (env.next M).isLt
  omega

set_option rv_sym.heap true in
/-- **A glued claim folded in with no abort** (steps 835 to 848): `evaluate`'s `Err` to the exit, `E::mul` with no
    heap use, back to the head with one claim fewer or past the loop, where `GBud` leaves `multilinear_eval`'s. -/
theorem f16_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needE : Nat} (hnE : 704 + needE ≤ need)
    (hmul : RingCoefficientsB.MulW env p L.mul.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {lv n : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hback : ∀ R X, GLB env ret top regs m lv (n - 1) (glen top X - (n - 1)) R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1648, ret, top⟩ :: rest, R, X⟩)
    (hpast : ∀ R X, Fc3B env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1698, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, GLB env ret top regs m lv n (glen top X - n + 1) R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1670, ret, top⟩ :: rest, R, X⟩ := by
  intro R M ⟨⟨h2, hn, hnl, h8, h22, hC, hO, hS, hF⟩, hV, h25, hFd, hCh, h19, hGO, hGB⟩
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
  have hR := And.intro h2 h8
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro hC (And.intro hO (And.intro hn (And.intro hnl
    (And.intro h22 (And.intro hV (And.intro h25 (And.intro hFd (And.intro hCh (And.intro h19 (And.intro hGO
    hGB)))))))))))))
  clear hF hS hC hO hB hn hnl h22 hV h25 hFd hCh h19 hGO hGB
  rv_symT hp stop [1250, 1648, 1698] with [hL, hlim] using [hmul]
  all_goals
    obtain ⟨hF, hS, hC, hO, hn, hnl, h22, hV, h25, hFd, hCh, h19, hGO, hGB⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
  · exact hexit _ _ ⟨rfl, hB⟩
  all_goals
    have hT := tr_frame hB hO0 (by tn) (by omega) hret1_14 fun _ h => h.elim
    obtain ⟨hF1, -, rd⟩ := fin_call hF hO0 hlim htr hro hret1_14 hret1_19 hret1_15 (fun _ h => h.elim)
      (fun a ha _ => keep1_1 a ha) hT.1 hT.2
    have e1000 : (top + 18446744073709551000#64).toNat + 616 = top.toNat := by tn
    have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
    have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
    have k1000 := rd (top + 18446744073709551000#64) (by omega) (by omega)
    have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
    have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
    have hk' : ∀ a : Word, top.toNat - 600 ≤ a.toNat → a.toNat < top.toNat - 248 →
        ¬ (top.toNat - 432 ≤ a.toNat ∧ a.toNat < top.toNat - 416) →
        ¬ (top.toNat - 408 ≤ a.toNat ∧ a.toNat < top.toNat - 384) → m1.getMem a = M.getMem a :=
      fun a h1 h2 _ _ => rd a ((Nat.sub_le_sub_left (by decide) _).trans h1) h2
    obtain ⟨-, pG, lG⟩ := hdrs_keep (top := top) (M := M) (X := m1) (by omega) hk' _ (.inr (.inl rfl))
    have hbuf := buf_frame hF.1.g.1 hret1_14 fun _ h => h.elim
    obtain ⟨kV, kFd, kCh, kGO, kGB⟩ := gl_keep (by omega) hF.1.g.1 hret1_14.1 (by have := hret1_18; omega) rd lG pG
      hbuf hV hFd hCh hGO hGB (by unfold glen; omega)
    have h80 := len80_lt hF.1.g.1
    rw [dec80 hn] at hc
  · have hn1 : 0 < n - 1 := by
      rcases Nat.eq_zero_or_pos (n - 1) with h | h
      · exact absurd (by rw [h]) hc
      · exact h
    apply hback
    refine ⟨⟨rfl, hn1, by rw [lG]; omega, dec80 hn, ?_, by rw [k1000]; exact hC, ownSlice_mono hO hret1_14.1,
      by rw [k1184, k1192]; exact hS, hF1⟩, kV, h25, kFd, kCh, h19, kGO, ?_⟩
    · show R Reg.x22 + 80#64 = _
      rw [h22, BitVec.add_assoc, inc80, pG, lG,
        show (vecLen M (top + 18446744073709551320#64)).toNat - (n - 1) =
          (vecLen M (top + 18446744073709551320#64)).toNat - n + 1 by omega]
    · unfold glen at kGB ⊢
      rw [lG, show (vecLen M (top + 18446744073709551320#64)).toNat - (n - 1) =
        (vecLen M (top + 18446744073709551320#64)).toNat - n + 1 by omega]
      exact kGB
  · have hn1 : n = 1 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
      simp at this
      omega
    apply hpast
    refine ⟨⟨rfl, by rw [k1000]; exact hC, by rw [k1184, k1192]; exact hS, hF1⟩, kV, h25, kFd, kCh, ?_⟩
    unfold GBud glen at kGB
    rw [lG, hn1, Nat.sub_add_cancel (by omega)] at kGB
    omega

/-- **The glued loop with no abort** (head pc 1648): `Total.loop` over the claims left. -/
theorem gloopB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needW needF needE : Nat} (hnW : 704 + needW ≤ need) (hnF : 704 + needF ≤ need)
    (hnE : 704 + needE ≤ need) (hgw : GwW env p L.evaluate.idx needW)
    (hsif : Aborts env p L.sliceIndexFail.idx needF) (hmul : RingCoefficientsB.MulW env p L.mul.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {lv : Nat}
    (hlast : lv + 1 = (foldsOf (LOf regs)).length)
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hpast : ∀ R X, Fc3B env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1698, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X n, GLB env ret top regs m lv n (glen top X - n) R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1648, ret, top⟩ :: rest, R, X⟩ := by
  have key := Total.loop (I := rvIsa)
    (fun n R M => GLB env ret top regs m lv n (glen top M - n) R M)
    fun n R M hI ih => by
      have hn := hI.1.2.1
      exact f15_okB env p i L hp hL hnW hnF hgw hsif hstk h16 hW hre hpre hlast
        (f16_okB env p i L hp hL hnE hmul hstk h16 hW hre hpre hexit
          (fun R' M' h' => ih (n - 1) R' M' (by omega) h') hpast) R M hI
  exact fun R M n h => key n R M h

set_option rv_sym.heap true in
/-- **The final evaluation with no abort** (steps 849 to 875): the folded scalars' bound (its `slice_index_fail`
    dead: `2^mu ≤ c`), `multilinear_eval` of `2^mu` values at the `mu` challenges with `mleN mu`, its `Err` to the
    exit, `E::mul`, the exit. -/
theorem f17_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needM needF needE : Nat} (hnM' : 704 + needM ≤ need) (hnF : 704 + needF ≤ need)
    (hnE : 704 + needE ≤ need) (hme : MeW env p L.multilinearEvalE.idx needM)
    (hsif : Aborts env p L.sliceIndexFail.idx needF) (hmul : RingCoefficientsB.MulW env p L.mul.idx needE)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩) :
    ∀ R X, Fc3B env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1698, ret, top⟩ :: rest, R, X⟩ := by
  have hme' : HoldsT env p L.multilinearEvalE.idx needM
      (fun r m => (MePre env r m ∧ Fits env Multilinear.MultilinearEvalEB.mleBudget r m) ∧
        ((r .x12).toNat = 0 ∨ Runtime.WinB.Placed env m (r .x11) (16 * (r .x12).toNat)) ∧
        ((r .x14).toNat = 0 ∨ Runtime.WinB.Placed env m (r .x13) (16 * (r .x14).toNat)))
      (fun regs m _ m' => True ∧
        (env.next m').toNat ≤ (env.next m).toNat + Multilinear.MultilinearEvalEB.mleBudget regs m)
      (Spec.Whir.SretOut 24) := by
    unfold MePre; exact hme
  intro R M ⟨⟨h2, hC, hS, hF⟩, hV, h25, hFd, hCh, hbud⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hmu30 : muOf regs lv ≤ 30 := by
    exact Nat.le_trans (Nat.sub_le _ _) (DeriveConfigW.adm hF.1.w.2.2.2.2.2.2.2.1).2.1
  have hp2 : 2 ^ muOf regs lv < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have h25n : (R .x25).toNat = 2 ^ muOf regs lv := by
    rw [h25, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp2]
  have hP := PLift.up hpre
  clear hpre
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro hC (And.intro hV (And.intro h25n (And.intro hFd
    (And.intro hCh hbud)))))))
  clear hF hS hC hB hV h25 hFd hCh hbud h25n
  rv_symT hp stop [1250] with [hL, hlim] using [hme', hsif, hmul]
  all_goals
    obtain ⟨hF, hS, hC, hV, h25n, hFd, hCh, hbud⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
  · intro _ _ _ _ _ _
    exfalso
    have := BitVec.lt_def.1 hc
    rw [hFd.1, h25n] at this
    unfold cN at this
    omega
  · unfold MePre Multilinear.MultilinearEvalET.PreT
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, Tactic.rf_get_x13,
      Tactic.rf_get_x14, reduceCtorEq, ite_false]
    have htl := hW.top_le
    have a400 : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
    have a912 : (top + 18446744073709550912#64).toNat + 704 = top.toNat := by tn
    exact ⟨.inr ⟨by omega, by omega⟩, by omega, ⟨.inr (by omega), by omega⟩, sliceE_le hS (BitVec.le_def.1 hc), hC⟩
  · rw [mleN_eq (mu := muOf regs lv) ?_ ?_]
    · exact hbud
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact h25n
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hCh.1
  · refine .inr (.inl ?_)
    have := hFd.2
    rw [h25n]
    unfold cN at this
    generalize 2 ^ muOf regs lv = P at this ⊢
    omega
  · refine .inr (.inl ?_)
    rw [hCh.1]
    exact hCh.2
  all_goals
    have hout := fun a (ha : InRange (top + 18446744073709551400#64) 24 a) =>
      fr_out (top := top) (by omega) (by decide) (by decide) ha
    have hT := tr_frame hB hO0 (by tn) (by omega) hret2_14 fun a ha => by have := hout a ha; omega
    obtain ⟨hF1, -, -⟩ := fin_call hF hO0 hlim htr hro hret2_14 hret2_17 hret2_15 (fun a ha => .inl (hout a ha))
      keep2_1 hT.1 hT.2
  · exact hexit _ _ ⟨rfl, hF1.1.base⟩
  have hT2 := tr_frame hF1.1.base hO0 (by tn) (by omega) hret3_14 fun _ h => h.elim
  obtain ⟨hF2, -, -⟩ := fin_call hF1 hO0 hlim htr hro hret3_14 hret3_19 hret3_15 (fun _ h => h.elim)
    (fun a ha _ => keep3_1 a ha) hT2.1 hT2.2
  exact hexit _ _ ⟨rfl, hF2.1.base⟩

end Rv64mc.Proof.Whir.VerifyWhirB

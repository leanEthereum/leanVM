/-
  Rv64mc.Proof.Bus.BusBalBS.A2a

  Part A of `verify_bus_balance`'s fifth no-abort proof, the third claim and the room for it (instructions 182 to
  197): `BusBalBC.pa_okC` with the claim closure sealed with its point's freshness (`cc_sealedS`), the first two
  claims apart from the buffer (`SP`) and the third, in its temporary, too (`TS`): with no grow, the first two kept
  (`keepJ_SP`) and the third's point fresh since the closure's call, above the buffer (`ptA_above`); with
  `grow_one`, every point allocated before the new buffer (`sp_grown`, `ptA_below`).

  ## Main results

  * `pa_okS`
-/

import Rv64mc.Proof.Bus.BusBalBS.A1
import Rv64mc.Proof.Bus.BusBalBC.ACl2a

namespace Rv64mc.Proof.Bus.BusBalBS

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PA
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Bus.BusBalBC
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option rv_sym.heap true in
/-- **The third claim and the room for it with no abort, with the claims**: the claim closure, `grow_one` if full,
    `PAInvB`, the first two claims `ClP`, the third in its temporary `ClT`. -/
theorem pa_okS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needG : Nat} (hnC : 1152 + needC ≤ need) (hnG : 1152 + needG ≤ need)
    (hcc : CcW env p L.closure0.idx needC) (hgo : GoW env p L.rawVecColumnClaim_GrowOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hl : Spec.Bus.LayoutAt env m (regs .x11) l bc)
    (hok : Layout.LayoutOkB.LayoutOkI l)
    (hnext : ∀ R M, PAInvB env ret top regs m l R M ∧ ClP m (regs .x11) top 2 M ∧ ClT m (regs .x11) top 2 M ∧
        SP top 2 M ∧ TS top M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 394, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, C1InvB env ret top regs m l R M ∧ ClP m (regs .x11) top 2 M ∧ SP top 2 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 364, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, h9, hB, hL3, hWv, hWl, hPt, hVa, hMe,
    hCl, hCll, hClf⟩, W, hXC, hWp⟩, hJ, hSP⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hcc' := cc_sealedS (ret := ret) hcc hC hlim hW.top_le
  have hgo' := go_sealedB (ret := ret) hgo hC hlim hW.top_le
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x19 = m.getMem (regs .x11 + 152#64) ∧
      R .x9 = M.getMem (top + 18446744073709550704#64) :=
    ⟨h2, h8, h22, h23, h19, h9⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hL3 (And.intro hWv (And.intro hWl (And.intro hPt
    (And.intro hVa (And.intro hMe (And.intro hCl (And.intro hCll hClf)))))))))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h18 (And.intro h24 (And.intro h26 (And.intro h27
    (And.intro h20 (And.intro h21 h25))))))
  have hZ := PLift.up (And.intro hXC (And.intro hWp (And.intro hCB (And.intro hl hok))))
  have hJX := PLift.up hJ
  have hSX := PLift.up hSP
  clear hB h2 h8 h22 h23 hC hL3 h19 h18 h24 h26 h27 h20 h21 h25 hWv hWl hPt hVa hMe hCl hCll hClf h9 hXC hWp hCB hl
    hok hJ hSP
  rv_introT hR
  rv_symT hp stop [394] with [hL, hlim] using [hcc', hgo']
  · unfold CcPreB CcPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x13, reduceCtorEq,
      ite_false]
    obtain ⟨hB, -, -, -, ⟨⟨hb, hl, -⟩, h19', -⟩, -⟩ := hX.down
    refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, Runtime.DropSliceT.BufT.of_le hb (by omega),
      hB⟩, ?_⟩
    unfold ColumnClaimB.claimBudget
    simp only [updReg, Tactic.rf_get_x13, reduceCtorEq, ite_false]
    have := lm_30 hZ.down.2.2.2.1 hZ.down.2.2.2.2
    exact fit_gen hZ.down.1.1.2 (cc1_le this) hZ.down.2.2.1.fit
  · unfold CcPostS at hret1_16
    obtain ⟨hret1_16, hfr⟩ := hret1_16
    unfold CcPostC at hret1_16
    obtain ⟨hret1_16, hc24, hc16⟩ := hret1_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x13, reduceCtorEq,
      ite_false] at hc24 hc16 hfr
    unfold CcPostB CcPost at hret1_16
    unfold ColumnClaimB.claimBudget at hret1_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x13, reduceCtorEq, ite_false] at hret1_16
    obtain ⟨⟨hB1, -, -, hS1⟩, hK1, hN1, hg1⟩ := hret1_16
    obtain ⟨-, hL3, hWv, hWl, hPt, hVa, hMe, hCl, hCll, hClf⟩ := hX.down
    obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := hY.down
    have hlay := env.layout
    have es : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
    have eC : (top + 18446744073709550968#64).toNat = top.toNat - 648 := by tn
    have nM := hret1_14.1
    have nM1 := hret1_14.2.1
    have kF : ∀ a b, top.toNat - 1152 ≤ a → b ≤ top.toNat - 440 → FR a b M m1 := fun a b ha hb =>
      fr_kp keep1_2 (by tn) fun x h1 h2 h => by unfold InRange at h; rw [es] at h; omega
    have kH := hp_kp keep1_2 fun x hx h => by unfold InRange at h; rw [es] at h; omega
    have kC := kF (top.toNat - 648) (top.toNat - 624) (by omega) (by omega)
    have hCm : CMem env top m m1 (regs .x11) :=
      cmem_keep ⟨hL3, hWv, hWl, hPt, hVa, hMe⟩ hlim (kF _ _ (by omega) (by omega)) (kF _ _ (by omega) (by omega))
        (kF _ _ (by omega) (by omega)) nM
    have hCl1 := claimsT_keep hCl nM (fun b h3 h4 => kC b (by omega) (by omega)) kH
    have hlt := Layout.FormReprT.vecT_lt hCl.1
    have eL1 : vecLen m1 (top + 18446744073709550968#64) = vecLen M (top + 18446744073709550968#64) :=
      kC.len hlt (by omega) (by omega)
    have eK : ∀ c : Nat, c < 24 → m1.getMem (top + 18446744073709550968#64 + BitVec.ofNat 64 c) =
        M.getMem (top + 18446744073709550968#64 + BitVec.ofNat 64 c) := fun c hc =>
      kC _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
    have e984 : M.getMem (top + 18446744073709550984#64) = 2#64 := by
      rw [← hCll, Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
    have eCap : vecCap m1 (top + 18446744073709550968#64) = vecCap M (top + 18446744073709550968#64) := by
      simpa [Runtime.VecHdrT.vecCap_eq] using eK 0 (by omega)
    have ePtr : vecPtr m1 (top + 18446744073709550968#64) = vecPtr M (top + 18446744073709550968#64) :=
      eK 8 (by omega)
    rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq] at eCap
    have hx := lm_30 hZ.down.2.2.2.1 hZ.down.2.2.2.2
    refine hnext _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, y7, ?_, ?_, hB1, hCm, hCl1, ?_, ?_, ?_,
      hS1⟩, W, hZ.down.1.keep hlim hW.top_le (xc_fx (kF (top.toNat - 1152) (top.toNat - 440) (Nat.le_refl _)
        (Nat.le_refl _)) (Nat.le_add_right _ _) (by omega)) hK1 (Nat.le_trans (nx_cc hZ.down.1.1.2 hN1 hx)
        (Nat.add_le_add_left (show cC1 + 487 ≤ cPa by unfold cPa; omega) _)) hg1,
      by rw [ePtr]; exact hZ.down.2.1⟩, ?_, ?_, ?_, ?_⟩
    · exact e984
    · have e0 : m1.getMem (top + 18446744073709550968#64) = M.getMem (top + 18446744073709550968#64) := by
        simpa using eK 0 (by omega)
      exact e0.symm
    · rw [eL1]; exact hCll
    · rw [Runtime.VecHdrT.vecCap_eq, eCap]
      have : (M.getMem (top + 18446744073709550968#64)).toNat ≠ 2 := fun h =>
        hc (by rw [e984]; exact (BitVec.eq_of_toNat_eq (by rw [h]; rfl)).symm)
      have h2 : 2 ≤ (M.getMem (top + 18446744073709550968#64)).toNat := by
        have := hCl.1.2.2
        rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, BitVec.add_assoc] at this
        simp only [BitVec.reduceAdd] at this
        rw [e984] at this
        exact this
      omega
    · rw [ePtr]; exact hClf
    · exact keepJ_low (keepJ_ClP (by omega)) hJX.down (by omega) (clLow_of_claimsT hCl) kH kC
    · exact clT_of (by rw [hc24]) (by rw [clLog_ne3 (by decide)]; exact hc16)
    · have hlay := env.layout
      have es : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
      have kH := hp_kp keep1_2 fun x hx h => by unfold InRange at h; rw [es] at h; omega
      exact keepJ_low (keepJ_SP (by omega)) hSX.down (by omega) (clLow_of_claimsT hCl) kH
        (kF (top.toNat - 648) (top.toNat - 624) (by omega) (by omega))
    · have hv : vecLen m1 (top + 18446744073709551176#64) = _ := hc16
      have eP : vecPtr m1 (top + 18446744073709550968#64) = vecPtr M (top + 18446744073709550968#64) := ePtr
      have eC : vecCap m1 (top + 18446744073709550968#64) = vecCap M (top + 18446744073709550968#64) := by
        rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq]; exact eCap
      unfold TS
      simp only [clH]
      rw [eP, eC]
      refine ptA_above (X := M) ?_ (bufEnd hCl.1)
      rw [hv]; exact hfr
  · unfold CcPostS at hret1_16
    obtain ⟨hret1_16, -⟩ := hret1_16
    unfold CcPostC at hret1_16
    obtain ⟨hret1_16, -, -⟩ := hret1_16
    unfold CcPostB CcPost at hret1_16
    unfold ColumnClaimB.claimBudget at hret1_16
    unfold GoPreB GoPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x13, reduceCtorEq, ite_false]
      at hret1_16 ⊢
    obtain ⟨-, -, -, -, -, -, -, hCl, hCll, -⟩ := hX.down
    have es : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by
      tn
    have k1 := fr_kp (a := top.toNat - 648) (b := top.toNat - 624) keep1_2 (by tn) fun x h1 h2 h => by
      unfold InRange at h; rw [es] at h; omega
    have hlt := Layout.FormReprT.vecT_lt hCl.1
    have e984 : M.getMem (top + 18446744073709550984#64) = 2#64 := by
      rw [← hCll, Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
    have e0 : m1.getMem (top + 18446744073709550968#64) = M.getMem (top + 18446744073709550968#64) :=
      k1 _ (by tn) (by tn)
    have hcap : m1.getMem (rvCapAt (top + 18446744073709550968#64)) = 2#64 := by
      rw [Runtime.GrowAmortized.rvCapAt_eq, e0, ← hc, e984]
    have hx := lm_30 hZ.down.2.2.2.1 hZ.down.2.2.2.2
    refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, k1.vecT hCl.1 hret1_14.1 (by tn) (by tn),
      hret1_16.1.1⟩, by rw [hcap]; decide, ?_⟩
    unfold Runtime.GrowOneB.growOneBudget
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false]
    rw [hcap]
    exact fit_gen (nx_cc hZ.down.1.1.2 hret1_16.2.2.1 hx) cC1_le hZ.down.2.2.1.fit
  · unfold CcPostS at hret1_16
    obtain ⟨hret1_16, hfr⟩ := hret1_16
    unfold CcPostC at hret1_16
    obtain ⟨hret1_16, hc24, hc16⟩ := hret1_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x13, reduceCtorEq,
      ite_false] at hc24 hc16 hfr
    unfold CcPostB CcPost at hret1_16
    unfold GoPostB GoPost at hret2_16
    unfold ColumnClaimB.claimBudget at hret1_16
    unfold Runtime.GrowOneB.growOneBudget at hret2_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x13, reduceCtorEq, ite_false] at hret1_16 hret2_16
    obtain ⟨⟨-, -, -, hS1⟩, hK1, hN1, hg1⟩ := hret1_16
    obtain ⟨⟨hB2, -, -, hG2, hR2⟩, hK2, hN2, hg2⟩ := hret2_16
    obtain ⟨-, hL3, hWv, hWl, hPt, hVa, hMe, hCl, hCll, hClf⟩ := hX.down
    obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := hY.down
    have hlay := env.layout
    have es : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
    have eC : (top + 18446744073709550968#64).toNat = top.toNat - 648 := by tn
    have nM := hret1_14.1
    have nM1 := hret1_14.2.1
    have kF : ∀ a b, top.toNat - 1152 ≤ a → b ≤ top.toNat - 440 → FR a b M m1 := fun a b ha hb =>
      fr_kp keep1_2 (by tn) fun x h1 h2 h => by unfold InRange at h; rw [es] at h; omega
    have kH := hp_kp keep1_2 fun x hx h => by unfold InRange at h; rw [es] at h; omega
    have kC := kF (top.toNat - 648) (top.toNat - 624) (by omega) (by omega)
    have hCm : CMem env top m m1 (regs .x11) :=
      cmem_keep ⟨hL3, hWv, hWl, hPt, hVa, hMe⟩ hlim (kF _ _ (by omega) (by omega)) (kF _ _ (by omega) (by omega))
        (kF _ _ (by omega) (by omega)) nM
    have hCl1 := claimsT_keep hCl nM (fun b h3 h4 => kC b (by omega) (by omega)) kH
    have hlt := Layout.FormReprT.vecT_lt hCl.1
    have eL1 : vecLen m1 (top + 18446744073709550968#64) = vecLen M (top + 18446744073709550968#64) :=
      kC.len hlt (by omega) (by omega)
    have eK : ∀ c : Nat, c < 24 → m1.getMem (top + 18446744073709550968#64 + BitVec.ofNat 64 c) =
        M.getMem (top + 18446744073709550968#64 + BitVec.ofNat 64 c) := fun c hc =>
      kC _ (by rw [toNat_add_ofNat (by omega)]; omega) (by rw [toNat_add_ofNat (by omega)]; omega)
    have e984 : M.getMem (top + 18446744073709550984#64) = 2#64 := by
      rw [← hCll, Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc]; rfl
    have nM2 := hret2_14.1
    have nH2 := hret2_14.2.1
    have e0 : m1.getMem (top + 18446744073709550968#64) = M.getMem (top + 18446744073709550968#64) := by
      simpa using eK 0 (by omega)
    have kG : ∀ x : Word, (x.toNat < (env.next m1).toNat ∨ top.toNat - 1152 ≤ x.toNat) →
        x.toNat ≠ top.toNat - 648 → x.toNat ≠ top.toNat - 640 → m2.getMem x = m1.getMem x :=
      fun x h1 h2 h3 => keep2_2 x (by rcases h1 with h1 | h1; exact .inl h1; exact .inr (by tn)) fun h => by
        unfold GrowOut at h
        simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Runtime.GrowAmortized.rvCapAt_eq,
          Runtime.GrowAmortized.rvPtrAt_eq] at h
        rcases h with rfl | rfl
        · exact h2 eC
        · exact h3 (by tn)
    have kF2 : ∀ a b, top.toNat - 1152 ≤ a → (b ≤ top.toNat - 648 ∨ top.toNat - 632 ≤ a) → FR a b m1 m2 :=
      fun a b ha hb x h1 h2 => kG x (.inr (by omega)) (by omega) (by omega)
    have hlen : vecLen m2 (top + 18446744073709550968#64) = vecLen m1 (top + 18446744073709550968#64) := by
      rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecLen_eq]
      exact kG _ (.inr (by tn)) (by tn) (by tn)
    have hfull : vecLen m1 (top + 18446744073709550968#64) = vecCap m1 (top + 18446744073709550968#64) := by
      rw [eL1, hCll, Runtime.VecHdrT.vecCap_eq, e0, ← hc, e984]
    have cg := claims_grown hCl1 hG2 hR2 hlen hfull nH2
    have hc2 : (vecCap m1 (top + 18446744073709550968#64)).toNat = 2 := by
      rw [← hfull, eL1, hCll]; rfl
    have hcap : m1.getMem (rvCapAt (top + 18446744073709550968#64)) = 2#64 := by
      rw [Runtime.GrowAmortized.rvCapAt_eq, e0, ← hc, e984]
    rw [hcap] at hN2
    have hx := lm_30 hZ.down.2.2.2.1 hZ.down.2.2.2.2
    have hFX : FX top M m2 := (xc_fx (kF (top.toNat - 1152) (top.toNat - 440) (Nat.le_refl _) (Nat.le_refl _))
      (Nat.le_add_right _ _) (by omega)).trans (xc_fx (kF2 (top.toNat - 1152) (top.toNat - 648) (Nat.le_refl _)
        (.inl (Nat.le_refl _))) (Nat.le_add_right _ _) (by omega))
    have hP2 : (env.next m1).toNat ≤ (vecPtr m2 (top + 18446744073709550968#64)).toNat := by
      have := hG2.2.1.1
      rw [Runtime.GrowAmortized.rvPtrAt_eq] at this
      exact this
    refine hnext _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, y7, e984, rfl, hB2,
      cmem_keep hCm hlim (kF2 _ _ (by omega) (.inl (by omega))) (kF2 _ _ (by omega) (.inl (by omega)))
        (kF2 _ _ (by omega) (.inl (by omega))) nM2, cg.1, by rw [hlen, eL1]; exact hCll, by omega, by omega,
      (kF2 (top.toNat - 440) (top.toNat - 416) (by omega) (.inr (by omega))).vecT hS1 nM2 (by omega)
        (by omega)⟩, W, hZ.down.1.keep hlim hW.top_le hFX (hK1.trans hK2)
        (Nat.le_trans (nx_more (nx_cc hZ.down.1.1.2 hN1 hx) hN2) (Nat.add_le_add_left (Nat.le_of_eq rfl) _))
        (hg2.trans hg1), by have := hZ.down.1.2.2.1; omega⟩, ?_, ?_, ?_, ?_⟩
    · have hJ1 := keepJ_low (keepJ_ClP (by omega)) hJX.down (by omega) (clLow_of_claimsT hCl) kH kC
      have e2 : (2#64).toNat = 2 := rfl
      have hs := claimsT_buf hCl1 (by rw [eL1, hCll, e2]; decide)
      have hd := claimsT_buf cg.1 (by rw [hlen, eL1, hCll, e2]; decide)
      rw [hlen, eL1, hCll, e2] at hd
      have hnx := (env.next m2).isLt
      exact clP_grown hJ1 (by simp only [clH]; rw [hcap]; decide) hG2 hd.1 hs.1 (by simp only [clH]; omega) hlen
    · exact clT_keep (clT_of (by rw [hc24]) (by rw [clLog_ne3 (by decide)]; exact hc16)) (by omega)
        (kF2 (top.toNat - 424) (top.toNat - 408) (by omega) (.inr (by omega)))
    · have e2 : (2#64).toNat = 2 := rfl
      have hs := claimsT_buf hCl1 (by rw [eL1, hCll, e2]; decide)
      have hd := claimsT_buf cg.1 (by rw [hlen, eL1, hCll, e2]; decide)
      rw [hlen, eL1, hCll, e2] at hd
      rw [eL1, hCll, e2] at hs
      have hnx := (env.next m2).isLt
      have hnx1 := (env.next m1).isLt
      exact sp_grown hCl1 (by simp only [clH]; rw [eL1, hCll, e2]) (by simp only [clH]; rw [hcap]; decide) hG2
        hd.1 hs.1 (by simp only [clH]; omega) (by simp only [clH]; omega) hlen
    · have ht := top.isLt
      obtain ⟨f1, f2⟩ := fr_pl (kF2 (top.toNat - 440) (top.toNat - 416) (by omega) (.inr (by omega)))
        (S := top + 18446744073709551176#64) (by rw [es]; omega) (by rw [es]) (by rw [es]; omega)
      exact ptA_below hS1 f1 f2 hP2

end Rv64mc.Proof.Bus.BusBalBS

/-- info: 'Rv64mc.Proof.Bus.BusBalBS.pa_okS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBS.pa_okS

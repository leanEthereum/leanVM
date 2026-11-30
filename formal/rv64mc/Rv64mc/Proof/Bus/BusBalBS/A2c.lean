/-
  Rv64mc.Proof.Bus.BusBalBS.A2c

  Part A of `verify_bus_balance`'s fifth no-abort proof, the fourth claim and the room for it (instructions 218 to
  234): `BusBalBC.pc_okC` with the claim closure sealed with its point's freshness (`cc_sealedS`), the first three
  claims apart from the buffer (`SP`) and the fourth, in its temporary, too (`TS`), as in `pa_okS`.

  ## Main results

  * `pc_okS`
-/

import Rv64mc.Proof.Bus.BusBalBS.A2b
import Rv64mc.Proof.Bus.BusBalBC.ACl2c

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
/-- **The fourth claim and the room for it with no abort, with the claims**: the claim closure, `grow_one` if full,
    `PCInvB`, the first three claims `ClP`, the fourth in its temporary `ClT`. -/
theorem pc_okS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needG : Nat} (hnC : 1152 + needC ≤ need) (hnG : 1152 + needG ≤ need)
    (hcc : CcW env p L.closure0.idx needC) (hgo : GoW env p L.rawVecColumnClaim_GrowOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hl : Spec.Bus.LayoutAt env m (regs .x11) l bc)
    (hok : Layout.LayoutOkB.LayoutOkI l)
    (hnext : ∀ R M, PCInvB env ret top regs m l R M ∧ ClP m (regs .x11) top 3 M ∧ ClT m (regs .x11) top 3 M ∧
        SP top 3 M ∧ TS top M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 468, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PSInvB env ret top regs m l R M ∧ ClP m (regs .x11) top 3 M ∧ SP top 3 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 436, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, h9, hB, hCm, hCl, hCll, hCc, hClf, hb0,
    ha8⟩, W, hXC, hWp⟩, hJ, hSP⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hcc' := cc_sealedS (ret := ret) hcc hC hlim hW.top_le
  have hgo' := go_sealedB (ret := ret) hgo hC hlim hW.top_le
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x19 = m.getMem (regs .x11 + 152#64) ∧ R .x18 = m.getMem (regs .x11 + 160#64) ∧
      R .x9 = 2#64 := ⟨h2, h8, h22, h23, h19, h18, h9⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hCm (And.intro hCl (And.intro hCll (And.intro hCc
    (And.intro hClf (And.intro hb0 ha8)))))))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h20 (And.intro h21 h25)))))
  have hZ := PLift.up (And.intro hXC (And.intro hWp (And.intro hCB (And.intro hl hok))))
  have hJX := PLift.up hJ
  have hSX := PLift.up hSP
  clear hB h2 h8 h22 h23 hC h19 h18 h24 h26 h27 h20 h21 h25 hCm hCl hCll hCc hClf h9 hb0 ha8 hXC hWp hCB hl hok
    hJ hSP
  rv_introT hR
  rv_symT hp stop [468] with [hL, hlim] using [hcc', hgo']
  · unfold CcPreB CcPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x13, reduceCtorEq,
      ite_false]
    obtain ⟨hB, ⟨-, -, -, ⟨⟨hb, hl, -⟩, -, h18'⟩, -⟩, -⟩ := hX.down
    refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, Runtime.DropSliceT.BufT.of_le hb (by omega),
      hB⟩, ?_⟩
    unfold ColumnClaimB.claimBudget
    simp only [updReg, Tactic.rf_get_x13, reduceCtorEq, ite_false]
    have := lb_30 hZ.down.2.2.2.1 hZ.down.2.2.2.2
    exact fit_gen hZ.down.1.1.2 (cc2_le this) hZ.down.2.2.1.fit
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
    obtain ⟨-, hCm, hCl, hCll, hCc, hClf, hb0, ha8⟩ := hX.down
    obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hY.down
    obtain ⟨kF, hCm1, hCl1, eK⟩ := cc_keep hlim hW.top_le keep1_2 hret1_14.1 hnM hCm hCl
    have e0 : m1.getMem (top + 18446744073709550968#64) = M.getMem (top + 18446744073709550968#64) := by
      simpa using eK 0 (by omega)
    have e8 : vecPtr m1 (top + 18446744073709550968#64) = vecPtr M (top + 18446744073709550968#64) := eK 8 (by omega)
    have e16 : vecLen m1 (top + 18446744073709550968#64) = vecLen M (top + 18446744073709550968#64) := eK 16 (by omega)
    have hx := lb_30 hZ.down.2.2.2.1 hZ.down.2.2.2.2
    refine hnext _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, rfl, ?_, hB1, hCm1, hCl1,
      by rw [e16]; exact hCll, ?_, by rw [e8]; exact hClf, hS1⟩, W, hZ.down.1.keep hlim hW.top_le
        (xc_fx (kF (top.toNat - 1152) (top.toNat - 440) (Nat.le_refl _) (Nat.le_refl _)) (Nat.le_add_right _ _)
          (by omega)) hK1 (Nat.le_trans (nx_cc hZ.down.1.1.2 hN1 hx)
          (Nat.add_le_add_left (show cPa + 487 ≤ cC2 by rw [cPa_eq]; omega) _)) hg1,
      by rw [e8]; exact hZ.down.2.1⟩, ?_, ?_, ?_, ?_⟩
    · rw [e8]; exact ha8
    · rw [Runtime.VecHdrT.vecCap_eq, e0]
      rw [Runtime.VecHdrT.vecCap_eq] at hCc hb0
      have : (M.getMem (top + 18446744073709550968#64)).toNat ≠ 3 := fun h =>
        hc (by rw [hb0]; exact (BitVec.eq_of_toNat_eq (by rw [h]; rfl)).symm)
      omega
    · have hlay := env.layout
      have es : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
      have kH := hp_kp keep1_2 fun x hx h => by unfold InRange at h; rw [es] at h; omega
      exact keepJ_low (keepJ_ClP (by omega)) hJX.down (by omega) (clLow_of_claimsT hCl) kH
        (kF (top.toNat - 648) (top.toNat - 624) (by omega) (by omega))
    · exact clT_of (by rw [hc24]) (by rw [clLog_3]; exact hc16)
    · have hlay := env.layout
      have es : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
      have kH := hp_kp keep1_2 fun x hx h => by unfold InRange at h; rw [es] at h; omega
      exact keepJ_low (keepJ_SP (by omega)) hSX.down (by omega) (clLow_of_claimsT hCl) kH
        (kF (top.toNat - 648) (top.toNat - 624) (by omega) (by omega))
    · have hv : vecLen m1 (top + 18446744073709551176#64) = _ := hc16
      have eP : vecPtr m1 (top + 18446744073709550968#64) = vecPtr M (top + 18446744073709550968#64) := e8
      have eC : vecCap m1 (top + 18446744073709550968#64) = vecCap M (top + 18446744073709550968#64) := by
        rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq]; exact e0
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
    obtain ⟨-, hCm, hCl, hCll, hCc, hClf, hb0, ha8⟩ := hX.down
    obtain ⟨kF, hCm1, hCl1, eK⟩ := cc_keep hlim hW.top_le keep1_2 hret1_14.1 hnM hCm hCl
    have e0 : m1.getMem (top + 18446744073709550968#64) = M.getMem (top + 18446744073709550968#64) := by
      simpa using eK 0 (by omega)
    have e16 : vecLen m1 (top + 18446744073709550968#64) = vecLen M (top + 18446744073709550968#64) := eK 16 (by omega)
    have hfull : vecLen m1 (top + 18446744073709550968#64) = vecCap m1 (top + 18446744073709550968#64) := by
      rw [e16, hCll, Runtime.VecHdrT.vecCap_eq, e0, ← Runtime.VecHdrT.vecCap_eq, ← hb0, ← hc]
    have hcap : m1.getMem (rvCapAt (top + 18446744073709550968#64)) = 3#64 := by
      rw [Runtime.GrowAmortized.rvCapAt_eq, ← Runtime.VecHdrT.vecCap_eq, ← hfull, e16, hCll]
    have hx := lb_30 hZ.down.2.2.2.1 hZ.down.2.2.2.2
    refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩,
      (kF (top.toNat - 648) (top.toNat - 624) (by omega) (by omega)).vecT hCl.1 hret1_14.1 (by tn) (by tn),
      hret1_16.1.1⟩, by rw [hcap]; decide, ?_⟩
    unfold Runtime.GrowOneB.growOneBudget
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false]
    rw [hcap]
    exact fit_gen (nx_cc hZ.down.1.1.2 hret1_16.2.2.1 hx) cPa_le hZ.down.2.2.1.fit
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
    obtain ⟨-, hCm, hCl, hCll, hCc, hClf, hb0, ha8⟩ := hX.down
    obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hY.down
    obtain ⟨kF, hCm1, hCl1, eK⟩ := cc_keep hlim hW.top_le keep1_2 hret1_14.1 hnM hCm hCl
    have hlay := env.layout
    have eC : (top + 18446744073709550968#64).toNat = top.toNat - 648 := by tn
    have es : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
    have nM := hret1_14.1
    have nM2 := hret2_14.1
    have nH2 := hret2_14.2.1
    have e0 : m1.getMem (top + 18446744073709550968#64) = M.getMem (top + 18446744073709550968#64) := by
      simpa using eK 0 (by omega)
    have e16 : vecLen m1 (top + 18446744073709550968#64) = vecLen M (top + 18446744073709550968#64) := eK 16 (by omega)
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
      rw [e16, hCll, Runtime.VecHdrT.vecCap_eq, e0, ← Runtime.VecHdrT.vecCap_eq, ← hb0, ← hc]
    have cg := claims_grown hCl1 hG2 hR2 hlen hfull nH2
    have hc3 : (vecCap m1 (top + 18446744073709550968#64)).toNat = 3 := by
      rw [← hfull, e16, hCll]; rfl
    have hcap : m1.getMem (rvCapAt (top + 18446744073709550968#64)) = 3#64 := by
      rw [Runtime.GrowAmortized.rvCapAt_eq, ← Runtime.VecHdrT.vecCap_eq, ← hfull, e16, hCll]
    rw [hcap] at hN2
    have hx := lb_30 hZ.down.2.2.2.1 hZ.down.2.2.2.2
    have hFX : FX top M m2 := (xc_fx (kF (top.toNat - 1152) (top.toNat - 440) (Nat.le_refl _) (Nat.le_refl _))
      (Nat.le_add_right _ _) (by omega)).trans (xc_fx (kF2 (top.toNat - 1152) (top.toNat - 648) (Nat.le_refl _)
        (.inl (Nat.le_refl _))) (Nat.le_add_right _ _) (by omega))
    have hP2 : (env.next m1).toNat ≤ (vecPtr m2 (top + 18446744073709550968#64)).toNat := by
      have := hG2.2.1.1
      rw [Runtime.GrowAmortized.rvPtrAt_eq] at this
      exact this
    refine hnext _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, rfl, ?_, hB2,
      cmem_keep hCm1 hlim (kF2 _ _ (by omega) (.inl (by omega))) (kF2 _ _ (by omega) (.inl (by omega)))
        (kF2 _ _ (by omega) (.inl (by omega))) nM2, cg.1, by rw [hlen, e16]; exact hCll, by omega, by omega,
      (kF2 (top.toNat - 440) (top.toNat - 416) (by omega) (.inr (by omega))).vecT hS1 nM2 (by omega)
        (by omega)⟩, W, hZ.down.1.keep hlim hW.top_le hFX (hK1.trans hK2)
        (Nat.le_trans (nx_more (nx_cc hZ.down.1.1.2 hN1 hx) hN2) (Nat.le_of_eq (by rw [cPa_eq]; rfl)))
        (hg2.trans hg1), by have := hZ.down.1.2.2.1; omega⟩, ?_, ?_, ?_, ?_⟩
    · rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl
    · have kH := hp_kp keep1_2 fun x hx h => by unfold InRange at h; rw [es] at h; omega
      have hJ1 := keepJ_low (keepJ_ClP (by omega)) hJX.down (by omega) (clLow_of_claimsT hCl) kH
        (kF (top.toNat - 648) (top.toNat - 624) (by omega) (by omega))
      have e3 : (3#64).toNat = 3 := rfl
      have hs := claimsT_buf hCl1 (by rw [e16, hCll, e3]; decide)
      have hd := claimsT_buf cg.1 (by rw [hlen, e16, hCll, e3]; decide)
      rw [hlen, e16, hCll, e3] at hd
      have hnx := (env.next m2).isLt
      exact clP_grown hJ1 (by simp only [clH]; rw [hcap]; decide) hG2 hd.1 hs.1 (by simp only [clH]; omega) hlen
    · exact clT_keep (clT_of (by rw [hc24]) (by rw [clLog_3]; exact hc16)) (by omega)
        (kF2 (top.toNat - 424) (top.toNat - 408) (by omega) (.inr (by omega)))
    · have e3 : (3#64).toNat = 3 := rfl
      have hs := claimsT_buf hCl1 (by rw [e16, hCll, e3]; decide)
      have hd := claimsT_buf cg.1 (by rw [hlen, e16, hCll, e3]; decide)
      rw [hlen, e16, hCll, e3] at hd
      rw [e16, hCll, e3] at hs
      have hnx := (env.next m2).isLt
      have hnx1 := (env.next m1).isLt
      exact sp_grown hCl1 (by simp only [clH]; rw [e16, hCll, e3]) (by simp only [clH]; rw [hcap]; decide) hG2
        hd.1 hs.1 (by simp only [clH]; omega) (by simp only [clH]; omega) hlen
    · have ht := top.isLt
      obtain ⟨f1, f2⟩ := fr_pl (kF2 (top.toNat - 440) (top.toNat - 416) (by omega) (.inr (by omega)))
        (S := top + 18446744073709551176#64) (by rw [es]; omega) (by rw [es]) (by rw [es]; omega)
      exact ptA_below hS1 f1 f2 hP2

end Rv64mc.Proof.Bus.BusBalBS

/-- info: 'Rv64mc.Proof.Bus.BusBalBS.pc_okS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBS.pc_okS

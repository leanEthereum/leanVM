/-
  Rv64mc.Proof.Bus.BusBalW.Head.C2a

  The third claim with values (instructions 182 to 197) of `verify_bus_balance`: `BusBalT.pa_ok`'s steps over the
  claim closure's functional contract (`cc_sealedF`, the claim `cl2` built at `sp + 0x2c8`, its point fresh) and
  `grow_one` (the claims moved, `CV.grownT`), from `C1F` to `PAF`.

  ## Main results

  * `pa_okF`
-/

import Rv64mc.Proof.Bus.BusBalW.Head.C2Defs

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (BaseM Ctx FR C1Inv PAInv CcPre CcPost GoPre GoPost FSlot slot_al go_sealed fr_kp
  hp_kp cmem_keep claimsT_keep claims_grown)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- The closure's claim at the third claim's registers. -/
theorem claimOf_cl2 {a : Arg} {v : V1} {x14 x15 : Word} (h14 : x14 = (Model.limbs v.memoryFinal).1)
    (h15 : x15 = (Model.limbs v.memoryFinal).2) :
    (⟨(2#64 : Word).toNat, v.point.take a.l.logMemory, Model.ofLimbsW (x14, x15)⟩ : ColumnClaim) = cl2 a v := by
  rw [h14, h15, Prod.mk.eta, Model.ofLimbsW_limbs]; rfl

set_option linter.constructorNameAsVariable false in
set_option rv_sym.heap true in
/-- **The third claim with values**: the claim closure, `grow_one` if full, `PAF`. -/
theorem pa_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needG : Nat} (hnC : 1152 + needC ≤ need) (hnG : 1152 + needG ≤ need)
    (hcc : ColumnClaimW.FnT env p L.closure0.idx needC)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize p
      L.rawVecColumnClaim_GrowOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hcm : Common env a p i need Q ret top rest regs m)
    (hnext : ∀ R M, PAF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 394, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, C1F env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 364, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hstop, hstk, h16, hW, hC, hA, hx2, -, -⟩ := hcm
  rintro R M ⟨⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, h9, hB, hL3, hWv, hWl, hPt, hVa, hMe, hCl,
    hCll, hClf⟩, hB3, v, tc, hG, hTr, hVF, hCV, hVAp, hPL⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have h1152 : 1152 ≤ top.toNat := by omega
  have hXV : XV env a regs top M v tc (cs2 a v) := ⟨hG, hTr, hVF, hB3, hCV, hVAp, hPL⟩
  have hLa := hA.1.1.2.1
  have hx19 : m.getMem (regs .x11 + 152#64) = BitVec.ofNat 64 a.l.logMemory := by
    have := hLa.logMemory
    simpa only [Layouts.Layout.log_memory] using this
  have hlm : (m.getMem (regs .x11 + 152#64)).toNat = a.l.logMemory := by
    have := hLa.logMemory
    simp only [Layouts.Layout.log_memory] at this
    rw [this, BitVec.toNat_ofNat]; have := hLa.logMemory_lt; omega
  have hpl : a.l.logMemory ≤ v.point.length := by
    have e := hVF.2.2.2.1.1.1
    have h1 := hPt.2.1
    rw [e, BitVec.toNat_ofNat, hlm] at h1
    simp only [List.length_map] at h1
    omega
  have hcc' := cc_sealedF (ret := ret) hcc hC.tO hlim hW.top_le (v.point.take a.l.logMemory)
  have hgo' := go_sealed (ret := ret) hgo hC.tO hlim hW.top_le
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x19 = m.getMem (regs .x11 + 152#64) ∧ R .x9 = M.getMem (top + 18446744073709550704#64) :=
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
  have hV := PLift.up hXV
  have hAX := PLift.up hA
  clear hB h2 h8 h22 h23 hC hL3 h19 h18 h24 h26 h27 h20 h21 h25 hWv hWl hPt hVa hMe hCl hCll hClf h9 hXV hG hTr hVF
    hB3 hCV hVAp hPL hA
  rv_introT hR
  rv_symT hp stop [394] with [hL, hlim] using [hcc', hgo']
  · unfold CcPreF CcPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x13, reduceCtorEq,
      ite_false]
    obtain ⟨hB, -, -, -, ⟨⟨hb, hl, -⟩, h19', -⟩, -⟩ := hX.down
    refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, Runtime.DropSliceT.BufT.of_le hb (by omega), hB⟩, ?_⟩
    rw [hx19]
    exact (hV.down.2.2.1.2.2.2.1.take hpl).1
  · unfold CcPostF CcPost ColumnClaimW.claimOf at hret1_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x13, Tactic.rf_get_x14,
      Tactic.rf_get_x15, reduceCtorEq, ite_false] at hret1_16
    obtain ⟨⟨hB1, -, hK1, hS1⟩, hc1, hf1⟩ := hret1_16
    obtain ⟨hB, hL3, hWv, hWl, hPt, hVa, hMe, hCl, hCll, hClf⟩ := hX.down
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
    have hCm : BusBalT.CMem env top m m1 (regs .x11) :=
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
    have ePtr : vecPtr m1 (top + 18446744073709550968#64) = vecPtr M (top + 18446744073709550968#64) := eK 8 (by omega)
    have hsp : env.heapEnd.toNat ≤ (top + 18446744073709550464#64).toNat := by tn
    have hk1 : TrK env top M m1 := trK_call keep1_2 nM hnM hsp (by tn) fun x h => by
      simp only [InRange, Layouts.ColumnClaim.byteSize] at h
      exact out_fr h1152 (by decide) (by decide) h
    have hXV1 := hV.down.keepT hAX.down hx2 hCX.down hlim hB (kF _ _ (by omega) (by omega)) hk1
    rw [claimOf_cl2 hV.down.2.2.1.2.2.2.2.2.2.1 hV.down.2.2.1.2.2.2.2.2.2.2.1] at hc1
    rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq] at eCap
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, y7, e984, ?_, hB1, hCm, hCl1, ?_, ?_, ?_,
      hS1⟩, v, tc, hXV1, hc1, ?_⟩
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
    · have hbuf := hV.down.2.2.2.2.1.2.2.2.1
      unfold ClAp Ap
      rcases hf1 with h0 | ⟨hf, -⟩
      · left
        simp only [cl2, List.length_take]
        rw [hx19, BitVec.toNat_ofNat] at h0
        have := hLa.logMemory_lt
        rw [Nat.mod_eq_of_lt (by omega)] at h0
        omega
      · right; right
        have eC' : vecCap m1 (top + 18446744073709550968#64) = vecCap M (top + 18446744073709550968#64) := by
          rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq]; exact eCap
        unfold cE cP
        rw [ePtr, eC']
        omega
  · unfold CcPostF CcPost at hret1_16
    unfold GoPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret1_16 ⊢
    obtain ⟨-, -, -, -, -, -, -, hCl, -⟩ := hX.down
    have es : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by
      tn
    have k1 := fr_kp (a := top.toNat - 648) (b := top.toNat - 624) keep1_2 (by tn) fun x h1 h2 h => by
      unfold InRange at h; rw [es] at h; omega
    exact ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, k1.vecT hCl.1 hret1_14.1 (by tn) (by tn),
      hret1_16.1.1⟩
  · unfold CcPostF CcPost ColumnClaimW.claimOf at hret1_16
    unfold GoPost at hret2_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x13, Tactic.rf_get_x14,
      Tactic.rf_get_x15, reduceCtorEq, ite_false] at hret1_16 hret2_16
    obtain ⟨⟨hB1, -, hK1, hS1⟩, hc1, hf1⟩ := hret1_16
    obtain ⟨hB2, -, hK2, hG2, hR2⟩ := hret2_16
    obtain ⟨hB, hL3, hWv, hWl, hPt, hVa, hMe, hCl, hCll, hClf⟩ := hX.down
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
    have hCm : BusBalT.CMem env top m m1 (regs .x11) :=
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
    -- the values
    have hsp : env.heapEnd.toNat ≤ (top + 18446744073709550464#64).toNat := by tn
    have hk1 : TrK env top M m1 := trK_call keep1_2 nM hnM hsp (by tn) fun x h => by
      simp only [InRange, Layouts.ColumnClaim.byteSize] at h
      exact out_fr h1152 (by decide) (by decide) h
    have hXV1 := hV.down.keepT hAX.down hx2 hCX.down hlim hB (kF _ _ (by omega) (by omega)) hk1
    rw [claimOf_cl2 hV.down.2.2.1.2.2.2.2.2.2.1 hV.down.2.2.1.2.2.2.2.2.2.2.1] at hc1
    have hSC1 : SC env top m1 (cl2 a v) := by
      refine ⟨hc1, ?_⟩
      have hbuf := hXV1.2.2.2.2.1.2.2.2.1
      unfold ClAp Ap
      rcases hf1 with h0 | ⟨hf, -⟩
      · left
        simp only [cl2, List.length_take]
        rw [hx19, BitVec.toNat_ofNat] at h0
        have := hLa.logMemory_lt
        rw [Nat.mod_eq_of_lt (by omega)] at h0
        omega
      · right; right
        have := hV.down.2.2.2.2.1.2.2.2.1
        have eP' : vecPtr m1 (top + 18446744073709550968#64) = vecPtr M (top + 18446744073709550968#64) :=
          eK 8 (by omega)
        have eC' : vecCap m1 (top + 18446744073709550968#64) = vecCap M (top + 18446744073709550968#64) := by
          rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq, e0]
        unfold cE cP
        rw [eP', eC']
        omega
    have hal := (vecT_full hCl1.1 (by rw [eL1, hCll]; decide)).2.1
    have hb12 : HB env m1 m2 := hb_call hCX.down (by omega) hB1 hB2 hK2 nM2
    obtain ⟨hcv2, hP2⟩ := hXV1.2.2.2.2.1.grownT hG2 hR2 hlen hfull hal hb12
    have hk2 : TrK env top m1 m2 := trK_call keep2_2 nM2 nM1 hsp (by tn) fun x h => by
      unfold GrowOut at h
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Runtime.GrowAmortized.rvCapAt_eq,
        Runtime.GrowAmortized.rvPtrAt_eq] at h
      rcases h with rfl | rfl <;> constructor <;> tn
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, y7, e984, rfl, hB2,
      cmem_keep hCm hlim (kF2 _ _ (by omega) (.inl (by omega))) (kF2 _ _ (by omega) (.inl (by omega)))
        (kF2 _ _ (by omega) (.inl (by omega))) nM2, cg.1, by rw [hlen, eL1]; exact hCll, by omega, by omega,
      (kF2 (top.toNat - 440) (top.toNat - 416) (by omega) (.inr (by omega))).vecT hS1 nM2 (by omega)
        (by omega)⟩, v, tc, hXV1.grown hAX.down hx2 hCX.down hlim hB1 hcv2 hP2
        (kF2 _ _ (by omega) (.inl (by omega))) hk2,
      hSC1.grown h1152 (kF2 _ _ (by omega) (.inr (by omega))) hb12 hP2⟩

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.pa_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.pa_okF

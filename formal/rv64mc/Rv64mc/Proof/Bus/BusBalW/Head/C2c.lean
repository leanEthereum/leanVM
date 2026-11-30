/-
  Rv64mc.Proof.Bus.BusBalW.Head.C2c

  The fourth claim with values (instructions 218 to 234) of `verify_bus_balance`: `BusBalT.pc_ok`'s steps over the
  claim closure's functional contract (`cc_sealedF`, the claim `cl3` built at `sp + 0x2c8`) and `grow_one`
  (`CV.grownT`), from `PSF` to `PCF`.

  ## Main results

  * `sc_new`, `pc_okF`
-/

import Rv64mc.Proof.Bus.BusBalW.Head.C2b

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (BaseM Ctx FR PSInv PCInv CcPre CcPost GoPre GoPost FSlot slot_al go_sealed fr_kp hp_kp
  cmem_keep claimsT_keep claims_grown cc_keep)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {top : Word} {X Y : MachineState}

/-- **The closure's new claim at `sp + 0x2c8`**: its point none or fresh, above the claims' buffer (allocated). -/
theorem sc_new {c : ColumnClaim} (hc : Spec.Bus.ColumnClaimAt env Y (top + 18446744073709551176#64) c)
    (hf : c.point.length = 0 ∨ (env.next X).toNat ≤ (vecPtr Y (top + 18446744073709551176#64)).toNat)
    (hbuf : cE top X ≤ (env.next X).toNat)
    (eP : vecPtr Y (top + 18446744073709550968#64) = vecPtr X (top + 18446744073709550968#64))
    (eC : vecCap Y (top + 18446744073709550968#64) = vecCap X (top + 18446744073709550968#64)) : SC env top Y c := by
  refine ⟨hc, ?_⟩
  unfold ClAp Ap cE cP
  unfold cE cP at hbuf
  rw [eP, eC]
  omega

/-- The closure's claim at the fourth claim's registers. -/
theorem claimOf_cl3 {a : Arg} {v : V1} {x14 x15 : Word} (h14 : x14 = (Model.limbs v.bytecodeFinal).1)
    (h15 : x15 = (Model.limbs v.bytecodeFinal).2) :
    (⟨(3#64 : Word).toNat, v.point.take a.l.logBytecode, Model.ofLimbsW (x14, x15)⟩ : ColumnClaim) = cl3 a v := by
  rw [h14, h15, Prod.mk.eta, Model.ofLimbsW_limbs]; rfl

/-- The point's prefix is empty when its length word is `0`. -/
theorem take_len0 {v : V1} {n : Nat} {w : Word} (hw : w = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) (h0 : w.toNat = 0) :
    (v.point.take n).length = 0 := by
  rw [hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h0
  simp [h0]

set_option linter.constructorNameAsVariable false in
set_option rv_sym.heap true in
/-- **The fourth claim with values**: the claim closure, `grow_one` if full, `PCF`. -/
theorem pc_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needG : Nat} (hnC : 1152 + needC ≤ need) (hnG : 1152 + needG ≤ need)
    (hcc : ColumnClaimW.FnT env p L.closure0.idx needC)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize p
      L.rawVecColumnClaim_GrowOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hcm : Common env a p i need Q ret top rest regs m)
    (hnext : ∀ R M, PCF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 468, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, PSF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 436, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hstop, hstk, h16, hW, hC, hA, hx2, -, -⟩ := hcm
  intro R M ⟨⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, h9, hB, hCm, hCl, hCll, hCc, hClf, hb0, ha8⟩,
    v, tc, hXV⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have h1152 : 1152 ≤ top.toNat := by omega
  have hLa := hA.1.1.2.1
  have hx18 : m.getMem (regs .x11 + 160#64) = BitVec.ofNat 64 a.l.logBytecode := by
    have := hLa.logBytecode
    simpa only [Layouts.Layout.log_bytecode] using this
  have hlb : a.l.logBytecode < 2 ^ 64 := hLa.logBytecode_lt
  have hpl : a.l.logBytecode ≤ v.point.length := by
    have e := hXV.2.2.1.2.2.2.1.1.1
    have h1 := hCm.2.2.2.1.2.2
    rw [e, BitVec.toNat_ofNat, hx18, BitVec.toNat_ofNat] at h1
    simp only [List.length_map] at h1
    omega
  have hcc' := cc_sealedF (ret := ret) hcc hC.tO hlim hW.top_le (v.point.take a.l.logBytecode)
  have hgo' := go_sealed (ret := ret) hgo hC.tO hlim hW.top_le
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
  have hV := PLift.up hXV
  have hAX := PLift.up hA
  clear hB h2 h8 h22 h23 hC h19 h18 h24 h26 h27 h20 h21 h25 hCm hCl hCll hCc hClf h9 hb0 ha8 hXV hA
  rv_introT hR
  rv_symT hp stop [468] with [hL, hlim] using [hcc', hgo']
  · unfold CcPreF CcPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x13, reduceCtorEq,
      ite_false]
    obtain ⟨hB, ⟨-, -, -, ⟨⟨hb, hl, -⟩, -, h18'⟩, -⟩, -⟩ := hX.down
    refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, Runtime.DropSliceT.BufT.of_le hb (by omega), hB⟩, ?_⟩
    rw [hx18]
    exact (hV.down.2.2.1.2.2.2.1.take hpl).1
  · unfold CcPostF CcPost ColumnClaimW.claimOf at hret1_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x13, Tactic.rf_get_x14,
      Tactic.rf_get_x15, reduceCtorEq, ite_false] at hret1_16
    obtain ⟨⟨hB1, hF1, hK1, hS1⟩, hc1, hf1⟩ := hret1_16
    obtain ⟨-, hCm, hCl, hCll, hCc, hClf, hb0, ha8⟩ := hX.down
    obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hY.down
    obtain ⟨kF, hCm1, hCl1, eK⟩ := cc_keep hlim hW.top_le keep1_2 hret1_14.1 hnM hCm hCl
    have e0 : m1.getMem (top + 18446744073709550968#64) = M.getMem (top + 18446744073709550968#64) := by
      simpa using eK 0 (by omega)
    have e8 : vecPtr m1 (top + 18446744073709550968#64) = vecPtr M (top + 18446744073709550968#64) := eK 8 (by omega)
    have e16 : vecLen m1 (top + 18446744073709550968#64) = vecLen M (top + 18446744073709550968#64) := eK 16 (by omega)
    have eC' : vecCap m1 (top + 18446744073709550968#64) = vecCap M (top + 18446744073709550968#64) := by
      rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq, e0]
    have hsp : env.heapEnd.toNat ≤ (top + 18446744073709550464#64).toNat := by have := env.layout; tn
    have hk1 : TrK env top M m1 := trK_call keep1_2 hret1_14.1 hnM hsp (by tn) fun x h => by
      simp only [InRange, Layouts.ColumnClaim.byteSize] at h
      exact out_fr h1152 (by decide) (by decide) h
    have hB := hX.down.1
    have hXV1 := hV.down.keepT hAX.down hx2 hCX.down hlim hB (kF _ _ (by omega) (by omega)) hk1
    rw [claimOf_cl3 hV.down.2.2.1.2.2.2.2.2.2.2.2.1 hV.down.2.2.1.2.2.2.2.2.2.2.2.2] at hc1
    have hSC1 : SC env top m1 (cl3 a v) := sc_new hc1 (by
      rcases hf1 with h0 | ⟨hf, -⟩
      · exact .inl (take_len0 hx18 hlb h0)
      · exact .inr hf) hV.down.2.2.2.2.1.2.2.2.1 e8 eC'
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, rfl, ?_, hB1, hCm1, hCl1,
      by rw [e16]; exact hCll, ?_, by rw [e8]; exact hClf, hS1⟩, v, tc, hXV1, hSC1⟩
    · rw [e8]; exact ha8
    · rw [Runtime.VecHdrT.vecCap_eq, e0]
      rw [Runtime.VecHdrT.vecCap_eq] at hCc hb0
      have : (M.getMem (top + 18446744073709550968#64)).toNat ≠ 3 := fun h =>
        hc (by rw [hb0]; exact (BitVec.eq_of_toNat_eq (by rw [h]; rfl)).symm)
      omega
  · unfold CcPostF CcPost at hret1_16
    unfold GoPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret1_16 ⊢
    obtain ⟨-, hCm, hCl, -⟩ := hX.down
    obtain ⟨kF, -, -, -⟩ := cc_keep hlim hW.top_le keep1_2 hret1_14.1 hnM hCm hCl
    exact ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩,
      (kF (top.toNat - 648) (top.toNat - 624) (by omega) (by omega)).vecT hCl.1 hret1_14.1 (by tn) (by tn),
      hret1_16.1.1⟩
  · unfold CcPostF CcPost ColumnClaimW.claimOf at hret1_16
    unfold GoPost at hret2_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x13, Tactic.rf_get_x14,
      Tactic.rf_get_x15, reduceCtorEq, ite_false] at hret1_16 hret2_16
    obtain ⟨⟨hB1, -, hK1, hS1⟩, hc1, hf1⟩ := hret1_16
    obtain ⟨hB2, -, hK2, hG2, hR2⟩ := hret2_16
    obtain ⟨hB, hCm, hCl, hCll, hCc, hClf, hb0, ha8⟩ := hX.down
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
    have e8 : vecPtr m1 (top + 18446744073709550968#64) = vecPtr M (top + 18446744073709550968#64) := eK 8 (by omega)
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
    -- the values
    have eC' : vecCap m1 (top + 18446744073709550968#64) = vecCap M (top + 18446744073709550968#64) := by
      rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq, e0]
    have hsp : env.heapEnd.toNat ≤ (top + 18446744073709550464#64).toNat := by tn
    have hk1 : TrK env top M m1 := trK_call keep1_2 nM hnM hsp (by tn) fun x h => by
      simp only [InRange, Layouts.ColumnClaim.byteSize] at h
      exact out_fr h1152 (by decide) (by decide) h
    have hXV1 := hV.down.keepT hAX.down hx2 hCX.down hlim hB (kF _ _ (by omega) (by omega)) hk1
    rw [claimOf_cl3 hV.down.2.2.1.2.2.2.2.2.2.2.2.1 hV.down.2.2.1.2.2.2.2.2.2.2.2.2] at hc1
    have hSC1 : SC env top m1 (cl3 a v) := sc_new hc1 (by
      rcases hf1 with h0 | ⟨hf, -⟩
      · exact .inl (take_len0 hx18 hlb h0)
      · exact .inr hf) hV.down.2.2.2.2.1.2.2.2.1 e8 eC'
    have hal := (vecT_full hCl1.1 (by rw [e16, hCll]; decide)).2.1
    have hb12 : HB env m1 m2 := hb_call hCX.down (by omega) hB1 hB2 hK2 nM2
    obtain ⟨hcv2, hP2⟩ := hXV1.2.2.2.2.1.grownT hG2 hR2 hlen hfull hal hb12
    have hk2 : TrK env top m1 m2 := trK_call keep2_2 nM2 hret1_14.2.1 hsp (by tn) fun x h => by
      unfold GrowOut at h
      simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Runtime.GrowAmortized.rvCapAt_eq,
        Runtime.GrowAmortized.rvPtrAt_eq] at h
      rcases h with rfl | rfl <;> constructor <;> tn
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, rfl, ?_, hB2,
      cmem_keep hCm1 hlim (kF2 _ _ (by omega) (.inl (by omega))) (kF2 _ _ (by omega) (.inl (by omega)))
        (kF2 _ _ (by omega) (.inl (by omega))) nM2, cg.1, by rw [hlen, e16]; exact hCll, by omega, by omega,
      (kF2 (top.toNat - 440) (top.toNat - 416) (by omega) (.inr (by omega))).vecT hS1 nM2 (by omega)
        (by omega)⟩, v, tc, hXV1.grown hAX.down hx2 hCX.down hlim hB1 hcv2 hP2
        (kF2 _ _ (by omega) (.inl (by omega))) hk2,
      hSC1.grown h1152 (kF2 _ _ (by omega) (.inr (by omega))) hb12 hP2⟩
    rw [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc]; rfl

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.pc_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.pc_okF

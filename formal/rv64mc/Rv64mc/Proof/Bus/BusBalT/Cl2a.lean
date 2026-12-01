/-
  Rv64mc.Proof.Bus.BusBalT.Cl2a

  From the third claim (instruction 182) of `verify_bus_balance` to its stores (instruction 197): the claim closure
  (`claim(MEMORY_FINAL_COUNTERS, memory_low, memory_final)`, into `sp + 0x2c8`), then `grow_one` if the claims'
  buffer is full (`claims_grown`: its claims moved with its bytes). Either way the claims have length `2` and room for
  a third (`PAInv`).

  ## Main definitions

  * `PAInv`

  ## Main results

  * `pa_ok`
-/

import Rv64mc.Proof.Bus.BusBalT.Keep

namespace Rv64mc.Proof.Bus.BusBalT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- Before the third claim's stores (instruction 197): `C1Inv`'s registers but `x9`, which holds the claims'
    length `2`, and the capacity in `x10`; `BaseM`, `CMem`, the claims `ClaimsT` of length `2` with room for a third,
    their buffer allocated since the entry, the third claim at `sp + 0x2c8` (its point a vector). -/
def PAInv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word) (M : MachineState) :
    Prop :=
  R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧ R .x23 = regs .x11 ∧
    R .x19 = m.getMem (regs .x11 + 152#64) ∧ R .x18 = m.getMem (regs .x11 + 160#64) ∧
    R .x24 = m.getMem (regs .x11 + 32#64) ∧ R .x26 = m.getMem (regs .x11 + 40#64) ∧
    R .x27 = m.getMem (regs .x11 + 56#64) ∧ R .x20 = m.getMem (regs .x11 + 64#64) ∧
    R .x21 = m.getMem (regs .x11 + 80#64) ∧ R .x25 = m.getMem (regs .x11 + 88#64) ∧
    R .x9 = 2#64 ∧ R .x10 = M.getMem (top + 18446744073709550968#64) ∧
    BaseM env ret top regs m M ∧ CMem env top m M (regs .x11) ∧ ClaimsT env M (top + 18446744073709550968#64) ∧
    vecLen M (top + 18446744073709550968#64) = 2#64 ∧ 3 ≤ (vecCap M (top + 18446744073709550968#64)).toNat ∧
    (env.next m).toNat ≤ (vecPtr M (top + 18446744073709550968#64)).toNat ∧
    VecT env M (top + 18446744073709551176#64) 16

set_option rv_sym.heap true in
/-- **The third claim and the room for it**: the claim closure, `grow_one` if full, `PAInv`. -/
theorem pa_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needG : Nat} (hnC : 1152 + needC ≤ need) (hnG : 1152 + needG ≤ need)
    (hcc : ColumnClaimT.ClaimSpecT env p L.closure0.idx needC)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize p
      L.rawVecColumnClaim_GrowOne.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hnext : ∀ R M, PAInv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 394, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, C1Inv env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 364, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, h9, hB, hL3, hWv, hWl, hPt, hVa, hMe, hCl,
    hCll, hClf⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hcc' := cc_sealed (ret := ret) hcc hC.tO hlim hW.top_le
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
  clear hB h2 h8 h22 h23 hC hL3 h19 h18 h24 h26 h27 h20 h21 h25 hWv hWl hPt hVa hMe hCl hCll hClf h9
  rv_introT hR
  rv_symT hp stop [394] with [hL, hlim] using [hcc', hgo']
  · unfold CcPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x12, Tactic.rf_get_x13, reduceCtorEq,
      ite_false]
    obtain ⟨hB, -, -, -, ⟨⟨hb, hl, -⟩, h19', -⟩, -⟩ := hX.down
    exact ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, Runtime.DropSliceT.BufT.of_le hb (by omega), hB⟩
  · unfold CcPost at hret1_16
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret1_16
    obtain ⟨hB1, -, -, hS1⟩ := hret1_16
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
    have ePtr : vecPtr m1 (top + 18446744073709550968#64) = vecPtr M (top + 18446744073709550968#64) := eK 8 (by omega)
    rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecCap_eq] at eCap
    refine hnext _ _ ⟨rfl, rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, y7, ?_, ?_, hB1, hCm, hCl1, ?_, ?_, ?_,
      hS1⟩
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
  · unfold CcPost at hret1_16
    unfold GoPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret1_16 ⊢
    obtain ⟨-, -, -, -, -, -, -, hCl, -⟩ := hX.down
    have es : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by
      tn
    have k1 := fr_kp (a := top.toNat - 648) (b := top.toNat - 624) keep1_2 (by tn) fun x h1 h2 h => by
      unfold InRange at h; rw [es] at h; omega
    exact ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, k1.vecT hCl.1 hret1_14.1 (by tn) (by tn), hret1_16.1⟩
  · unfold CcPost at hret1_16
    unfold GoPost at hret2_16
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret1_16 hret2_16
    obtain ⟨-, -, -, hS1⟩ := hret1_16
    obtain ⟨hB2, -, -, hG2, hR2⟩ := hret2_16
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
    refine hnext _ _ ⟨rfl, rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, y7, e984, rfl, hB2,
      cmem_keep hCm hlim (kF2 _ _ (by omega) (.inl (by omega))) (kF2 _ _ (by omega) (.inl (by omega)))
        (kF2 _ _ (by omega) (.inl (by omega))) nM2, cg.1, by rw [hlen, eL1]; exact hCll, by omega, by omega,
      (kF2 (top.toNat - 440) (top.toNat - 416) (by omega) (.inr (by omega))).vecT hS1 nM2 (by omega)
        (by omega)⟩


end Rv64mc.Proof.Bus.BusBalT

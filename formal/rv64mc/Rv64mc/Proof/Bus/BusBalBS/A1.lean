/-
  Rv64mc.Proof.Bus.BusBalBS.A1

  Part A of `verify_bus_balance`'s fifth no-abort proof, from the claims' closure (instruction 164) to the third
  claim (instruction 182): `BusBalBC.cl1_okC` with the first two claims' points apart from the claims' buffer (`SP`):
  `From` copies `try_map`'s claims (their points below `NEXT` when it is called, `ptEnd`) into a buffer fresh since
  that call (`ptA_below`).

  ## Main results

  * `cl1_okS`
-/

import Rv64mc.Proof.Bus.BusBalBS.Defs
import Rv64mc.Proof.Bus.BusBalBC.ACl1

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
/-- **From the claims' closure to the third claim with no abort, with the claims**: `try_map`, `From`, `C1InvB` and
    the first two claims `ClP`. -/
theorem cl1_okS (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needT needF : Nat} (hnT : 1152 + needT ≤ need) (hnF : 1152 + needF ≤ need)
    (htm : TmW env p L.tryMapNeverShortCircuitCH2be087e3.idx needT) (hfr : FrW env p L.«from».idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hl : Spec.Bus.LayoutAt env m (regs .x11) l bc)
    (hok : Layout.LayoutOkB.LayoutOkI l)
    (hnext : ∀ R M, C1InvB env ret top regs m l R M ∧ ClP m (regs .x11) top 2 M ∧ SP top 2 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 364, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, SInvB env ret top regs m l R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, hB, hL3, hWv, hWl, hPt, hVa, hMe⟩, hTX,
    hBK, hx9, hPL, hML⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have htm' := tm_sealedC (ret := ret) htm hC hlim hW.top_le
  have hfr' := fr_sealedB (ret := ret) hfr hC hlim hW.top_le
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 := ⟨h2, h8, h22, h23⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hL3 (And.intro hWv (And.intro hWl (And.intro hPt
    (And.intro hVa hMe))))))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h19 (And.intro h18 (And.intro h24 (And.intro h26 (And.intro h27
    (And.intro h20 (And.intro h21 h25)))))))
  have hZ := PLift.up (And.intro hTX (And.intro hBK (And.intro hx9 (And.intro hPL (And.intro hML
    (And.intro hCB (And.intro hl hok)))))))
  clear hB h2 h8 h22 h23 hC hL3 h19 h18 h24 h26 h27 h20 h21 h25 hWv hWl hPt hVa hMe hTX hBK hx9 hPL hML hCB hl hok
  rv_introT hR
  rv_symT hp stop [364] with [hL, hlim] using [htm', hfr']
  · unfold TmPreB TmPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq,
      Transcript.getMem_setMem_off]
    obtain ⟨hB, -, -, -, ⟨⟨hb, hl', -⟩, h19', -⟩, -, hMe⟩ := hX.down
    refine ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, ⟨by tn, by tn, slot_al h16 (by decide)⟩, ?_,
      ⟨by tn, by tn, slot_al h16 (by decide)⟩, ?_, ?_⟩, ?_, ?_⟩
    · rw [hY.down.1]
      exact (Runtime.DropSliceT.BufT.of_le hb (by omega)).mono (by nxf; exact Nat.le_refl _)
    · exact (((((((FR.refl (a := top.toNat - 1152 + 480) (b := top.toNat - 1152 + 504)).set (by tn)).set
        (by tn)).set (by tn)).set (by tn)).set (by tn)).set (by tn)).set (by tn) |>.vecT hMe
        (by nxf; exact Nat.le_refl _) (by tn) (by tn)
    · repeat (apply bs_slot hCX.down.tO hlim (by decide) (by decide))
      exact hB
    · have := hZ.down.2.2.2.2.1
      rw [Runtime.VecHdrT.vecLen_eq] at this
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at this
      rw [this]; decide
    · nxf
      unfold TryMapB.tmBudget
      simp only [updReg, Tactic.rf_get_x11, reduceCtorEq, ite_false]
      simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq,
        Transcript.getMem_setMem_off]
      rw [hY.down.1]
      exact fit_tm hZ.down.1.2 (lm_30 hZ.down.2.2.2.2.2.2.1 hZ.down.2.2.2.2.2.2.2) hZ.down.2.2.2.2.2.1.fit
  · unfold TmPostC at hret1_16
    obtain ⟨hret1_16, hcx⟩ := hret1_16
    have hN1 : (env.next m1).toNat ≤ (env.next M).toNat + 2 * (16 * (m.getMem (regs .x11 + 152#64)).toNat + 7) := by
      have h := hret1_16
      unfold TmPostB at h
      have h := h.2.2.1
      unfold TryMapB.tmBudget at h
      simp only [updReg, Tactic.rf_get_x11, reduceCtorEq, ite_false] at h
      simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq,
        Transcript.getMem_setMem_off, next_slot hlim] at h
      rw [hY.down.1] at h
      exact h
    unfold TmPostB TmPost at hret1_16
    unfold FrPreB FrPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    exact ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, ⟨by tn, by tn, slot_al h16 (by decide)⟩,
      hret1_16.1.1⟩, fit_fr hZ.down.1.2 hN1 (lm_30 hZ.down.2.2.2.2.2.2.1 hZ.down.2.2.2.2.2.2.2)
        hZ.down.2.2.2.2.2.1.fit⟩
  · unfold TmPostC at hret1_16
    obtain ⟨hret1_16, hcx⟩ := hret1_16
    have hN1 : (env.next m1).toNat ≤ (env.next M).toNat + 2 * (16 * (m.getMem (regs .x11 + 152#64)).toNat + 7) := by
      have h := hret1_16
      unfold TmPostB at h
      have h := h.2.2.1
      unfold TryMapB.tmBudget at h
      simp only [updReg, Tactic.rf_get_x11, reduceCtorEq, ite_false] at h
      simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq,
        Transcript.getMem_setMem_off, next_slot hlim] at h
      rw [hY.down.1] at h
      exact h
    unfold TmPostB TmPost at hret1_16
    unfold FrPostB FrPost at hret2_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false] at hret1_16 hret2_16
    obtain ⟨⟨-, hF1, -, hT0, hT1⟩, hK1, -, hg1⟩ := hret1_16
    obtain ⟨L, hLe, hcl⟩ := hcx
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false] at hLe hcl
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq,
      Transcript.getMem_setMem_off] at hLe
    rw [hY.down.1] at hLe
    subst hLe
    obtain ⟨⟨hB2, hF2, -, hV2, hl2, hfr2, hby⟩, hK2, hN2, hg2⟩ := hret2_16
    obtain ⟨hB0, hL3, hWv, hWl, ⟨hpv, h19', h18'⟩, ⟨c, hva⟩, hMe⟩ := hX.down
    obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := hY.down
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    have ns : (env.next M).toNat ≤ (env.next m1).toNat := by
      have e : env.next (((((((M.setMem (top + 18446744073709550648#64) (R .x12)).setMem
          (top + 18446744073709550656#64) (R .x11)).setMem (top + 18446744073709550624#64) (R .x9)).setMem
          (top + 18446744073709551440#64) (top + 18446744073709551511#64)).setMem (top + 18446744073709551448#64)
          (M.getMem (top + 18446744073709550704#64))).setMem (top + 18446744073709551456#64) (R .x19)).setMem
          (top + 18446744073709551464#64) (top + 18446744073709550944#64)) = env.next M := by nxf
      rw [e] at n1; exact n1
    have nM : (env.next M).toNat ≤ (env.next m2).toNat := by omega
    have kA : ∀ a b : Nat, top.toNat - 1152 + 216 ≤ a → b ≤ top.toNat - 1152 + 504 → FR a b M m2 :=
      fun a b ha hb => ((((((((FR.refl.set (by tn)).set (by tn)).set (by tn)).set (by tn)).set (by tn)).set
        (by tn)).set (by tn)).fk hF1 (by omega) (by omega) (.inl (by tn))).fk hF2 (by omega) (by omega)
        (.inl (by tn))
    have kV : m2.getMem (top + 18446744073709550624#64) = R .x9 := by
      rw [hF2 _ (by tn) (by tn) (.inl (by tn)), hF1 _ (by tn) (by tn) (.inl (by tn))]
      simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off]
    have rd : ∀ c : Word, top.toNat - 1152 + 216 ≤ (top + c).toNat → (top + c).toNat < top.toNat - 1152 + 248 →
        m2.getMem (top + c) = M.getMem (top + c) := fun c h1 h2 => kA _ _ (Nat.le_refl _) (by omega) _ h1 h2
    have p0 := rd 18446744073709550680#64 (by tn) (by tn)
    have p1 := rd 18446744073709550704#64 (by tn) (by tn)
    have p2 := rd 18446744073709550696#64 (by tn) (by tn)
    have p3 := rd 18446744073709550688#64 (by tn) (by tn)
    have hb2 := Layout.FormReprT.vecT_buf hV2
    rw [hl2] at hb2
    obtain ⟨hq1, hq2, hq3⟩ := hb2.1.resolve_left (by decide)
    unfold Env.Live at hq2
    have hnx2 := hret2_14.2.1
    have hnM := hB0.1.1.2.1
    have hkS : HK env M ((((((((M.setMem (top + 18446744073709550648#64) (R .x12)).setMem
          (top + 18446744073709550656#64) (R .x11)).setMem (top + 18446744073709550624#64) (R .x9)).setMem
          (top + 18446744073709551440#64) (top + 18446744073709551511#64)).setMem (top + 18446744073709551448#64)
          (M.getMem (top + 18446744073709550704#64))).setMem (top + 18446744073709551456#64) (R .x19)).setMem
          (top + 18446744073709551464#64) (top + 18446744073709550944#64))) := by
      repeat (refine HK.set ?_ (by first | (nxf; exact hnM) | exact hnM) (by tn))
      exact HK.refl
    have hk : HK env M m2 := hkS.trans (hK1.trans hK2)
    refine hnext _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, y7, y8, p1.symm, hB2,
      bl3_keep hL3 (kA _ _ (by omega) (by omega)) nM hlim,
      (kA (top.toNat - 1152 + 456) (top.toNat - 1152 + 480) (by omega) (by omega)).vecT hWv nM (by tn) (by tn),
      by rw [(kA (top.toNat - 1152 + 456) (top.toNat - 1152 + 480) (by omega) (by omega)).len
        (Layout.FormReprT.vecT_lt hWv) (by tn) (by tn)]; exact hWl,
      ⟨by rw [p0, p1, p2]; exact hpv.mono nM, by rw [p2]; exact h19', by rw [p2]; exact h18'⟩,
      ⟨c, by rw [p3, kV]; exact hva.mono nM⟩,
      (kA (top.toNat - 1152 + 480) (top.toNat - 1152 + 504) (by omega) (by omega)).vecT hMe nM (by tn) (by tn),
      ⟨hV2, fun j hj => ?_⟩, hl2, by have := hfr2.1; omega⟩, (env.next M).toNat,
      ⟨⟨?_, next_c1 hZ.down.1.2 hN1 (lm_30 hZ.down.2.2.2.2.2.2.1 hZ.down.2.2.2.2.2.2.2) hN2⟩,
        hZ.down.2.1.toW.keep hlim hW.top_le (kA _ _ (by omega) (by omega)) (hk.toW (Nat.le_refl _)), nM, ?_, ?_,
        ?_⟩, by have := hfr2.1; omega⟩, ?_, ?_⟩
    · have e2 : (2#64).toNat = 2 := rfl
      rw [hl2, e2] at hj
      rw [e2] at hq2
      have hT : VecT env m1 (top + 18446744073709551176#64 + BitVec.ofNat 64 (48 * j)) 16 := by
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · simpa using hT0
        · exact hT1
      have hlay := env.layout
      have hhe := env.heapEnd.isLt
      have e48 : (vecPtr m2 (top + 18446744073709550968#64) + BitVec.ofNat 64 (48 * j)).toNat =
          (vecPtr m2 (top + 18446744073709550968#64)).toNat + 48 * j := toNat_add_ofNat (by omega)
      exact copy_vecT hby hq3 (slot_al h16 (by decide)) (by omega) (by omega) (by omega) (by tn) hT
        (.inl ⟨by omega, by omega⟩) n2
    · show _ = 0#64
      rw [hg2, hg1]
      repeat rw [tag_set hCX.down hlim (by decide)]
      exact hZ.down.1.1
    · unfold ValLenW
      exact BitVec.eq_of_toNat_eq (by rw [kV, hZ.down.2.2.1]; rfl)
    · have hP := hZ.down.2.2.2.1
      unfold PtLenW at hP ⊢
      rw [kA (top.toNat - 1152 + 216) (top.toNat - 1152 + 504) (by omega) (by omega) _ (by tn) (by tn),
        kA (top.toNat - 1152 + 216) (top.toNat - 1152 + 504) (by omega) (by omega) _ (by tn) (by tn)]
      exact hP
    · have hM := hZ.down.2.2.2.2.1
      rw [Runtime.VecHdrT.vecLen_eq] at hM ⊢
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hM ⊢
      rw [kA (top.toNat - 1152 + 216) (top.toNat - 1152 + 504) (by omega) (by omega) _ (by tn) (by tn)]
      exact hM
    · have hlay := env.layout
      have hhe := env.heapEnd.isLt
      have e2 : (2#64).toNat = 2 := rfl
      rw [e2] at hq2
      unfold ClP
      simp only [clH]
      refine ⟨by rw [hl2]; decide, by omega, fun j hj => ?_⟩
      rw [clLog_ne3 (by omega)]
      exact claimV_copy hby hq3 (slot_al h16 (by decide)) (by omega) (by omega) (by tn) (hcl j hj)
    · have hlay := env.layout
      have hhe := env.heapEnd.isLt
      have e2 : (2#64).toNat = 2 := rfl
      rw [e2] at hq2
      unfold SP SepAt
      simp only [clH]
      refine ⟨by rw [hl2]; decide, by omega, fun j hj => ?_⟩
      have hT : VecT env m1 (top + 18446744073709551176#64 + BitVec.ofNat 64 (48 * j)) 16 := by
        rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
        · simpa using hT0
        · exact hT1
      obtain ⟨f1, f2⟩ := pl_copy hby hq3 (slot_al h16 (by decide)) (i := j) (by omega) (by omega) (by tn)
      exact ptA_below hT f1 f2 (by have := hfr2.1; omega)


end Rv64mc.Proof.Bus.BusBalBS

/-- info: 'Rv64mc.Proof.Bus.BusBalBS.cl1_okS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBS.cl1_okS

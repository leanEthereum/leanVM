/-
  Rv64mc.Proof.Bus.TableSumcheckBF.Mid2

  `TableSumcheckBP.Mid2` restated in namespace `BF`, over `TableSumcheckBF.Defs`' `RowsXP`.

  A pass of `table_sumcheck`'s terminal loop with the rows' points (`TableSumcheckBP`), its forms' values:
  `TableSumcheckB`'s `tc_okB`, `x426_okB`, `l7B` and `mid_okB` over the invariants with the points.

  ## Main definitions

  * `L7P`, `S426P`, `MidOkXP`

  ## Main results

  * `tc_okP`, `x426_okP`, `l7P`, `mid_okP`
-/

import Rv64mc.Proof.Bus.TableSumcheckBF.Mid1

namespace Rv64mc.Proof.Bus.TableSumcheckB.BF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Keccak.TryFromFnT (SliceT)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Spec.Bus (FormsAt)
open Rv64mc.Proof.Layout.FormReprT (FormT)
open Rv64mc.Proof.Bus.TableSumcheckT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option hygiene false in
/-- `PMP` back through a frame store. -/
local macro "pms" : tactic => `(tactic| refine (pmP_slot hC ?_ hlim (by decide) (by decide) (by tn) (by tn)).1)

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-! ### The buffer -/

/-- The forms' loop head (instruction 415) with no abort: `L7`, `PMP`'s additions, `NEXT` within `cR + (t + 1) pT`,
    the zip's length, the next cursor (`x18`), the forms' count the form powers', the forms `bus_forms[t]`. -/
def L7P (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat)
    (FP B : Word) (c j : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  L7 env ret top regs m W RP n Z t FP B c j R M ∧ RowsXP env regs m M RP n ∧ Ground M (tr m top) false ∧
    (env.next M).toNat ≤ (env.next m).toNat + (cR (eqN regs m) (nT regs) + t * pT (nF regs) + pT (nF regs)) ∧
    n = min (nT regs) (nH regs) ∧ Z = zN regs ∧ (R .x18).toNat = ncSum regs m (t + 1) ∧ c = nF regs ∧
    FP = m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 8#64)

set_option rv_sym.heap true in
/-- **The forms' values' buffer with no abort** (instructions 372 to 414). -/
theorem tc_okP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needA needR : Nat} (hnA : 336 + needA ≤ need) (hnR : 336 + needR ≤ need)
    (hal : AlW env p L.alloc.idx needA) (hres : RsW env p L.reserve.idx needR)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z t : Nat}
    (hloop : ∀ FP B c R M, L7P env ret top regs m W RP n Z t FP B c 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 830, ret, top⟩ :: rest, R, M⟩)
    (hnone : ∀ B R M, S427P env ret top regs m W RP n Z t B 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 854, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S372P env ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 744, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h8, h24, h22, h27, htZ, hZL, hZn, hZf, hP⟩, hRX, hG, hNx, hn, hZ, h18⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hres' := rsB_seal hres
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs0 := hP.1.1.2.2.1
  have hnM := hP.1.1.1.2.1
  have hnm := hn0.trans hnM
  obtain h0 | ⟨hFw, hFa, hFn⟩ := hC.forms.1
  · omega
  have hlF := hFw.lt
  have ef : (R .x24).toNat = (regs .x15 + BitVec.ofNat 64 (24 * t)).toNat := by
    rw [h24, toNat_add_ofNat (by omega)]
  have ef' : R .x24 = regs .x15 + BitVec.ofNat 64 (24 * t) := BitVec.eq_of_toNat_eq ef
  have hFo := forms_ok hC.forms (t := t) (by omega) hnm
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  have e0 : (regs .x15 + BitVec.ofNat 64 (24 * t)).toNat = (regs .x15).toNat + 24 * t := toNat_add_ofNat (by omega)
  have e16 : (regs .x15 + BitVec.ofNat 64 (24 * t) + 16#64).toNat = (regs .x15).toNat + 24 * t + 16 := by
    rw [toNat_add_ofNat (by omega), e0]
  have hcm : M.getMem (R .x24 + 16#64) = m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 16#64) := by
    rw [ef']; exact keep_low hC hx2 hP.1 hnm (by omega) (by rw [e16]; omega)
  have hcN : (M.getMem (R .x24 + 16#64)).toNat = nF regs := by rw [hcm]; exact forms_len hCB (by omega)
  have hr := room hCB hx2 (t := t) (by omega)
  have hpT : pT (nF regs) = 64 * nF regs + 181 := (ts_vals 0 0 (nF regs)).2.2.2.2.2.2.2
  have hcb : (M.getMem (R .x24 + 16#64)).toNat < 2 ^ 28 := by
    rw [hcm]
    have hE := hW.heapEnd_le
    rcases hFo.2 with h | ⟨h, -⟩
    · omega
    · unfold InWin at h; omega
  have hX := PLift.up (And.intro hP (And.intro hRX hG))
  clear hP hRX hG
  rv_introT hR
  rv_symT hp stop [830, 854] with [hL, hlim] using [hal, hres']
  · exact absurd (ovf_ok hcb) hc
  all_goals
    obtain ⟨hP, hRX, hG⟩ := hX.down
    have hRo := hP.2.2.2.1
    have hge := hW.next_ge
    have hE := hW.heapEnd_le
  all_goals obtain ⟨hs16, h16c⟩ := ovf16 hc_1
  · have e := congrArg BitVec.toNat hc
    rw [hs16] at e
    simp only [BitVec.toNat_ofNat] at e
    refine rspreB_of (cap := 0#64) (ptr := 8#64) (a := top + 18446744073709551424#64) (c := 0)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim hW.top_le (by tn) (by tn)
      (by tn) ?_ ?_ ?_ (.inl rfl) rfl ?_ hE ?_
    · simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
        MachineState.getMem_setMem_eq]
    · simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd,
        MachineState.getMem_setMem_eq]
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; omega
    · rw [next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn),
        next_slot hlim (by tn)]
      omega
  · have e := congrArg BitVec.toNat hc_2
    rw [hs16] at e
    simp only [BitVec.toNat_ofNat] at e
    obtain ⟨P2, rd2⟩ := pmP_call (ret := ret) (W := W) (RP := RP) (n := n) hC
      (by pms; pms; pms; pms; pms; exact ⟨hP, hRX, hG⟩) hlim
      hret2_14 hret2_17 hret2_15
      (fun a ha => grow_out (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim
        hW.top_le ha) keep2_1 hx2
    unfold RsPostC at hret2_16
    obtain ⟨hrs, hnb⟩ := hret2_16
    rw [rs_budget_of (a := top + 18446744073709551424#64) (cap := 0#64) (c := 0)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq])
      (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd,
        MachineState.getMem_setMem_eq]) rfl
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; omega)] at hnb
    rw [next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn),
      next_slot hlim (by tn)] at hnb
    have hk := rs_keep (a := top + 18446744073709551424#64) (k := M.getMem (R .x24 + 16#64)) hrs
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
          exact ‹M.getMem (R .x24 + 16#64) = 0#64›.symm)
      (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq])
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
      MachineState.getMem_setMem_eq] at hk
    refine hnone (m2.getMem (top + 18446744073709551432#64)) _ _ ⟨⟨⟨rfl, rfl, rfl, ?_⟩, ?_, ?_, htZ, hZL, hZn, hZf,
      ?_, .inl ⟨rfl, hk.1⟩, P2.1⟩, ⟨P2.2.2, by omega⟩, P2.2.1, hn, hZ, ?_, by omega⟩
    · rw [Tactic.rf_get_x12]
    · rw [Tactic.rf_get_x22]; exact h22
    · rw [Tactic.rf_get_x27, hk.2]; rfl
    · rw [rd2 _ (by tn) fun ha => by
        have := grow_out (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim
          hW.top_le ha
        have : (top + 18446744073709551360#64).toNat = top.toNat - 256 := by tn
        omega]
      simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
      exact h27
    · rw [Tactic.rf_get_x18]; exact h18
  · exfalso
    have e := congrArg BitVec.toNat ‹M.getMem (R .x24 + 16#64) <<< 4 = 0#64›
    rw [hs16] at e
    exact hc (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat] at e ⊢; omega))
  · rw [hs16]; exact h16c
  · simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [hs16]
    omega
  · exfalso
    rw [hc] at hret3_16
    simp only [BitVec.toNat_ofNat] at hret3_16
    omega
  · rw [hs16] at hret3_18
    simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hs16]
      at hret3_19
    refine rspreB_of (cap := M.getMem (R .x24 + 16#64)) (ptr := r3 .x10) (a := top + 18446744073709551424#64)
      (c := nF regs) (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim hW.top_le (by tn) (by tn)
      (by tn) ?_ ?_ ?_ (.inr ⟨by omega, ?_, hret3_17⟩) hcN ?_ hE ?_
    · simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq]
    · simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
        MachineState.getMem_setMem_eq]
    · simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd,
        MachineState.getMem_setMem_eq]
    · unfold Env.Live
      rw [next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn)]
      omega
    · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hcN
    · rw [next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn)]
      omega
  · exact absurd (by rw [‹M.getMem (R .x24 + 16#64) = 0#64›]; rfl) hc_2
  · rw [hs16] at hret3_18
    simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, hs16]
      at hret3_19
    obtain ⟨P3, rd3⟩ := pmP_call (ret := ret) (W := W) (RP := RP) (n := n) hC (by pms; exact ⟨hP, hRX, hG⟩) hlim
      hret3_14 hret3_20 hret3_15 (fun _ h => h.elim) (fun a h _ => keep3_1 a h) hx2
    obtain ⟨P5, rd5⟩ := pmP_call (ret := ret) (W := W) (RP := RP) (n := n) hC (by pms; pms; pms; pms; exact P3) hlim
      hret5_14 hret5_17 hret5_15 (fun a ha => grow_out (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq,
        ↓reduceIte]) hlim hW.top_le ha) keep5_1 hx2
    unfold RsPostC at hret5_16
    obtain ⟨hrs, hnb⟩ := hret5_16
    rw [rs_budget_of (a := top + 18446744073709551424#64) (cap := M.getMem (R .x24 + 16#64)) (c := nF regs)
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq])
      (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd,
        MachineState.getMem_setMem_eq]) hcN
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; exact hcN)] at hnb
    rw [next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn)] at hnb
    have hk := rs_keep (a := top + 18446744073709551424#64) (k := M.getMem (R .x24 + 16#64)) hrs
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp (disch := decide) only [Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq])
      (by simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, MachineState.getMem_setMem_eq])
    simp (disch := decide) only [BitVec.add_assoc, BitVec.reduceAdd, Transcript.getMem_setMem_off,
      MachineState.getMem_setMem_eq] at hk
    obtain ⟨hk1, hk2⟩ := hk
    have e8 : (regs .x15 + BitVec.ofNat 64 (24 * t) + 8#64).toNat = (regs .x15).toNat + 24 * t + 8 := by
      rw [toNat_add_ofNat (by omega), e0]
    have hfm : M.getMem (R .x24 + 8#64) = m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 8#64) := by
      rw [ef']; exact keep_low hC hx2 hP.1 hnm (by omega) (by rw [e8]; omega)
    have hcz : (m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 16#64)).toNat ≠ 0 := fun h =>
      hc (by rw [hcm]; exact BitVec.eq_of_toNat_eq h)
    obtain ⟨-, hFP⟩ := id hFo
    obtain h0 | ⟨-, -, hFPn⟩ := hFP
    · exact absurd h0 hcz
    have hcN' := hcN
    rw [hcm] at hs16 h16c hret3_18 hret3_19 hcN'
    have hn3 := hret3_14.1
    have hn5 := hret5_14.1
    rw [next_slot hlim (by tn)] at hn3
    rw [next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn), next_slot hlim (by tn)] at hn5
    have hnX := P5.1.1.1.1.2.1
    have hRL := hRo.1
    obtain ⟨P6, n6⟩ := pmP_slot (c := 18446744073709551376#64) (v := MachineState.getMem m5
      (top + 18446744073709551432#64)) hC P5 hlim (by decide) (by decide)
      (by tn) (by tn)
    refine hloop (m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 8#64)) (r3 .x10)
      ((m.getMem (regs .x15 + BitVec.ofNat 64 (24 * t) + 16#64)).toNat) _ _ ⟨⟨⟨rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_,
      ?_, by omega, htZ, hZL, hZn, hZf, ?_, ?_, hFo, ?_, P6.1⟩, P6.2.1, P6.2.2, by rw [n6]; omega, hn, hZ, ?_, hcN',
      rfl⟩
    · rw [Tactic.rf_get_x8]; exact h8
    · rw [Tactic.rf_get_x22]; exact h22
    · rw [Tactic.rf_get_x21, hfm, toNat_add_ofNat (by omega)]
    · rw [Tactic.rf_get_x20, hfm, hcm, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, shl_toNat (by omega),
        shl_toNat (by omega), BitVec.toNat_ofNat]
      omega
    · rw [Tactic.rf_get_x24, hk1, hk2, toNat_add_ofNat (by simp; omega)]; simp
    · rw [Tactic.rf_get_x27, hk2, BitVec.add_zero, hcm]
    · rw [MachineState.getMem_setMem_eq, hk1]
    · simp (disch := decide) only [Transcript.getMem_setMem_off]
      have z5 := rd5 (top + 18446744073709551360#64) (by tn) (grow_not
        (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) hlim hW.top_le (by left; tn))
      have z3 : m3.getMem (top + 18446744073709551360#64) = R .x27 :=
        (keep3_1 (top + 18446744073709551360#64) (Tactic.le_of_toNat (by
          have : (top + 18446744073709551360#64).toNat = top.toNat - 256 := by tn
          rw [this, hsp]; omega))).trans MachineState.getMem_setMem_eq
      rw [z5]
      simp (disch := decide) only [Transcript.getMem_setMem_off]
      rw [z3]
      exact h27
    · unfold BufOk
      rw [next_slot hlim (by tn)]
      refine .inr ⟨.inl ⟨by omega, by omega⟩, hret3_17, by omega, hRL.imp id fun h => by omega, by omega⟩
    · rw [Tactic.rf_get_x18]; exact h18

/-- Instruction 426 (after the last form) with no abort: `S426`, `PMP`'s additions, `NEXT` within `cR + (t + 1) pT`,
    the zip's length, the next cursor (`x18`), the forms' count the form powers'. -/
def S426P (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat) (B : Word)
    (c : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  S426 env ret top regs m W RP n Z t B c R M ∧ RowsXP env regs m M RP n ∧ Ground M (tr m top) false ∧
    (env.next M).toNat ≤ (env.next m).toNat + (cR (eqN regs m) (nT regs) + t * pT (nF regs) + pT (nF regs)) ∧
    n = min (nT regs) (nH regs) ∧ Z = zN regs ∧ (R .x18).toNat = ncSum regs m (t + 1) ∧ c = nF regs

set_option rv_sym.heap true in
/-- **The buffer reloaded with no abort** (instruction 426). -/
theorem x426_okP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) {W RP : Word} {n Z t : Nat} {B : Word} {c : Nat}
    (hok : ∀ R M, S427P env ret top regs m W RP n Z t B c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 854, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S426P env ret top regs m W RP n Z t B c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 852, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h60, h22, h27, htZ, hZL, hZn, hZf, h50, hBo, hP⟩, hRX, hG, hNx, hn', hZ, h18, hcF⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hc0 := hP.1.1.2.1
  have hX := PLift.up (And.intro hBo (And.intro hP (And.intro hRX hG)))
  have htop := hW.top_le
  clear hBo hP hRX hG
  rv_introT hR
  rv_symT hp stop [854] with [hlim]
  refine hok _ _ ⟨⟨⟨rfl, ?_, ?_, ?_⟩, ?_, ?_, htZ, hZL, hZn, hZf, h50, hX.down.1, hX.down.2.1⟩,
    ⟨hX.down.2.2.2, hNx⟩, hX.down.2.2.1, hn', hZ, ?_, hcF⟩
  · rw [Tactic.rf_get_x9]
  · rw [Tactic.rf_get_x19]
  · rw [Tactic.rf_get_x12]; exact h60
  · rw [Tactic.rf_get_x22]; exact h22
  · rw [Tactic.rf_get_x27]; exact h27
  · rw [Tactic.rf_get_x18]; exact h18

set_option rv_sym.heap true in
/-- **The forms' loop with no abort**, from its head: one form's value, back to the head or on to instruction 426. -/
theorem l7P (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needF : Nat} (hnF : 336 + needF ≤ need) (hfv : FvW env p L.evaluate.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z t : Nat}
    {FP B : Word} {c : Nat}
    (hok : ∀ R M, S426P env ret top regs m W RP n Z t B c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 852, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ j, k = c - j ∧ L7P env ret top regs m W RP n Z t FP B c j R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 830, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => ∃ j, k = c - j ∧ L7P env ret top regs m W RP n Z t FP B c j R M)
    fun k R M ⟨j, hk, hI⟩ ih => ?_
  obtain ⟨⟨hR, h8, h22, h21, h20, h24, h27, hj, htZ, hZL, hZn, hZf, h60, h50, hFo, hBo, hP⟩, hRX, hG, hNx, hn, hZ,
    h18, hcF, hFP⟩ := hI
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs0 := hP.1.1.2.2.1
  have hnM := hP.1.1.1.2.1
  have hnm := hn0.trans hnM
  have hRo := hP.2.2.2.1
  obtain ⟨-, hRw, hRa⟩ := hRo.win (j := t) (by omega)
  have hlR := hRw.lt
  obtain ⟨hFs, hFw⟩ := hFo
  obtain h0 | ⟨hFw, hFa, hFn⟩ := hFw
  · omega
  have hlF := hFw.lt
  obtain h0 | ⟨hBw, hBa, hB1, hB2, hB3⟩ := hBo
  · exact absurd h0.1 (by omega)
  have hlB := hBw.lt
  obtain ⟨fs, hfs, hfl, hidx⟩ := hCB.shape.forms t (by omega)
  have hjf : j < fs.length := by omega
  have hLF := Layout.FormIdxGlue.formsAt_get hfs hjf
  rw [Runtime.VecHdrT.vecPtr_eq, ← hFP] at hLF
  have hop : opN regs m t < 6 := hCB.shape.op t (by omega)
  have hw0 := wOf_pos hop
  have ea : (R .x8 + 32#64).toNat = RP.toNat + (48 * t + 32) := by rw [toNat_add_ofNat (by omega), h8]; omega
  have eb : (R .x8 + 40#64).toNat = RP.toNat + (48 * t + 40) := by rw [toNat_add_ofNat (by omega), h8]; omega
  have e0 : (RP + BitVec.ofNat 64 (48 * t)).toNat = RP.toNat + 48 * t := toNat_add_ofNat (by omega)
  have e24 : (RP + BitVec.ofNat 64 (48 * t) + 24#64).toNat = RP.toNat + 48 * t + 24 := by
    rw [toNat_add_ofNat (by omega), e0]
  have eA : R .x8 + 32#64 = RP + BitVec.ofNat 64 (48 * t) + 24#64 + 8#64 :=
    BitVec.eq_of_toNat_eq (by rw [ea, toNat_add_ofNat (by omega), e24]; omega)
  have eB : R .x8 + 40#64 = RP + BitVec.ofNat 64 (48 * t) + 24#64 + 16#64 :=
    BitVec.eq_of_toNat_eq (by rw [eb, toNat_add_ofNat (by omega), e24]; omega)
  obtain ⟨hlen, -⟩ := hRX.rx t (by omega)
  rw [Runtime.VecHdrT.vecLen_eq, ← eB] at hlen
  obtain ⟨hbv, -, -⟩ := Layout.FormReprT.vecT_buf (hRo.2.2.2 t (by omega)).2
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq, ← eA, ← eB] at hbv
  have hlv : (M.getMem (R .x8 + 32#64)).toNat + 16 * (M.getMem (R .x8 + 40#64)).toNat ≤ (env.next M).toNat := by
    rcases hbv with h0 | ⟨-, h2, -⟩
    · omega
    · unfold Env.Live at h2; rw [Nat.mul_comm] at h2; exact h2
  have ef8 : (R .x21 + 18446744073709551608#64).toNat = FP.toNat + (24 * j + 8) := by tn
  have ef16 : (R .x21).toNat = FP.toNat + (24 * j + 16) := by omega
  have eB' : (R .x24 + 18446744073709551608#64).toNat = B.toNat + 16 * j := by tn
  have eB8 : (R .x24).toNat = B.toNat + (16 * j + 8) := by omega
  have hX := PLift.up (And.intro hP (And.intro hRX hG))
  have hY := PLift.up (And.intro hLF (And.intro hidx (And.intro hlv hlen)))
  have hZ2 := PLift.up (And.intro hNx (And.intro hn (And.intro hZ (And.intro h18 (And.intro hcF hFP)))))
  clear hP hRX hG hLF hidx hlv hlen hbv hfs hNx hn hZ h18 hcF hFP
  rv_introT hR
  rv_symT hp stop [830, 852] with [hL, hlim] using [hfv]
  · have hP := hX.down.1
    obtain ⟨hLF, hidx, hlv, hlen⟩ := hY.down
    have efj : (FP + BitVec.ofNat 64 (24 * j)).toNat = FP.toNat + 24 * j := toNat_add_ofNat (by omega)
    have a8 : R .x21 + 18446744073709551608#64 = FP + BitVec.ofNat 64 (24 * j) + 8#64 :=
      BitVec.eq_of_toNat_eq (by rw [ef8, toNat_add_ofNat (by omega), efj]; omega)
    have a16 : R .x21 = FP + BitVec.ofNat 64 (24 * j) + 16#64 :=
      BitVec.eq_of_toNat_eq (by rw [ef16, toNat_add_ofNat (by omega), efj]; omega)
    have key : ∀ r : Reg → Word, FePre env r M → Layout.FormEvaluateT.PreT env r M := fun r h => by
      unfold FePre at h; exact h
    unfold Spec.Bus.LiveFormAt at hLF
    have hE := env.heapEnd.isLt
    refine Layout.FormIdxGlue.preG_of_formIn (lo := 0#64) (hi := env.next m) (a := FP + BitVec.ofNat 64 (24 * j))
      (w := wOf (opN regs m t)) (cs := colAt M (M.getMem (R .x8 + 32#64)) (M.getMem (R .x8 + 40#64)).toNat)
      (key _ (fepre_of hC hx2 hP.1 hnm (by omega) (hFs j hj) (by rw [efj]; omega) ?_ ?_ ?_)) ?_ ?_
      (Layout.FormInKeep.formIn_keep hLF (fun k hk => keep_low hC hx2 hP.1 hnm (by omega) ?_)
        fun b _ hb => keep_low hC hx2 hP.1 hnm (by omega) hb) hn0 (hidx _ (List.getElem_mem hjf)) ?_ ?_ ?_ ?_ <;>
      try simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    · rw [a8]
    · rw [a16]
    · exact (row_slice (j := t) hRo (by omega) hnM (by rw [ea]; omega) (by rw [eb]; omega)).1
    · rw [a8, Runtime.VecHdrT.vecPtr_eq]
    · rw [a16, Runtime.VecHdrT.vecLen_eq]
    · rw [toNat_add_ofNat (by omega), efj]; omega
    · exact eListAt_colAt (by omega)
    · simp only [colAt, List.length_ofFn]
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)])
    · simp only [colAt, List.length_ofFn]; omega
    · simp only [colAt, List.length_ofFn]; exact ⟨.inl (by omega), by omega⟩
  all_goals
    obtain ⟨P1, -⟩ := pmP_call (ret := ret) (W := W) (RP := RP) (n := n) hC hX.down hlim hret1_14 hret1_17 hret1_15
      (fun _ h => h.elim) (fun a h _ => keep1_1 a h) hx2
    have hn1 := hret1_14.1
    have hnx1 := P1.1.1.1.1.2.1
    obtain ⟨P2, n2⟩ := pmP_buf (a := R .x24 + 18446744073709551608#64) (v := r1 .x10) hC P1 hlim (by omega)
      (by omega) (hB2.imp id fun h => by omega)
    obtain ⟨P3, n3⟩ := pmP_buf (a := R .x24) (v := r1 .x11) hC P2 hlim (by omega) (by rw [n2]; omega)
      (hB2.imp id fun h => by omega)
    have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
    have fk : ∀ c : Word, top.toNat - 336 ≤ (top + c).toNat →
        ((m1.setMem (R .x24 + 18446744073709551608#64) (r1 .x10)).setMem (R .x24) (r1 .x11)).getMem (top + c) =
          M.getMem (top + c) := fun c h => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), keep1_1 _ (Tactic.le_of_toNat (by omega))]
    have hBo' : BufOk env m ((m1.setMem (R .x24 + 18446744073709551608#64) (r1 .x10)).setMem (R .x24) (r1 .x11))
        RP (regs .x12) B c := .inr ⟨hBw, hBa, hB1, hB2, by rw [n3, n2]; omega⟩
    have h60' := (fk _ (by tn)).trans h60
    have h50' : (((m1.setMem (R .x24 + 18446744073709551608#64) (r1 .x10)).setMem (R .x24) (r1 .x11)).getMem
        (top + 18446744073709551360#64)).toNat = Z := by rw [fk _ (by tn)]; exact h50
    have hN3 : (env.next ((m1.setMem (R .x24 + 18446744073709551608#64) (r1 .x10)).setMem (R .x24)
        (r1 .x11))).toNat ≤ (env.next m).toNat + (cR (eqN regs m) (nT regs) + t * pT (nF regs) + pT (nF regs)) := by
      have hNx := hZ2.down.1
      rw [n3, n2]; omega
  · have hj1 : j + 1 < c := by
      refine Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [toNat_add_ofNat (by omega), h21, h20]; omega
    refine ih (k - 1) _ _ (by omega) ⟨j + 1, by omega, ⟨⟨⟨rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, hj1, htZ, hZL, hZn,
      hZf, h60', h50', ⟨hFs, .inr ⟨hFw, hFa, hFn⟩⟩, hBo', P3.1⟩, P3.2.1, P3.2.2, hN3, hZ2.down.2.1,
      hZ2.down.2.2.1, ?_, hZ2.down.2.2.2.2.1, hZ2.down.2.2.2.2.2⟩⟩
    · rw [Tactic.rf_get_x9]
    · rw [Tactic.rf_get_x19]
    · rw [Tactic.rf_get_x8]; exact h8
    · rw [Tactic.rf_get_x22]; exact h22
    · rw [Tactic.rf_get_x21, toNat_add_ofNat (by omega), h21]; omega
    · rw [Tactic.rf_get_x20]; exact h20
    · rw [Tactic.rf_get_x24, toNat_add_ofNat (by omega), h24]; omega
    · rw [Tactic.rf_get_x27]; exact h27
    · rw [Tactic.rf_get_x18]; exact hZ2.down.2.2.2.1
  · refine hok _ _ ⟨⟨⟨rfl, ?_, ?_⟩, h60', ?_, ?_, htZ, hZL, hZn, hZf, h50', hBo', P3.1⟩, P3.2.1, P3.2.2, hN3,
      hZ2.down.2.1, hZ2.down.2.2.1, ?_, hZ2.down.2.2.2.2.1⟩
    · rw [Tactic.rf_get_x9]
    · rw [Tactic.rf_get_x19]
    · rw [Tactic.rf_get_x22]; exact h22
    · rw [Tactic.rf_get_x27]; exact h27
    · rw [Tactic.rf_get_x18]; exact hZ2.down.2.2.2.1

/-! ### The pass's middle -/

/-- **A pass's middle** (instructions 349 to 426) from `S349XP`: `MidOkP` with the table's opcode in `x25`. -/
def MidOkXP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word)
    (rest : List Frame) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat) : Prop :=
  (∀ B c R M, S427P env ret top regs m W RP n Z t B c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 854, ret, top⟩ :: rest, R, M⟩) →
    ∀ R M, S349XP env ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 698, ret, top⟩ :: rest, R, M⟩

/-- **A pass's middle with no abort**: the constraints and their `dot` (`tb_okP`), the forms' values' buffer
    (`tc_okP`), the forms' loop (`l7P`) and the buffer reloaded (`x426_okP`). -/
theorem mid_okP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needD needA needR needF : Nat} (hnC : 336 + needC ≤ need)
    (hnD : 336 + needD ≤ need) (hnA : 336 + needA ≤ need) (hnR : 336 + needR ≤ need) (hnF : 336 + needF ≤ need)
    (hcs : CsW env p L.constraints.idx needC)
    (hdot : DtW env p L.dot.idx needD) (hal : AlW env p L.alloc.idx needA) (hres : RsW env p L.reserve.idx needR)
    (hfv : FvW env p L.evaluate.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z : Nat} :
    ∀ t, MidOkXP env p i Q ret top rest regs m W RP n Z t := fun _ hk =>
  tb_okP env p i L hp hL hnC hnD hcs hdot hstk h16 hW hC hCB hx2
    (tc_okP env p i L hp hL hnA hnR hal hres hstk h16 hW hC hCB hx2
      (fun _ B c R M h => l7P env p i L hp hL hnF hfv hstk h16 hW hC hCB hx2
        (x426_okP env p i L hp hstk (by omega) h16 hW (hk B c)) (c - 0) R M ⟨0, rfl, h⟩)
      fun B R M h => hk B 0 R M h)


end Rv64mc.Proof.Bus.TableSumcheckB.BF

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.BF.mid_okP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.BF.mid_okP

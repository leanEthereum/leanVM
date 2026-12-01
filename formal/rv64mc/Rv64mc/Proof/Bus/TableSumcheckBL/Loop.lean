/-
  Rv64mc.Proof.Bus.TableSumcheckBL.Loop

  `table_sumcheck`'s terminal loop and its surroundings with the rows' shape (`TableSumcheckBL`): `TableSumcheckB`'s
  `te_okB`, `l6B`, `z630_okB`, `z481_okB` and `z312_okB` with the terminal check `SFL` in place of `SFB`. The loop's
  head `L6B` already carries the rows' values (`RowsX`) and their count; a pass's end keeps them across `dot` and
  `E::mul` (`rowsX_keep`) also on its way out to the terminal check, and `checked()`'s two exits store nothing.

  ## Main results

  * `te_okL`, `l6L`, `z630_okL`, `z481_okL`, `z312_okL`
-/

import Rv64mc.Proof.Bus.TableSumcheckBL.Ret

namespace Rv64mc.Proof.Bus.TableSumcheckB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Bus.TableSumcheckT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **A pass's end with the rows' values** (instructions 427 to 449): `te_okB`, the rows' values kept to the
    terminal check. -/
theorem te_okL (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needD needM : Nat} (hnD : 336 + needD ≤ need) (hnM : 336 + needM ≤ need)
    (hdot : DtW env p L.dot.idx needD) (hmul : MuW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z t : Nat} {B : Word} {c : Nat}
    (hnext : ∀ R M, L6B env ret top regs m W RP n Z (t + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 660, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, SFL env ret top regs m RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S427B env ret top regs m W RP n Z t B c R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 854, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, h22, h27, htZ, hZL, hZn, hZf, h50, hBo, hP⟩, hTX, hRX, hnm, hZ, h18, hcF⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs0 := hP.1.1.2.2.1
  have hnM := hP.1.1.1.2.1
  have h10 : M.getMem (top + 18446744073709551296#64) = regs .x29 := hP.2.1.2.2.2.2.2.1
  have h18' : M.getMem (top + 18446744073709551304#64) = regs .x30 := hP.2.1.2.2.2.2.2.2.1
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  have hc' : (regs .x30).toNat = c := hcF.symm
  have hX := PLift.up (And.intro hP (And.intro hTX hRX))
  clear hP hTX hRX
  rv_introT hR
  rv_symT hp stop [660, 914] with [hL, hlim] using [hdot, hmul]
  · rw [h18', hc']
    rcases hBo with ⟨h0, hB8⟩ | ⟨-, -, -, -, hB3⟩
    · left; rw [hB8, h0]; have := hW.next_ge; simp only [BitVec.toNat_ofNat]; omega
    · left; omega
  · rw [h18', hc']
    rcases hBo with ⟨h0, hB8⟩ | ⟨hBw, -, -, -, -⟩
    · rw [hB8, h0]; decide
    · exact hBw.lt
  · rw [h18', h10, hc']
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · exact .inl h0
    · obtain ⟨hFw, hFa⟩ := hC.fp.2.resolve_left (by omega)
      rw [hc'] at hFw
      rcases hBo with ⟨h0, -⟩ | ⟨hBw, hBa, -⟩
      · omega
      · exact .inr ⟨hFw, hFa, hBw, hBa⟩
  all_goals
    obtain ⟨hP, hTX, hRX⟩ := hX.down
    obtain ⟨P1, -⟩ := pm_call (ret := ret) (W := W) (RP := RP) (n := n) hC hP hlim hret1_14 hret1_17 hret1_15
      (fun _ h => h.elim) (fun a h _ => keep1_1 a h) hx2
    obtain ⟨P2, -⟩ := pm_call (ret := ret) (W := W) (RP := RP) (n := n) hC P1 hlim hret2_14 hret2_19 hret2_15
      (fun _ h => h.elim) (fun a h _ => keep2_1 a h) hx2
    have htr := hC.hT
    have htl := (hC.lts (by omega)).2.1
    have hG : Ground m2 (tr m top) false := by
      show MachineState.getMem m2 _ = 0#64
      rw [keep2_1 _ (Tactic.le_of_toNat (by rw [hsp]; omega)), keep1_1 _ (Tactic.le_of_toNat (by rw [hsp]; omega))]
      exact hTX.1
    have hRX2 := rowsX_keep (rowsX_keep hRX hP.2.2.2.1 hret1_14.1 fun b hb => keep1_2 b (.inl hb)) P1.2.2.2.1
      hret2_14.1 fun b hb => keep2_2 b (.inl hb)
  · have ht1 : t + 1 < Z := by
      refine Nat.lt_of_le_of_ne (by omega) fun h => hc (BitVec.eq_of_toNat_eq ?_)
      rw [toNat_add_ofNat (by omega), h22, h50]; omega
    have hs : (t + 1) * pT (nF regs) = t * pT (nF regs) + pT (nF regs) := Nat.succ_mul _ _
    refine hnext _ _ ⟨⟨⟨rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_, ht1, hZL, hZn, hZf, P2⟩, ⟨hG, ?_⟩, hRX2, hnm, hZ, ?_⟩
    · rw [Tactic.rf_get_x8]
    · rw [Tactic.rf_get_x11]; exact hP.2.1.2.1
    · rw [Tactic.rf_get_x12]; exact hP.2.1.1
    · rw [Tactic.rf_get_x26]
    · rw [Tactic.rf_get_x22, toNat_add_ofNat (by omega), h22]
    · rw [Tactic.rf_get_x27]; exact h50
    · have := hTX.2; omega
    · rw [Tactic.rf_get_x20]; exact h18
  · exact hfin _ _ ⟨⟨⟨rfl, P2.1, P2.2.1.2.2.2.2.2.2.2.1, P2.2.2.1, P2.2.2.2.1⟩, hG⟩, hRX2, hnm⟩

/-- **The terminal loop with the rows' values**: `l6B` over `te_okL`. -/
theorem l6L (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needD needM : Nat} (hnC : 336 + needC ≤ need) (hnD : 336 + needD ≤ need)
    (hnM : 336 + needM ≤ need) (hnc : NcW env p L.nConstraints.idx needC) (hdot : DtW env p L.dot.idx needD)
    (hmul : MuW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {W RP : Word} {n : Nat}
    (hmid : ∀ t, MidOk env p i Q ret top rest regs m W RP n (zN regs) t)
    (hfin : ∀ R M, SFL env ret top regs m RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩) :
    ∀ k R M, (∃ t, k = zN regs - t ∧ L6B env ret top regs m W RP n (zN regs) t R M) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 660, ret, top⟩ :: rest, R, M⟩ := by
  refine Total.loop (I := rvIsa) (fun k R M => ∃ t, k = zN regs - t ∧ L6B env ret top regs m W RP n (zN regs) t R M)
    fun k R M ⟨t, hk, hI⟩ ih => ?_
  have htZ := hI.1.2.2.2.1
  have hnext : ∀ R M, L6B env ret top regs m W RP n (zN regs) (t + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 660, ret, top⟩ :: rest, R, M⟩ :=
    fun R' M' h' => ih (k - 1) _ _ (by omega) ⟨t + 1, by omega, h'⟩
  exact ta_okB env p i L hp hL hnC hnc hstk h16 hW hC hCB hx2
    (hmid t fun B c => te_okL env p i L hp hL hnD hnM hdot hmul hstk h16 hW hC hx2 (B := B) (c := c) hnext hfin) R M
    hI

set_option rv_sym.heap true in
/-- **`transcript.checked()` with the rows' values** (instructions 315 to 329): `z630_okB`, whose two exits to the
    terminal check and `Ok(rows)` store nothing, so the rows' values hold there. -/
theorem z630_okL (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    {P N W RP : Word} {n : Nat}
    (hloop : ∀ R M, L6B env ret top regs m W RP n (zN regs) 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 660, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, SFL env ret top regs m RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, SFL env ret top regs m RP n R M ∧ R .x13 = regs .x10 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 928, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S315B env ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hZL, hZn, hZf, h12, hB, hF, hRH, hRo, hWt⟩, hTX, hRX, hnm, hZ⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hTw : InWin env (m.getMem (top + 24#64)) Layouts.Transcript.byteSize := hC.tT.2.1
  have h38 : M.getMem (top + 18446744073709551336#64) = regs .x10 := hF.2.2.2.2.1
  have hc8 : M.getMem (top + 18446744073709551480#64) = regs .x12 := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have htop := (hC.lts (by omega)).2.2
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWt (And.intro hRH (And.intro hRo
    (And.intro hTX hRX))))))
  clear hB hF hWt hRH hRo hTX hRX
  rv_introT hR
  rv_symT hp stop [660, 914, 928] with [hlim]
  all_goals obtain ⟨hB, hF, hWt, hRH, hRo, hTX, hRX⟩ := hX.down
  all_goals try (refine hok _ _ ⟨⟨⟨⟨?_, hB, h38, hRH, hRo⟩, hTX.1⟩, hRX, hnm⟩, ?_⟩ <;> rfl)
  all_goals try (refine hfin _ _ ⟨⟨⟨?_, hB, h38, hRH, hRo⟩, hTX.1⟩, hRX, hnm⟩; rfl)
  all_goals
    first | rw [BitVec.lt_def, hc8] at hc_2 | rw [BitVec.le_def, hc8] at hc_2
    try rw [hc8] at hc
    have hnz : ((R .x27).toNat ≠ 0 ∧ (R .x27).toNat < (regs .x12).toNat) ∨
        ((regs .x12).toNat ≠ 0 ∧ (regs .x12).toNat ≤ (R .x27).toNat) := by
      first
        | exact .inl ⟨fun h => hc (BitVec.eq_of_toNat_eq h), hc_2⟩
        | exact .inr ⟨fun h => hc (BitVec.eq_of_toNat_eq h), hc_2⟩
    have h12' : R .x12 = regs .x11 := h12.resolve_left (by omega)
    replace hZ : (R .x27).toNat = zN regs := hZ.resolve_right (by omega)
    have hRP : M.getMem (top + 18446744073709551496#64) = RP := hRH.2.1
    have hW' : M.getMem (top + 18446744073709551472#64) = W := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have e392 : (top + 18446744073709551392#64).toNat = top.toNat - 224 := by tn
    obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709551392#64)
      (v := M.getMem (top + 18446744073709551472#64)) hC hB hlim (by tn) (by tn)
    have hk : ∀ b : Word, b.toNat < (env.next M).toNat →
        (M.setMem (top + 18446744073709551392#64) (M.getMem (top + 18446744073709551472#64))).getMem b =
          M.getMem b := fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
        have := hB.1.1.2.1; have := env.layout; omega))
    have hTC : Runtime.SavedT.Saved top tcCs (tcVs regs W)
        (M.setMem (top + 18446744073709551392#64) (M.getMem (top + 18446744073709551472#64))) := by
      obtain ⟨f70, f58, f78, f48, f38, f30, f18, f10, f28, f20, -⟩ := hF
      refine ⟨(MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e392]; tn))).trans f48,
        MachineState.getMem_setMem_eq.trans hW',
        (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e392]; tn))).trans f30,
        (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e392]; tn))).trans f28,
        (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e392]; tn))).trans f20,
        (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e392]; tn))).trans f10,
        (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e392]; tn))).trans f18,
        (MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e392]; tn))).trans f38, trivial⟩
    have hRH' := Saved.store (c := 18446744073709551392#64) (v := M.getMem (top + 18446744073709551472#64)) hRH
      (by decide)
    have hnT : n ≤ nT regs := by rw [hnm]; exact Nat.min_le_left _ _
    refine hloop _ _ ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, b1, hTC, hRH', hRo.keep (by rw [n1]) hk,
      hWt.mono (by rw [n1])⟩, ⟨gr_slot hC (by omega) hTX.1, ?_⟩, rowsX_keep hRX hRo (by rw [n1]) hk, hnm, rfl,
      ?_⟩
    · rfl
    · rw [Tactic.rf_get_x8, hRP]
    · rw [Tactic.rf_get_x11, hW']
    · rw [Tactic.rf_get_x12, h12']
    · rfl
    · rfl
    rotate_right 2
    · rw [n1]; exact hTX.2.trans (Nat.add_le_add_left (tx_l6 hnT) _)
    · rw [Tactic.rf_get_x20]; rfl
    all_goals try rw [Tactic.rf_get_x27]
    all_goals try rw [hc8]
    all_goals simp only [zN, nT, nH, nB] at hZ hnm ⊢
    all_goals omega

/-- **From the rows (instruction 481) to the return with the rows' shape**: `z481_okB` over the `L` parts. -/
theorem z481_okL (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needD needM : Nat} (hnC : 336 + needC ≤ need) (hnD : 336 + needD ≤ need)
    (hnM : 336 + needM ≤ need) (hnc : NcW env p L.nConstraints.idx needC) (hdot : DtW env p L.dot.idx needD)
    (hmul : MuW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {P N W RP : Word} {n : Nat}
    (hk : ∀ r' m', HoldsT.post env (PostKL env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hmid : ∀ t, MidOk env p i Q ret top rest regs m W RP n (zN regs) t) :
    ∀ R M, S481B env ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩ := by
  have hn : 336 ≤ need := by omega
  have hfin := fin_okL env p i L hp hk hstk hn h16 hW hC hx2 (RP := RP) (n := n)
  exact z481_toB env p i L hp hstk hn h16 hW hC hx2 (z630_okL env p i L hp hstk hn h16 hW hC
    (fun R M h => l6L env p i L hp hL hnC hnD hnM hnc hdot hmul hstk h16 hW hC hCB hx2 hmid hfin _ R M ⟨0, rfl, h⟩)
    hfin (ok928_okL env p i L hp hk hstk hn h16 hW hC hx2))

/-- **From no rows (instruction 312) to the return with the rows' shape**: `z312_okB` over the `L` parts. -/
theorem z312_okL (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needD needM : Nat} (hnC : 336 + needC ≤ need) (hnD : 336 + needD ≤ need)
    (hnM : 336 + needM ≤ need) (hnc : NcW env p L.nConstraints.idx needC) (hdot : DtW env p L.dot.idx needD)
    (hmul : MuW env p L.mul.idx needM)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {P N W RP : Word} {n : Nat}
    (hk : ∀ r' m', HoldsT.post env (PostKL env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hmid : ∀ t, MidOk env p i Q ret top rest regs m W RP n (zN regs) t) :
    ∀ R M, S312B env ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 624, ret, top⟩ :: rest, R, M⟩ := by
  have hn : 336 ≤ need := by omega
  have hfin := fin_okL env p i L hp hk hstk hn h16 hW hC hx2 (RP := RP) (n := n)
  exact z312_toB env p i L hp hstk hn h16 hW hC hx2 (z630_okL env p i L hp hstk hn h16 hW hC
    (fun R M h => l6L env p i L hp hL hnC hnD hnM hnc hdot hmul hstk h16 hW hC hCB hx2 hmid hfin _ R M ⟨0, rfl, h⟩)
    hfin (ok928_okL env p i L hp hk hstk hn h16 hW hC hx2))

end Rv64mc.Proof.Bus.TableSumcheckB

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.te_okL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.te_okL

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.z630_okL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.z630_okL

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.z481_okL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.z481_okL

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.z312_okL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.z312_okL

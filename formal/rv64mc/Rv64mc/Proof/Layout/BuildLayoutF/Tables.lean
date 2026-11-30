/-
  Rv64mc.Proof.Layout.BuildLayoutF.Tables

  `build_layout` (function 45) from `tables`' call (label 179) to the outer loop's head (label 212, `OIF 0`) or, with
  no rows, past it (label 315, `MSF`), with the values (`BuildLayoutT.tb_ok`): `log_bytecode` stored at `sp + 0x20`,
  `tables()` by its functional contract (`TablesT.SpecF`: the Model's six tables, `TVF`, frozen at its return), the
  heights kept across it, the three empty vectors holding the Model's blocks of no table (`bpOf_zero`).

  ## Main results

  * `v3f_nil`, `busBlocks_nil`, `tbOkF`
-/

import Rv64mc.Proof.Layout.BuildLayoutF.HeightsLoop

namespace Rv64mc.Proof.Layout.BuildLayoutF

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Model
open Rv64mc.Proof.Layout.BuildLayoutT
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Spec.Layout (UsizesAt)
open Rv64mc.Spec.Transcript (HeapKept keepWords)
open LeanVM.Protocol.Verifier (BusBlock)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **Three empty vectors** hold no blocks. -/
theorem v3f_nil {N : Nat} {M : MachineState} {P Q C : Word} (hp : vecLen M P = 0#64) (hq : vecLen M Q = 0#64)
    (hc : vecLen M C = 0#64) : V3F env N M P Q C (([] : List BusBlock), ([] : List BusBlock), ([] : List BusBlock)) :=
  ⟨⟨by rw [hp]; rfl, fun j hj => absurd hj (by simp)⟩, ⟨by rw [hq]; rfl, fun j hj => absurd hj (by simp)⟩,
    ⟨by rw [hc]; rfl, fun j hj => absurd hj (by simp)⟩⟩

/-- No heights, no blocks. -/
theorem busBlocks_nil (rows : List Word) : busBlocksRust tablesRust [] rows = ([], [], []) := by
  simp [busBlocksRust]

set_option rv_sym.heap true in
/-- **From `tables`' call** (pc 358) to the outer loop's head (pc 424, `OIF 0`) or, with no rows, past the loop
    (pc 630, `MSF`), with the values (`BuildLayoutT.tb_ok`). -/
theorem tbOkF {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needT : Nat} (hnT : 544 + needT ≤ need) (htab : TablesT.SpecF env p L.tables.idx needT)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {bc : BytecodeRust} {rows : List Word} (hg : Guard bc.len (regs .x12) rows)
    (hrl : regs .x14 = BitVec.ofNat 64 rows.length) (hrn : rows.length < 2 ^ 64)
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (h424 : ∀ R M, OIF env top ret regs m bc rows 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩)
    (h630 : ∀ R M, MSF env top ret regs m bc rows R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TSF env top ret regs m bc rows R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 358, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨r2, r20, r8, -, hM, hF, hB, h18, h18c, hc63⟩, r9, hHV⟩
  have hlim : env.stackLimit.toNat + 544 ≤ top.toNat := by omega
  have htl := hW.top_le
  have hsp : (top + 18446744073709551072#64).toNat = top.toNat - 544 := top_sub rfl (by omega)
  have hM0 : Mem env ret top regs m ((M.setMem (top + 18446744073709551104#64) (R .x9)).setMem
      (top + 18446744073709551072#64) (M.getMem (top + 18446744073709551400#64))) := by bmf; exact hM
  have hF0 : FV top regs ((M.setMem (top + 18446744073709551104#64) (R .x9)).setMem
      (top + 18446744073709551072#64) (M.getMem (top + 18446744073709551400#64))) := by
    obtain ⟨f1, f2, f3⟩ := hF; exact ⟨by rdf; exact f1, by rdf; exact f2, by rdf; exact f3⟩
  have hc0 : ((M.setMem (top + 18446744073709551104#64) (R .x9)).setMem (top + 18446744073709551072#64)
      (M.getMem (top + 18446744073709551400#64))).getMem (top + 18446744073709551072#64) =
      M.getMem (top + 18446744073709551400#64) := by rdf
  have hlb0 : ((M.setMem (top + 18446744073709551104#64) (R .x9)).setMem (top + 18446744073709551072#64)
      (M.getMem (top + 18446744073709551400#64))).getMem (top + 18446744073709551104#64) =
      BitVec.ofNat 64 (lbOf bc.len) := by rdf; exact r9
  have hn0 := hM.next_le
  have hHF : HF env regs (M.getMem (top + 18446744073709551400#64)) (R .x19) (R .x18) M := ⟨hB, h18, h18c, hc63⟩
  have hn14 : (regs .x14).toNat = rows.length := by rw [hrl, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hrn
  have hhl : (R .x18).toNat = (hsOf rows).length := by rw [hsOf_length, h18, hn14]
  have hbufH : (R .x18).toNat = 0 ∨ (R .x19).toNat + 8 * (R .x18).toNat ≤ (env.next M).toNat := by
    rcases hB with h0 | ⟨-, h2, -⟩
    · left; omega
    · right; unfold Env.Live at h2; nlinarith
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  clear hB hF
  replace hM := fun _ : True => hM
  replace hM0 := fun _ : True => hM0
  replace hF0 := fun _ : True => hF0
  replace hHF := fun _ : True => hHF
  replace hHV := fun _ : True => hHV
  replace hlb0 := fun _ : True => hlb0
  rv_introT r2
  rv_symT hp stop [424, 630] with [hL, hnT] using [htab]
  all_goals
    have e16 : MachineState.getMem m1 (top + 18446744073709551152#64) = 6#64 := by
      rw [← hret1_23, vecLen_eq, BitVec.add_assoc]; rfl
  all_goals try
    (exfalso; have := BitVec.lt_def.1 hc_1; rw [e16] at this
     have : (6#64 : Word).toNat = 6 := rfl
     omega)
  all_goals
    have hout : ∀ a, top.toNat - 544 ≤ a.toNat → ¬ InRange (top + 18446744073709551136#64) 24 a → _ := fun a h1 h2 =>
      keep1_1 a (Tactic.le_of_toNat (by omega)) (by unfold SretVecOut; rw [up1, Tactic.rf_get_x10]; exact h2)
    have ea : (top + 18446744073709551136#64).toNat = top.toNat - 480 := top_sub rfl (by omega)
    obtain ⟨hM1, -⟩ := (hM0 trivial).call_at (K := 104) (F := 544) Runtime.SavedT.slots_le (by omega) hlim hsp
      hret1_14 (fun a ha => by
        unfold SretVecOut InRange at ha; rw [up1, Tactic.rf_get_x10] at ha
        simp only [Layouts.Vec.byteSize] at ha; omega)
      (fun a ha ho => keep1_1 a ha ho) hret1_27 hret1_15
    have fk : ∀ c : Word, 18446744073709551072 ≤ c.toNat → c.toNat < 18446744073709551136 →
        MachineState.getMem m1 (top + c) = ((M.setMem (top + 18446744073709551104#64) (R .x9)).setMem
          (top + 18446744073709551072#64) (M.getMem (top + 18446744073709551400#64))).getMem (top + c) :=
      fun c h1 h2 => by
        have := c.isLt
        have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by rw [BitVec.toNat_add]; omega
        exact hout _ (by omega) (by unfold InRange; omega)
    obtain ⟨f1, f2, f3⟩ := hF0 trivial
    have hF1 : FV top regs m1 := ⟨by rw [fk _ (by decide) (by decide)]; exact f1,
      by rw [fk _ (by decide) (by decide)]; exact f2, by rw [fk _ (by decide) (by decide)]; exact f3⟩
    have h01 : MachineState.getMem m1 (top + 18446744073709551072#64) = M.getMem (top + 18446744073709551400#64) := by
      rw [fk _ (by decide) (by decide)]; exact hc0
    have hlb1 : MachineState.getMem m1 (top + 18446744073709551104#64) = BitVec.ofNat 64 (lbOf bc.len) := by
      rw [fk _ (by decide) (by decide)]; exact hlb0 trivial
    have hnx1 : (env.next M).toNat ≤ (env.next m1).toNat := by
      have := hret1_14.1; simp (disch := decide) only [next_slot hlim] at this; exact this
    have hlay := env.layout
    have e20 : (top + 18446744073709551104#64).toNat = top.toNat - 512 := top_sub rfl (by omega)
    have hkb : Kb (env.next M).toNat M m1 := fun x hx => by
      rw [hret1_14.getMem_below_next (by simp (disch := decide) only [next_slot hlim]; exact hnM)
        (by simp (disch := decide) only [next_slot hlim]; exact hx)
        (by unfold SretVecOut InRange; rw [up1, Tactic.rf_get_x10]; omega), get_ne (by omega), get_ne (by omega)]
    obtain ⟨hb1, hb2, hb3, hb4⟩ := hHF trivial
    have hH1 : HF env regs (M.getMem (top + 18446744073709551400#64)) (R .x19) (R .x18) m1 :=
      ⟨hb1.mono hnx1, hb2, hb3, hb4⟩
    have hHV1 : HV m1 (R .x19) rows := by
      obtain ⟨hv1, hv2⟩ := hHV trivial
      refine ⟨hv1, fun k hk => ?_⟩
      rw [hkb _ ?_]; exact hv2 k hk
      simp only [List.length_map] at hk
      rw [toNat_add_ofNat (by simp only [List.length_map] at hv1; omega)]
      rcases hbufH with h | h <;> omega
    have hbuf : 268435456 ≤ (vecPtr m1 (top + 18446744073709551136#64)).toNat ∧
        (vecPtr m1 (top + 18446744073709551136#64)).toNat + 480 ≤ (env.next m1).toNat ∧
        (vecPtr m1 (top + 18446744073709551136#64)).toNat % 8 = 0 := by
      rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, ← vecCap_eq, ← vecPtr_eq, hret1_22] at hret1_19
      rcases hret1_19 with h | ⟨g1, g2, g3⟩
      · exact absurd h (by decide)
      · unfold Env.Live at g2
        exact ⟨g1, by simpa using g2, g3⟩
    have hSF := sf_of (hl := R .x18) hlim htl h16 hM1 hF1 h01 hret1_22 hret1_23 hbuf hret1_25 hH1
    have hTV : TVF env m1 (vecPtr m1 (top + 18446744073709551136#64)) := fun j hj => hret1_26 j hj
    have hXF : ∀ (X : MachineState) bp, X.getMem (top + 18446744073709551104#64) = BitVec.ofNat 64 (lbOf bc.len) →
        V3F env (env.next m1).toNat X (hP top) (hQ top) (hC top) bp →
        XF env top regs bc rows m1 (vecPtr m1 (top + 18446744073709551136#64)) (R .x19) (R .x18) X bp :=
      fun X bp h20 hv => ⟨hg, hhl, hHV1, by rcases hbufH with h | h <;> [left; right] <;> omega, hTV, h20, hv⟩
  · have hnil : hsOf rows = [] := by
      rw [← List.length_eq_zero_iff, ← hhl, hc]; rfl
    exact h630 _ _ ⟨m1, _, _, _, _, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x19], hSF,
      hXF _ _ (by rdf; exact hlb1) (by
        rw [hnil, busBlocks_nil]
        exact v3f_nil (by rw [vecLen_eq]; rdf) (by rw [vecLen_eq]; rdf) (by rw [vecLen_eq]; rdf))⟩
  · refine h424 _ _ ⟨m1, _, _, _, _, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x27],
      by rw [Tactic.rf_get_x21], by rw [Tactic.rf_get_x19], by rw [Tactic.rf_get_x20, r20], ?_, hSF, hn0.trans hnx1,
      hXF _ _ (by rdf; exact hlb1) (by
        rw [bpOf_zero]
        exact v3f_nil (by rw [vecLen_eq]; rdf) (by rw [vecLen_eq]; rdf) (by rw [vecLen_eq]; rdf))⟩
    exact Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq h)
  · have hnil : hsOf rows = [] := by
      rw [← List.length_eq_zero_iff, hsOf_length, ← hn14, ← r8, hc]; rfl
    exact h630 _ _ ⟨m1, _, _, _, _, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x19], hSF,
      hXF _ _ (by rdf; exact hlb1) (by
        rw [hnil, busBlocks_nil]
        exact v3f_nil (by rw [vecLen_eq]; rdf) (by rw [vecLen_eq]; rdf) (by rw [vecLen_eq]; rdf))⟩
  · have g2 := BitVec.le_def.1 hc_2
    have g0 : (R .x8).toNat ≠ 0 := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [r8] at g2 g0
    refine h424 _ _ ⟨m1, _, _, _, _, by rw [Tactic.rf_get_x2], by rw [Tactic.rf_get_x27], ?_,
      by rw [Tactic.rf_get_x19], by rw [Tactic.rf_get_x20, r20], ?_, hSF, hn0.trans hnx1,
      hXF _ _ (by rdf; exact hlb1) (by
        rw [bpOf_zero]
        exact v3f_nil (by rw [vecLen_eq]; rdf) (by rw [vecLen_eq]; rdf) (by rw [vecLen_eq]; rdf))⟩
    · rw [Tactic.rf_get_x21]; apply BitVec.eq_of_toNat_eq; rw [r8]; omega
    · show 0 < (R .x18).toNat; omega

end Rv64mc.Proof.Layout.BuildLayoutF

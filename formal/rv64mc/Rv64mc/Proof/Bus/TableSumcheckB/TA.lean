/-
  Rv64mc.Proof.Bus.TableSumcheckB.TA

  The terminal loop of `table_sumcheck` with no abort, the start of a pass (instructions 330 to 348,
  `TableSumcheckT.TA`'s `ta_ok`): `n_constraints` of the table's opcode, below six (`Shape.op`, read from the entry's
  memory by `keep_low`), and the constraint powers' range `[x20, x20 + nc)` within their length, so that
  `slice_index_fail` is not reached: the cursor is the first `t` tables' `n_constraints` in sum (`L6B`), and the first
  `t + 1` of them sum to at most the zipped tables' sum, at most the length (`Shape.nc`, `ncSum_mono`).

  ## Main results

  * `add_toNat`, `ta_okB`
-/

import Rv64mc.Proof.Bus.TableSumcheckB.TF

namespace Rv64mc.Proof.Bus.TableSumcheckB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Bus.TableSumcheckT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A sum the code checks for wrapping does not wrap. -/
theorem add_toNat {k : Nat} {x : Word} (h : k + x.toNat < 2 ^ 64) :
    (BitVec.ofNat 64 k + x).toNat = k + x.toNat := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt h]

-- One executor run over the pass's start, with the facts refuting `slice_index_fail` carried through it.
set_option maxHeartbeats 360000 in
set_option rv_sym.heap true in
/-- **A pass's start with no abort** (instructions 330 to 348): the spills, the weight, the kind, `n_constraints`,
    the range check refuted. -/
theorem ta_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 336 + needC ≤ need)
    (hnc : NcW env p L.nConstraints.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z t : Nat}
    (hok : ∀ R M, S349B env ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 698, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, L6B env ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 660, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, hTX, hRX, hnm, hZ, h20⟩
  have hP := pm_of hI
  obtain ⟨hR, h22, h27, htZ, hZL, hZn, hZf, -⟩ := hI
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  obtain ⟨hB, -, -, -, hWt⟩ := id hP
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  clear hB
  obtain h0 | ⟨hTw, hTa⟩ := hC.tab
  · have := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_ofNat] at this
    omega
  have hlT := hTw.lt
  obtain h0 | ⟨hWw, hWa, -, -⟩ := hWt
  · omega
  have hlW := hWw.lt
  have hX := PLift.up (And.intro hP (And.intro hTX (And.intro hRX hZ)))
  clear hP hTX hRX
  obtain ⟨hB, ⟨-, -, h30, -⟩, -, -, -⟩ := id hX.down.1
  have htH : t < nH regs := by rw [hZ] at htZ; simp only [zN] at htZ; omega
  have htT : t < nT regs := by rw [hZ] at htZ; simp only [zN] at htZ; omega
  have hlow : (regs .x11).toNat + 80 * (regs .x12).toNat ≤ (env.next m).toNat :=
    hCB.shape.tabLow.resolve_left (by omega)
  have hs4 : (R .x22 <<< 4).toNat = 16 * t := by rw [shl_toNat (by omega), h22]; rfl
  have hs6 : (R .x22 <<< 6).toNat = 64 * t := by rw [shl_toNat (by omega), h22]; rfl
  have e3 : (regs .x11 + (R .x22 <<< 6 + R .x22 <<< 4) + 72#64).toNat = (regs .x11).toNat + (80 * t + 72) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hs4, hs6, BitVec.toNat_ofNat]; omega
  have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
  have e408 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := by tn
  have e416 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := by tn
  have hop : M.getMem (regs .x11 + (R .x22 <<< 6 + R .x22 <<< 4) + 72#64) =
      m.getMem (regs .x11 + BitVec.ofNat 64 (80 * t + 72)) := by
    rw [keep_low hC hx2 hB (by omega) (by omega) (by rw [e3]; omega)]
    exact congrArg (MachineState.getMem m) (BitVec.eq_of_toNat_eq (by rw [e3, toNat_add_ofNat (by omega)]))
  have hsum := (ncSum_mono (regs := regs) (m := m) (by omega : t + 1 ≤ zN regs)).trans hCB.shape.nc
  rw [ncSum] at hsum
  simp only [ncOf, opN] at hsum
  have h28 := (regs .x28).isLt
  have hY := PLift.up (And.intro hop hsum)
  clear hop hsum hB hlow htT hs6
  rv_introT hR
  rv_symT hp stop [698, 994] with [hL, hlim] using [hnc]
  all_goals obtain ⟨hop, hsum⟩ := hY.down
  rotate_right 4
  · rw [hop]; exact hCB.shape.op t htH
  · exfalso
    rw [hop, BitVec.lt_def, add_toNat (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc
    omega
  · exfalso
    rw [hop, h30, BitVec.lt_def, add_toNat (by omega)] at hc
    omega
  · obtain ⟨hP, hTX, hRX, -⟩ := hX.down
    have hRo := hP.2.2.2.1
    obtain ⟨P1, n1⟩ := pm_slot (c := 18446744073709551408#64) (v := R .x13) hC hP hlim (by decide) (by decide)
      (by tn) (by tn)
    obtain ⟨P2, n2⟩ := pm_slot (c := 18446744073709551416#64) (v := R .x14) hC P1 hlim (by decide) (by decide)
      (by tn) (by tn)
    obtain ⟨P3, n3⟩ := pm_slot (c := 18446744073709551400#64) (v := ((M.setMem (top + 18446744073709551408#64)
      (R .x13)).setMem (top + 18446744073709551416#64) (R .x14)).getMem (W + R .x22 <<< 4)) hC P2 hlim
      (by decide) (by decide) (by tn) (by tn)
    obtain ⟨P4, -⟩ := pm_call hC P3 hlim hret1_14 hret1_18 hret1_15 (fun _ h => h.elim) (fun a h _ => keep1_1 a h)
      hx2
    have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
    have htr := hC.hT
    have htl := (hC.lts (by omega)).2.1
    have hG : Ground m1 (tr m top) false := by
      show MachineState.getMem m1 _ = 0#64
      rw [keep1_1 _ (Tactic.le_of_toNat (by rw [hsp]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
      exact hTX.1
    have hk : ∀ b : Word, b.toNat < (env.next M).toNat → MachineState.getMem m1 b = M.getMem b := fun b hb => by
      rw [keep1_2 b (.inl (by rw [n3, n2, n1]; exact hb)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
    have hn1 : (env.next M).toNat ≤ (env.next m1).toNat := by
      have := hret1_14.1; rw [n3, n2, n1] at this; exact this
    have e := nowrap hc_1
    rw [BitVec.le_def, h30] at hc
    refine hok _ _ ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, htZ, hZL, hZn, hZf, P4⟩, ⟨hG, ?_⟩,
      rowsX_keep hRX hRo hn1 hk, hnm, hZ, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · rw [Tactic.rf_get_x26]
    · rw [Tactic.rf_get_x22]; exact h22
    · rw [Tactic.rf_get_x24, shl_toNat (by omega), h22]; rfl
    · rw [Tactic.rf_get_x27]; exact h27
    · rw [Tactic.rf_get_x20, Tactic.rf_get_x21, Tactic.rf_get_x18, e]; omega
    · rw [Tactic.rf_get_x18]; exact hc
    · have := hTX.2; omega
    · rw [Tactic.rf_get_x20]; exact h20
    · rw [Tactic.rf_get_x21, hop, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · rw [Tactic.rf_get_x25, hop]
  all_goals
    have e1 : (W + R .x22 <<< 4).toNat = W.toNat + 16 * t := by rw [BitVec.toNat_add, hs4]; omega
    have e2 : (W + R .x22 <<< 4 + 8#64).toNat = W.toNat + (16 * t + 8) := by
      rw [BitVec.toNat_add, e1, BitVec.toNat_ofNat]; omega
    first
      | exact inWin_at hWw hW e1 (by omega)
      | exact inWin_at hWw hW e2 (by omega)
      | (rw [e1]; have := hWa; omega)
      | (rw [e2]; have := hWa; omega)

end Rv64mc.Proof.Bus.TableSumcheckB

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.ta_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.ta_okB

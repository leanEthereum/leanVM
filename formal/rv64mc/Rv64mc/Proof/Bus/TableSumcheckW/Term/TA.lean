/-
  Rv64mc.Proof.Bus.TableSumcheckW.Term.TA

  `TableSumcheckT.TA` re-run with values: a terminal pass's start (instructions 330 to 348), from the loop's head
  with values (`L6F`) to the pass's middle (`S349F`). The accumulator is spilled to `sp + 0x80` and `sp + 0x88`, the
  weight `ws[t]` loaded (its first limb spilled to `sp + 0x78`, its second in `x23`), the table's opcode (`x25`) read
  from the entry's tables, `n_constraints` called (`x21`), and the constraint powers' range checked (aborting
  otherwise); the values `VF` kept across the spills and the call.

  ## Main results

  * `ta_okF`
-/

import Rv64mc.Proof.Bus.TableSumcheckW.Term.Base

namespace Rv64mc.Proof.Bus.TableSumcheckW.Term

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.TableSumcheckT (tr Ctx BaseM L6 S349 RowsOk PointOk PM pm_of pm_slot pm_call nowrap shl_toNat
  inWin_at)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Spec.Bus
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **A pass's start with values** (instructions 330 to 348). -/
theorem ta_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needS : Nat} (hnC : 336 + needC ≤ need) (hnS : 336 + needS ≤ need)
    (hnc : Layout.TableT.nConstraintsSpecT env p L.nConstraints.idx needC)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needS)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) (hA : PreA env a regs m) {W RP : Word} {n Z t : Nat}
    (hok : ∀ R M, S349F env a ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 698, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, L6F env a ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 660, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hI, ws, claim, tc, rs, acc, hchk, hG, hV, h20, h13, h14⟩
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
  have hX := PLift.up hP
  have hY := PLift.up (And.intro hchk (And.intro hG (And.intro hV h20)))
  have hR' := And.intro hR (And.intro h13 h14)
  have hA' := PLift.up hA
  clear hP hchk hG hV h20 hR h13 h14 hA
  rv_introT hR'
  rv_symT hp stop [698] with [hL, hlim] using [hnc, hsf]
  rotate_right
  · obtain ⟨hchk, hG, hV, h20⟩ := hY.down
    have hA := hA'.down
    have hP := hX.down
    have hB := hP.1
    have hlm := hB.1.1.1
    obtain ⟨hlT, -⟩ := preA_lens hA
    have hwl := sliceArgs_len hV.2.2.1
    have ht : t < ws.length := by omega
    have htT : t < a.tables.length := by omega
    have hs4 : (R .x22 <<< 4).toNat = 16 * t := by rw [shl_toNat (by omega), h22]; rfl
    have hs6 : (R .x22 <<< 6).toNat = 64 * t := by rw [shl_toNat (by omega), h22]; rfl
    have e1 : (W + R .x22 <<< 4).toNat = W.toNat + 16 * t := by rw [BitVec.toNat_add, hs4]; omega
    have e2 : (W + R .x22 <<< 4 + 8#64).toNat = W.toNat + (16 * t + 8) := by
      rw [BitVec.toNat_add, e1, BitVec.toNat_ofNat]; omega
    have e3 : (regs .x11 + (R .x22 <<< 6 + R .x22 <<< 4) + 72#64).toNat = (regs .x11).toNat + (80 * t + 72) := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hs4, hs6, BitVec.toNat_ofNat]; omega
    have hWn : W.toNat + 16 * (regs .x12).toNat ≤ (env.next M).toNat := by
      rcases hP.2.2.2.2 with h0 | ⟨-, -, -, h1⟩
      · omega
      · exact h1
    have hlv : (regs .x11).toNat + 80 * a.tables.length ≤ (env.next m).toNat := hA.1.1.2.1
    have e408 : (top + 18446744073709551408#64).toNat = top.toNat - 208 := by tn
    have e416 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := by tn
    have e400 : (top + 18446744073709551400#64).toNat = top.toNat - 216 := by tn
    -- the weight's limbs and the opcode
    obtain ⟨w0, w8⟩ := hV.2.2.1.2.2 t (by simpa using ht)
    simp only [Layouts.E.byteSize, Layouts.E.c0, Layouts.E.c1, List.getElem_map, BitVec.add_zero] at w0 w8
    have a0 : W + BitVec.ofNat 64 (16 * t) = W + R .x22 <<< 4 :=
      BitVec.eq_of_toNat_eq (by rw [e1, toNat_add_ofNat (by omega)])
    have a8 : W + BitVec.ofNat 64 (16 * t) + 8#64 = W + R .x22 <<< 4 + 8#64 := by rw [a0]
    rw [a0] at w0
    rw [a8] at w8
    have hTab := hA.1.1.1.2 t htT
    have hop := hTab.1
    have hopl := hTab.2.1
    have a72 : regs .x11 + BitVec.ofNat 64 (Layouts.Table.byteSize * t) + BitVec.ofNat 64 Layouts.Table.opcode =
        regs .x11 + (R .x22 <<< 6 + R .x22 <<< 4) + 72#64 := by
      apply BitVec.eq_of_toNat_eq
      simp only [Layouts.Table.byteSize, Layouts.Table.opcode]
      rw [e3, toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
      omega
    rw [a72, ← TableSumcheckT.keep_low hC hx2 hB (by omega) (by omega) (by rw [e3]; omega)] at hop
    have hop' : (((M.setMem (top + 18446744073709551408#64) (Model.limbs acc.1).1).setMem
        (top + 18446744073709551416#64) (Model.limbs acc.1).2).setMem (top + 18446744073709551400#64)
        (((M.setMem (top + 18446744073709551408#64) (Model.limbs acc.1).1).setMem (top + 18446744073709551416#64)
          (Model.limbs acc.1).2).getMem (W + R .x22 <<< 4))).getMem
        (regs .x11 + (R .x22 <<< 6 + R .x22 <<< 4) + 72#64) = BitVec.ofNat 64 (a.tables.getD t default).opcode := by
      rw [get3 (by rw [e3, e408]; omega) (by rw [e3, e416]; omega) (by rw [e3, e400]; omega), hop,
        List.getD_eq_getElem _ _ htT]
    obtain ⟨k1, n1⟩ := keepV_set (M := M) (a := top + 18446744073709551408#64) (v := (Model.limbs acc.1).1) hlim
      hnM (by omega) (by omega)
    obtain ⟨k2, n2⟩ := keepV_set (a := top + 18446744073709551416#64) (v := (Model.limbs acc.1).2) hlim
      (by rw [n1]; exact hnM) (by omega) (by omega)
    obtain ⟨k3, n3⟩ := keepV_set (a := top + 18446744073709551400#64)
      (v := ((M.setMem (top + 18446744073709551408#64) (Model.limbs acc.1).1).setMem
        (top + 18446744073709551416#64) (Model.limbs acc.1).2).getMem (W + R .x22 <<< 4)) hlim
      (by rw [n2, n1]; exact hnM) (by omega) (by omega)
    have k4 := keepV_call hret1_14 (by rw [n3, n2, n1]; exact hnM) hlim (fun _ h => h) fun b h _ => keep1_1 b h
    have hV' := hV.keep (((k1.trans k2).trans k3).trans k4) hC hB hlim hP.2.2.2.2 hP.2.2.2.1
    obtain ⟨P3, -⟩ := pm_slot (c := 18446744073709551400#64) hC
      (pm_slot (c := 18446744073709551416#64) (v := (Model.limbs acc.1).2) hC
        (pm_slot (c := 18446744073709551408#64) (v := (Model.limbs acc.1).1) hC hP hlim (by decide) (by decide) (by tn)
          (by tn)).1 hlim (by decide) (by decide) (by tn) (by tn)).1 hlim (by decide) (by decide) (by tn) (by tn)
    obtain ⟨P4, -⟩ := pm_call hC P3 hlim hret1_14 hret1_17 hret1_15 (fun _ h => h.elim) (fun a h _ => keep1_1 a h)
      hx2
    have h30 : M.getMem (top + 18446744073709551328#64) = regs .x28 := hP.2.1.2.2.1
    have e := nowrap hc_1
    rw [BitVec.le_def, h30] at hc
    have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
    have kk : ∀ b : Word, top.toNat - 336 ≤ b.toNat → m1.getMem b = _ := fun b hb =>
      keep1_1 b (Tactic.le_of_toNat (by omega))
    refine hok _ _ ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, htZ, hZL, hZn, hZf, P4⟩, ws, claim, tc, rs, acc, hchk,
      hG,
      hV'.1, hV'.2.1, hV'.2.2.1, hV'.2.2.2.1, hV'.2.2.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rfl
    · rfl
    · rw [Tactic.rf_get_x26]
    · rw [Tactic.rf_get_x22]; exact h22
    · rw [Tactic.rf_get_x24, shl_toNat (by omega), h22]; rfl
    · rw [Tactic.rf_get_x27]; exact h27
    · rw [Tactic.rf_get_x20, Tactic.rf_get_x21, Tactic.rf_get_x18, e]; omega
    · rw [Tactic.rf_get_x18]; exact hc
    · rw [Tactic.rf_get_x20]; exact h20
    · rw [kk _ (by omega), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    · rw [kk _ (by omega), MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_eq]
    · rw [kk _ (by omega), MachineState.getMem_setMem_eq,
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), w0, List.getD_eq_getElem _ _ ht]
    · rw [Tactic.rf_get_x23, get3 (by omega) (by omega) (by omega), w8, List.getD_eq_getElem _ _ ht]
    · have hopl' : (a.tables.getD t default).opcode < 2 ^ 64 := by rw [List.getD_eq_getElem _ _ htT]; exact hopl
      rw [Tactic.rf_get_x21, hop', BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hopl',
        Nat.mod_eq_of_lt (by have := nc_le (a.tables.getD t default).opcode; omega)]
      rfl
    · rw [Tactic.rf_get_x25]; exact hop'
  all_goals
    have hs4 : (R .x22 <<< 4).toNat = 16 * t := by rw [shl_toNat (by omega), h22]; rfl
    have hs6 : (R .x22 <<< 6).toNat = 64 * t := by rw [shl_toNat (by omega), h22]; rfl
    have e1 : (W + R .x22 <<< 4).toNat = W.toNat + 16 * t := by rw [BitVec.toNat_add, hs4]; omega
    have e2 : (W + R .x22 <<< 4 + 8#64).toNat = W.toNat + (16 * t + 8) := by
      rw [BitVec.toNat_add, e1, BitVec.toNat_ofNat]; omega
    have e3 : (regs .x11 + (R .x22 <<< 6 + R .x22 <<< 4) + 72#64).toNat = (regs .x11).toNat + (80 * t + 72) := by
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hs4, hs6, BitVec.toNat_ofNat]; omega
  · exact inWin_at hWw hW e1 (by omega)
  · rw [e1]; have := hWa; omega
  · exact inWin_at hWw hW e2 (by omega)
  · rw [e2]; have := hWa; omega
  · exact inWin_at hTw hW e3 (by omega)
  · rw [e3]; omega

end Rv64mc.Proof.Bus.TableSumcheckW.Term

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckW.Term.ta_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckW.Term.ta_okF

/-
  Rv64mc.Proof.Bus.TableSumcheckT.TB

  A pass of `table_sumcheck`'s terminal loop, its constraints (instructions 349 to 371): the row `t` and the forms
  `t`, `Table::constraints` on the row's values into `sp + 0x90` (`tb_ok`), then `dot` of the constraint powers'
  range with the constraints' values. `Table::constraints`' precondition, which `notes/total-status.md` lists as an
  obligation of this call (template step 365), is discharged here (`cspre_of`, the columns from the row's values).

  ## Main definitions

  * `CsPre`, `CsPost`, `S372`

  ## Main results

  * `cs_seal`, `row_slice`, `RowsOk.win`, `cp_slice`, `cspre_of`, `tb_ok`
-/

import Rv64mc.Proof.Bus.TableSumcheckT.TA
import Rv64mc.Proof.Layout.ConstraintsOwnT
import Rv64mc.Proof.Multilinear.DotSafe2T

namespace Rv64mc.Proof.Bus.TableSumcheckT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.SavedT (Saved)
open Rv64mc.Proof.Keccak.TryFromFnT (SliceT)
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `Table::constraints`' precondition, sealed. -/
@[irreducible] def CsPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Layout.ConstraintsT.PreT env regs m

/-- `Table::constraints`' postcondition, sealed. -/
@[irreducible] def CsPost (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  Layout.ConstraintsOwnT.PostT env regs m r' m'

theorem cs_seal {env : Env} {p : Lprog (Op Reg) Reg} {j n : Nat} (h : Layout.ConstraintsOwnT.SpecT env p j n) :
    HoldsT env p j n (CsPre env) (CsPost env) SretVecOut (Stop := AbortStop) := by
  unfold CsPre CsPost; exact h

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {W RP : Word} {n : Nat}

/-- **A row's values** (`j < n`), read at `a` (pointer) and `b` (length): a slice of `E`s. -/
theorem row_slice {L a b : Word} {j : Nat} (h : RowsOk env m M RP L n) (hj : j < n)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) (ha : a.toNat = RP.toNat + 48 * j + 32)
    (hb : b.toNat = RP.toNat + 48 * j + 40) :
    SliceT env (M.getMem a) (M.getMem b).toNat ∧
      (L.toNat ≠ 0 ∧ InWin env RP (48 * L.toNat) ∧ RP.toNat % 8 = 0) := by
  obtain ⟨h1, -, h3, h4⟩ := h
  rcases h1 with h0 | ⟨hw, hal, -, -⟩
  · omega
  have hlt := hw.lt
  have e0 : (RP + BitVec.ofNat 64 (48 * j)).toNat = RP.toNat + 48 * j := toNat_add_ofNat (by omega)
  have e : (RP + BitVec.ofNat 64 (48 * j) + 24#64).toNat = RP.toNat + 48 * j + 24 := by
    rw [toNat_add_ofNat (by omega), e0]
  have e8 : RP + BitVec.ofNat 64 (48 * j) + 24#64 + 8#64 = a :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), e, ha])
  have e16 : RP + BitVec.ofNat 64 (48 * j) + 24#64 + 16#64 = b :=
    BitVec.eq_of_toNat_eq (by rw [toNat_add_ofNat (by omega), e, hb])
  obtain ⟨hbuf, -, -⟩ := Layout.FormReprT.vecT_buf (h4 j hj).2
  rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq, e8, e16] at hbuf
  exact ⟨SliceT.of_buf hbuf hnx (Nat.le_refl _), by omega, hw, hal⟩

/-- A row below `n`: the rows' buffer is a window, aligned. -/
theorem RowsOk.win {L : Word} {j : Nat} (h : RowsOk env m M RP L n) (hj : j < n) :
    L.toNat ≠ 0 ∧ InWin env RP (48 * L.toNat) ∧ RP.toNat % 8 = 0 := by
  obtain ⟨h1, -, h3, -⟩ := h
  rcases h1 with h0 | ⟨hw, hal, -, -⟩
  · omega
  · exact ⟨by omega, hw, hal⟩

/-- **A range of the constraint powers** (`o` from `o` on, `k` of them, within the `N` of `Ctx.cp`): owned from any
    lower stack pointer, none or in a window and aligned. -/
theorem cp_slice {cp o sp : Word} {N k : Nat} {X : MachineState} (hcp : ESl env m top cp N) (ho : o.toNat + k ≤ N)
    (hn : (env.next m).toNat ≤ (env.next X).toNat) (hsp : sp.toNat ≤ top.toNat) :
    env.Owned X sp (cp + o <<< 4) (16 * k) ∧
      (k = 0 ∨ InWin env (cp + o <<< 4) (16 * k) ∧ (cp + o <<< 4).toNat % 8 = 0) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hcp
  have hb : cp.toNat + 16 * N < 2 ^ 64 := by
    rcases h3 with h0 | ⟨hw, -⟩
    · omega
    · exact hw.lt
  have e : (cp + o <<< 4).toNat = cp.toNat + 16 * o.toNat := by
    rw [BitVec.toNat_add, shl_toNat (by omega)]; omega
  unfold Env.Owned
  rw [e]
  rcases h3 with h0 | ⟨hw, ha⟩
  · omega
  · unfold InWin at hw ⊢
    omega

/-- **`Table::constraints`' precondition** at the call (`sret` the frame's `sp + 0x90`). -/
theorem cspre_of {r : Reg → Word} (hW : Windows env top m) (hlim : env.stackLimit.toNat + 336 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) (h2 : r .x2 = top + 18446744073709551280#64)
    (h10 : r .x10 = top + 18446744073709551424#64) (hS : SliceT env (r .x12) (r .x13).toNat) : CsPre env r M := by
  have e : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  have htop := hW.top_le
  unfold CsPre Layout.ConstraintsT.PreT SretPre
  rw [h2, h10]
  simp only [Layouts.Vec.byteSize]
  exact ⟨⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩, by omega, hS⟩

/-- Instruction 372, after the constraints' `dot`: the rows' pointer `x9`, the row `x8`, the forms `t` at `x24`, the
    size bound `x26`, `t` in `x22`, `Z` in `x27`; `PM`. -/
def S372 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551280#64 ∧ R .x9 = RP ∧ R .x26 = 9223372036854775800#64) ∧
    (R .x8).toNat = RP.toNat + 48 * t ∧ (R .x24).toNat = (regs .x15).toNat + 24 * t ∧ (R .x22).toNat = t ∧
    (R .x27).toNat = Z ∧ t < Z ∧ Z ≤ (regs .x12).toNat ∧ Z ≤ n ∧ Z ≤ (regs .x16).toNat ∧
    PM env ret top regs m W RP n M

set_option rv_sym.heap true in
/-- **The constraints and their `dot`** (instructions 349 to 371). -/
theorem tb_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needD : Nat} (hnC : 336 + needC ≤ need) (hnD : 336 + needD ≤ need)
    (hcs : Layout.ConstraintsOwnT.SpecT env p L.constraints.idx needC)
    (hdot : Multilinear.DotOwnT.specT env p L.dot.idx needD)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {W RP : Word} {n Z t : Nat}
    (hok : ∀ R M, S372 env ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 744, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S349 env ret top regs m W RP n Z t R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 698, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h22, h24, h27, h2021, h18, htZ, hZL, hZn, hZf, hP⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hl := env.layout
  have hcs' := cs_seal hcs
  have hdot' := Multilinear.DotSafe2T.dotSafe2 hdot
  have hc0 := hP.1.1.2.1
  have hn0 := hP.1.1.1.1
  have hs0 := hP.1.1.2.2.1
  have hnM := hP.1.1.1.2.1
  have hRo := hP.2.2.2.1
  obtain ⟨-, hRw, hRa⟩ := hRo.win (j := t) (by omega)
  have hlR := hRw.lt
  have h28 : M.getMem (top + 18446744073709551320#64) = regs .x17 := hP.2.1.2.2.2.1
  have h20 : M.getMem (top + 18446744073709551312#64) = regs .x15 := hP.2.1.2.2.2.2.1
  have hX := PLift.up hP
  clear hP
  have e48 : (R .x22 <<< 5 + R .x24).toNat = 48 * t := by
    rw [BitVec.toNat_add, shl_toNat (by omega), h22, h24]; omega
  have ea : (RP + (R .x22 <<< 5 + R .x24) + 32#64).toNat = RP.toNat + (48 * t + 32) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, e48, BitVec.toNat_ofNat]; omega
  have eb : (RP + (R .x22 <<< 5 + R .x24) + 40#64).toNat = RP.toNat + (48 * t + 40) := by
    rw [BitVec.toNat_add, BitVec.toNat_add, e48, BitVec.toNat_ofNat]; omega
  have e192 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := by tn
  have hsp : (top + 18446744073709551280#64).toNat = top.toNat - 336 := by tn
  rv_introT hR
  rv_symT hp stop [744] with [hL, hlim] using [hcs', hdot']
  rotate_right
  · have hP := hX.down
    obtain ⟨P1, -⟩ := pm_call hC hP hlim hret1_14 hret1_17 hret1_15 (fun a ha => by
      simp only [SretVecOut, InRange, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        Layouts.Vec.byteSize] at ha
      rw [e192] at ha; exact ⟨by omega, by omega⟩) keep1_1 hx2
    obtain ⟨P2, -⟩ := pm_call hC P1 hlim hret2_14 hret2_16 hret2_15 (fun _ h => h.elim) (fun a h _ => keep2_1 a h)
      hx2
    obtain h0 | ⟨hFw, -⟩ := hC.forms.1
    · omega
    have hlF := hFw.lt
    refine hok _ _ ⟨⟨rfl, rfl, ?_⟩, ?_, ?_, ?_, ?_, htZ, hZL, hZn, hZf, P2⟩
    · rw [Tactic.rf_get_x26]
    · rw [Tactic.rf_get_x8, BitVec.toNat_add, e48]; omega
    · rw [Tactic.rf_get_x24, h20, BitVec.toNat_add, BitVec.toNat_add, shl_toNat (by omega), h22, h24]; omega
    · rw [Tactic.rf_get_x22]; exact h22
    · rw [Tactic.rf_get_x27]; exact h27
  · refine cspre_of hW hlim h16 (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte])
      (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]) ?_
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    exact (row_slice (j := t) hRo (by omega) hnM (by rw [ea]; omega) (by rw [eb]; omega)).1
  all_goals
    have hn1 := hret1_14.1
    try rw [h28]
    obtain ⟨⟨o1, o2⟩, w1⟩ := cp_slice (X := m1) (sp := top + 18446744073709551280#64) (o := R .x20)
      (k := (R .x21).toNat) hC.cp (by omega) (by omega) (by omega)
    unfold CsPost Layout.ConstraintsOwnT.PostT Layout.ConstraintsT.PostT at hret1_16
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hret1_16
    obtain ⟨⟨hV, -⟩, h8⟩ := hret1_16
    obtain ⟨hbuf, -, -⟩ := Layout.FormReprT.vecT_buf hV
    rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq] at hbuf h8
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hbuf h8
    have hge := hW.next_ge
  · exact o1
  · exact o2
  · rcases hbuf with h0 | ⟨-, hl, -⟩
    · rw [h0, h8 h0]; simp only [BitVec.toNat_ofNat]; omega
    · unfold Env.Live at hl; omega
  · rcases hbuf with h0 | ⟨-, hl, -⟩
    · rw [h0, h8 h0]; simp only [BitVec.toNat_ofNat]; omega
    · unfold Env.Live at hl; have := hret1_14.2.1; have := hW.heapEnd_le; omega
  · exact w1
  · rcases hbuf with h0 | ⟨h1, hl, h3⟩
    · exact .inl h0
    · unfold Env.Live at hl; have := hret1_14.2.1; exact .inr ⟨.inl ⟨h1, by omega⟩, h3⟩

end Rv64mc.Proof.Bus.TableSumcheckT

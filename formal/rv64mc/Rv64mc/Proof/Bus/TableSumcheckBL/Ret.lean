/-
  Rv64mc.Proof.Bus.TableSumcheckBL.Ret

  The returns of `table_sumcheck`'s third no-abort contract (`TableSumcheckBL`): its rows' shape (`RowsLen`), what
  the terminal check carries for it (`SFL`: `SFB`, the rows' values `RowsX` and their count the zip of the tables
  with the heights), and the five returns of `TableSumcheckB` (`ret_okB`, `ok928_okB`, `fin_okB`, `err_okB`,
  `err473_okB`) with `RowsLen` added: `Ok(rows)` gives it from `SFL` across the three stores into `sret`, every
  `Err` leaves it vacuous.

  ## Main definitions

  * `RowsLen`, `PostKL`, `SFL`

  ## Main results

  * `ret_okL`, `ok928_okL`, `fin_okL`, `err_okL`, `err473_okL`
-/

import Rv64mc.Proof.Bus.TableSumcheckB

namespace Rv64mc.Proof.Bus.TableSumcheckB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Bus.TableSumcheckT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The rows' shape**: unless `sret` holds `Err`, the rows are as many as the tables zipped with the heights, and
    row `j`'s values are `TABLE_WIDTHS[opcode]` (of the `j`-th table) `E`s, their buffer `Placed` (`RowsX`). -/
def RowsLen (env : Env) (regs : Reg → Word) (m m' : MachineState) : Prop :=
  m'.getMem (regs .x10) ≠ 18446744073709551615#64 →
    (vecLen m' (regs .x10)).toNat = min (nT regs) (nH regs) ∧
      RowsX env regs m m' (vecPtr m' (regs .x10)) (min (nT regs) (nH regs))

/-- What the run gives with no abort and the rows' shape. -/
def PostKL (env : Env) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) : Prop :=
  PostKB env regs m r' m' ∧ RowsLen env regs m m'

/-- **The terminal check with the rows' values** (instruction 455): `SFB`, `RowsX` and the rows' count. -/
def SFL (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (RP : Word) (n : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  SFB env ret top regs m RP n R M ∧ RowsX env regs m M RP n ∧ n = min (nT regs) (nH regs)

set_option rv_sym.heap true in
/-- **The epilogue with the rows' shape** (instruction 76): `ret_okB` with `RowsLen`. -/
theorem ret_okL (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKL env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m)
    (hx2 : regs .x2 = top) :
    ∀ R M, R .x2 = top + 18446744073709551280#64 ∧ BaseM env ret top regs m M ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → TableSumcheckT.RowsT env m M (regs .x10)) ∧
      (M.getMem (regs .x10) ≠ 18446744073709551615#64 → Ground M (tr m top) false) ∧ RowsLen env regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 152, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hRows, hG, hRL⟩
  have hM := hB.1
  have hT := hB.2.1
  have hP := hB.2.2
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  rv_introT hR
  rv_introT hM
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  rv_symT hp with [hlim]
  refine ⟨?_, hM_1, hM_3, ⟨⟨by rw [hx2]; exact hT, by rw [hx2]; exact hP, hRows⟩, fun h => by rw [hx2]; exact hG h⟩,
    hRL⟩
  rv_closeT

set_option rv_sym.heap true in
/-- **`Ok(rows)` into `sret` with the rows' shape** (instruction 464), then the epilogue: the header's length is the
    rows' count, its pointer the rows' buffer, whose values the three stores into `sret` miss. -/
theorem ok928_okL (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKL env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {RP : Word} {n : Nat} :
    ∀ R M, SFL env ret top regs m RP n R M ∧ R .x13 = regs .x10 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 928, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨⟨⟨hR, hB, -, hRH, hRo⟩, hG⟩, hRX, hnm⟩, h13⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hR' := And.intro hR h13
  clear hR h13
  rv_introT hR'
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hX := PLift.up (And.intro hB (And.intro hRH (And.intro hRo (And.intro hG hRX))))
  clear hB hRH hRo hG hRX
  rv_symT hp stop [152] with [hlim]
  obtain ⟨hB, ⟨r0, r8, r16, -⟩, hRo, hG, hRX⟩ := hX.down
  have hl := env.layout
  have hnM := hB.1.1.2.1
  have hlt := hC.lts (by omega)
  have hS := hC.hS
  have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by tn
  have e16 : (regs .x10 + 16#64).toNat = (regs .x10).toNat + 16 := by tn
  obtain ⟨b1, n1⟩ := base_out (a := regs .x10) (v := M.getMem (top + 18446744073709551488#64)) hC hB hlim
    ⟨Nat.le_refl _, by omega⟩
  obtain ⟨b2, n2⟩ := base_out (a := regs .x10 + 8#64) (v := M.getMem (top + 18446744073709551496#64)) hC b1 hlim
    ⟨by omega, by omega⟩
  obtain ⟨b3, n3⟩ := base_out (a := regs .x10 + 16#64) (v := M.getMem (top + 18446744073709551504#64)) hC b2
    hlim ⟨by omega, by omega⟩
  have hG3 := gr_sret (a := regs .x10 + 16#64) (v := M.getMem (top + 18446744073709551504#64)) hC
    ⟨by omega, by omega⟩ (gr_sret (a := regs .x10 + 8#64) (v := M.getMem (top + 18446744073709551496#64)) hC
      ⟨by omega, by omega⟩ (gr_sret (a := regs .x10) (v := M.getMem (top + 18446744073709551488#64))
        hC ⟨Nat.le_refl _, by omega⟩ hG))
  have hkeep : ∀ b : Word, b.toNat < (env.next M).toNat →
      (((M.setMem (regs .x10) (M.getMem (top + 18446744073709551488#64))).setMem (regs .x10 + 8#64)
        (M.getMem (top + 18446744073709551496#64))).setMem (regs .x10 + 16#64)
          (M.getMem (top + 18446744073709551504#64))).getMem b = M.getMem b := fun b hb => by
    rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  have hnL : n ≤ (regs .x12).toNat := hRo.2.2.1
  refine ret_okL env p i L hp hk hstk hn h16 hW hx2 _ _ ⟨rfl, b3, fun _ => ?_, fun _ => hG3, fun _ => ⟨?_, ?_⟩⟩
  · refine rowsT_of (hRo.keep (by rw [n3, n2, n1]) hkeep) hwS haS ?_ ?_ ?_ hW.next_ge
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
      exact r0
    · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
      exact r8
    · rw [MachineState.getMem_setMem_eq]
      exact r16
  · rw [Runtime.VecHdrT.vecLen_eq, MachineState.getMem_setMem_eq, r16, BitVec.toNat_ofNat, ← hnm]
    have := (regs .x12).isLt
    exact Nat.mod_eq_of_lt (by omega)
  · rw [Runtime.VecHdrT.vecPtr_eq, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_eq]
    have h := rowsX_keep hRX hRo (by rw [n3, n2, n1]) hkeep
    rw [← r8, hnm] at h
    exact h

set_option rv_sym.heap true in
/-- **The terminal check with the rows' shape** (instruction 457): `Ok(rows)` by `ok928_okL`, or `Err`. -/
theorem fin_okL (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKL env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {RP : Word} {n : Nat} :
    ∀ R M, SFL env ret top regs m RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hS
  have hR := hS.1.1.1
  have h38 := hS.1.1.2.2.1
  have hc0 := hS.1.1.2.1.1.2.1
  have hn0 := hS.1.1.2.1.1.1.1
  have hX := PLift.up hS
  clear hS
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  rv_introT hR
  have hwS := hC.wS
  have haS := hC.aS
  rv_symT hp stop [928, 152] with [hlim]
  rotate_right
  · refine ok928_okL env p i L hp hk hstk hn h16 hW hC hx2 _ _
      ⟨⟨⟨⟨rfl, hX.down.1.1.2⟩, hX.down.1.2⟩, hX.down.2⟩, ?_⟩
    rw [Tactic.rf]; exact h38
  all_goals
    rw [h38]
    have hB := hX.down.1.1.2.1
    obtain ⟨-, -, hlt⟩ := hC.lts (by omega)
    have := hC.hS
    have hlt' := (hC.lts (by omega)).1
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by tn
    obtain ⟨b1, -⟩ := base_out (a := regs .x10 + 8#64) (v := 14#64) hC hB hlim ⟨by omega, by omega⟩
    obtain ⟨b2, -⟩ := base_out (a := regs .x10) (v := 18446744073709551615#64) hC b1 hlim
      ⟨Nat.le_refl _, by omega⟩
    exact ret_okL env p i L hp hk hstk hn h16 hW hx2 _ _ ⟨rfl, b2, fun h => absurd MachineState.getMem_setMem_eq h,
      fun h => absurd MachineState.getMem_setMem_eq h, fun h => absurd MachineState.getMem_setMem_eq h⟩

set_option rv_sym.heap true in
/-- **`sumcheck`'s `Err` into `sret` with the rows' shape** (instruction 73): `err_okB`, `RowsLen` vacuous. -/
theorem err_okL (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKL env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top) :
    ∀ R M, KRegs top regs R ∧ R .x10 = 18446744073709551615#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 146, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, h10, hB⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hR' := And.intro hR h10
  clear hR h10
  rv_introT hR'
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hX := PLift.up hB
  clear hB
  rv_symT hp stop [152] with [hlim]
  obtain ⟨b, h0⟩ := base_out3 (v0 := 18446744073709551615#64) (v1 := R .x8) (v2 := R .x21) hC hX.down hlim
  refine ret_okL env p i L hp hk hstk hn h16 hW hx2 _ _
    ⟨?_, b, fun h => absurd h0 h, fun h => absurd h0 h, fun h => absurd h0 h⟩
  rfl

set_option rv_sym.heap true in
/-- **`next_scalars`' `Err` into `sret` with the rows' shape** (instruction 473): `err473_okB`, `RowsLen`
    vacuous. -/
theorem err473_okL (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKL env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top) :
    ∀ R M, E473 env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 946, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, h38⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  rv_introT hR
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hX := PLift.up hB
  clear hB
  rv_symT hp stop [152] with [hlim]
  rw [h38]
  obtain ⟨b, h0⟩ := base_out3' (v0 := 18446744073709551615#64) (v1 := R .x26) (v2 := R .x21) hC hX.down hlim
  exact ret_okL env p i L hp hk hstk hn h16 hW hx2 _ _
    ⟨rfl, b, fun h => absurd h0 h, fun h => absurd h0 h, fun h => absurd h0 h⟩

end Rv64mc.Proof.Bus.TableSumcheckB

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.ok928_okL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.ok928_okL

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.fin_okL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.fin_okL

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.err_okL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.err_okL

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.err473_okL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.err473_okL

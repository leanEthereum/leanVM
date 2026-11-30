/-
  Rv64mc.Proof.Bus.TableSumcheckB.TF

  Around `table_sumcheck`'s terminal loop with no abort (`TableSumcheckT.TF`). Before it (instructions 312 to 330 and
  481 to 488): the zip's length, `0` with no rows (`z312_toB`) and `zN` after them (`z481_toB`), carrying the
  ground tag, the budget and the rows' values (`S315B`); `transcript.checked()` (`z630_okB`), to the loop's head
  (`L6B` at the first table, its budget `cR` from the rows' `n ≤ tables`). After it (instructions 455 to 480): the
  terminal check, then `Ok(rows)` into `sret` with the ground tag kept (`ok928_okB`), or `Err` (`fin_okB`), and the
  epilogue `ret_okB`.

  ## Main definitions

  * `S315B`

  ## Main results

  * `gr_slot`, `gr_sret`, `rowsX_keep`, `tx_l6`, `ok928_okB`, `fin_okB`, `z481_toB`, `z312_toB`, `z630_okB`
-/

import Rv64mc.Proof.Bus.TableSumcheckB.Defs

namespace Rv64mc.Proof.Bus.TableSumcheckB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Bus.TableSumcheckT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

/-- **The ground tag kept by a store into the frame** (below the entry's `sp`). -/
theorem gr_slot {a v : Word} (hC : Ctx env top regs m) (ha : a.toNat < top.toNat)
    (hG : Ground M (tr m top) false) : Ground (M.setMem a v) (tr m top) false := by
  have := hC.hT
  show MachineState.getMem _ _ = 0#64
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact hG

/-- **The ground tag kept by a store into `sret`**, apart from the transcript. -/
theorem gr_sret {a v : Word} (hC : Ctx env top regs m)
    (ha : (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 24)
    (hG : Ground M (tr m top) false) : Ground (M.setMem a v) (tr m top) false := by
  have hA := hC.apST
  unfold Apart at hA
  simp only [Layouts.Transcript.byteSize] at hA
  show MachineState.getMem _ _ = 0#64
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  exact hG

/-- **`RowsX` kept** by a memory agreeing below `NEXT`, `NEXT` no lower, the rows' buffer below it (`RowsOk`). -/
theorem rowsX_keep {X : MachineState} {RP : Word} {n : Nat} (h : RowsX env regs m M RP n)
    (hR : RowsOk env m M RP (regs .x12) n) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hk : ∀ b : Word, b.toNat < (env.next M).toNat → X.getMem b = M.getMem b) : RowsX env regs m X RP n := by
  intro j hj
  obtain ⟨h1, -, h3, -⟩ := hR
  rcases h1 with h0 | ⟨hw, -, -, hR⟩
  · omega
  have hlt := hw.lt
  have e : (RP + BitVec.ofNat 64 (48 * j) + 24#64).toNat = RP.toNat + 48 * j + 24 := by
    rw [toNat_add_ofNat (by rw [toNat_add_ofNat (by omega)]; omega), toNat_add_ofNat (by omega)]
  have e8 : (RP + BitVec.ofNat 64 (48 * j) + 24#64 + 8#64).toNat = RP.toNat + 48 * j + 32 := by
    rw [toNat_add_ofNat (by rw [e]; omega), e]
  have e16 : (RP + BitVec.ofNat 64 (48 * j) + 24#64 + 16#64).toNat = RP.toNat + 48 * j + 40 := by
    rw [toNat_add_ofNat (by rw [e]; omega), e]
  obtain ⟨l1, p1⟩ := h j hj
  rw [Runtime.VecHdrT.vecLen_eq, hk _ (by rw [e16]; omega)] at *
  rw [Runtime.VecHdrT.vecPtr_eq, hk _ (by rw [e8]; omega)]
  rw [Runtime.VecHdrT.vecPtr_eq] at p1
  exact ⟨l1, p1.imp (fun h => by omega) id⟩

/-- The loop's first budget from the rows': `n` rows of at most `t` tables. -/
theorem tx_l6 {e t f n : Nat} (h : n ≤ t) : c6 e t + n * pR e ≤ cR e t + 0 * pT f := by
  have := Nat.mul_le_mul_right (pR e) h
  unfold cR
  omega

set_option rv_sym.heap true in
/-- **`Ok(rows)` into `sret`** (instruction 464) with the ground tag kept, then the epilogue. -/
theorem ok928_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {RP : Word} {n : Nat} :
    ∀ R M, SFB env ret top regs m RP n R M ∧ R .x13 = regs .x10 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 928, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨⟨hR, hB, -, hRH, hRo⟩, hG⟩, h13⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hR' := And.intro hR h13
  clear hR h13
  rv_introT hR'
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hX := PLift.up (And.intro hB (And.intro hRH (And.intro hRo hG)))
  clear hB hRH hRo hG
  rv_symT hp stop [152] with [hlim]
  obtain ⟨hB, ⟨r0, r8, r16, -⟩, hRo, hG⟩ := hX.down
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
  refine ret_okB env p i L hp hk hstk hn h16 hW hx2 _ _ ⟨rfl, b3, fun _ => ?_, fun _ => hG3⟩
  refine rowsT_of (hRo.keep (by rw [n3, n2, n1]) fun b hb => ?_) hwS haS ?_ ?_ ?_ hW.next_ge
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
      MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    exact r0
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)), MachineState.getMem_setMem_eq]
    exact r8
  · rw [MachineState.getMem_setMem_eq]
    exact r16

set_option rv_sym.heap true in
/-- **The terminal check** (instruction 457): the sum against the target, then `Ok(rows)` or `Err` into `sret`, and
    the epilogue. -/
theorem fin_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostKB env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {RP : Word} {n : Nat} :
    ∀ R M, SFB env ret top regs m RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hS
  have hR := hS.1.1
  have h38 := hS.1.2.2.1
  have hc0 := hS.1.2.1.1.2.1
  have hn0 := hS.1.2.1.1.1.1
  have hX := PLift.up hS
  clear hS
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  rv_introT hR
  have hwS := hC.wS
  have haS := hC.aS
  rv_symT hp stop [928, 152] with [hlim]
  rotate_right
  · refine ok928_okB env p i L hp hk hstk hn h16 hW hC hx2 _ _ ⟨⟨⟨rfl, hX.down.1.2⟩, hX.down.2⟩, ?_⟩
    rw [Tactic.rf]; exact h38
  all_goals
    rw [h38]
    have hB := hX.down.1.2.1
    obtain ⟨-, -, hlt⟩ := hC.lts (by omega)
    have := hC.hS
    have hlt' := (hC.lts (by omega)).1
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by tn
    obtain ⟨b1, -⟩ := base_out (a := regs .x10 + 8#64) (v := 14#64) hC hB hlim ⟨by omega, by omega⟩
    obtain ⟨b2, -⟩ := base_out (a := regs .x10) (v := 18446744073709551615#64) hC b1 hlim
      ⟨Nat.le_refl _, by omega⟩
    exact ret_okB env p i L hp hk hstk hn h16 hW hx2 _ _ ⟨rfl, b2, fun h => absurd MachineState.getMem_setMem_eq h,
      fun h => absurd MachineState.getMem_setMem_eq h⟩

/-- Instruction 315 with no abort: `S315`, `TX` within `c6 + n pR`, the rows' values, `n` the rows' zip, the zip's
    length so far (`x27`) `zN` or none. -/
def S315B (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP : Word) (n : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  S315 env ret top regs m P N W RP n R M ∧ TX env top m (c6 (eqN regs m) (nT regs) + n * pR (eqN regs m)) M ∧
    RowsX env regs m M RP n ∧ n = min (nT regs) (nH regs) ∧ ((R .x27).toNat = zN regs ∨ (R .x27).toNat = 0)

set_option rv_sym.heap true in
/-- **The zip's length after the rows** (instructions 481 to 488): `min(tables.len(), n, bus_forms.len())`, which
    is `zN`. -/
theorem z481_toB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top)
    {P N W RP : Word} {n : Nat}
    (hok : ∀ R M, S315B env ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S481B env ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hR, hB, hF, hPt, hWt, hRH, hRo⟩, h27, h23, h12⟩, hTX, hRX, hnm⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have htr : M.getMem (top + 24#64) = m.getMem (top + 24#64) := (keep_args4 hC (by omega) hx2 hB).2.2.2
  have h58 : M.getMem (top + 18446744073709551368#64) = regs .x16 := hF.2.1
  have h38 : M.getMem (top + 18446744073709551336#64) = regs .x10 := hF.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have htop := (hC.lts (by omega)).2.2
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWt (And.intro hRH (And.intro hRo
    (And.intro hTX hRX))))))
  clear hB hF hPt hWt hRH hRo hTX hRX
  rv_introT hR
  rv_symT hp stop [630] with [hlim]
  all_goals
    obtain ⟨hB, hF, hWt, hRH, hRo, hTX, hRX⟩ := hX.down
    have hn := hRo.2.2.1
    refine hok _ _ ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, .inr ?_, hB, hF, hRH, hRo, hWt⟩, hTX, hRX, hnm, .inl ?_⟩
    · rfl
    · rw [Tactic.rf_get_x13, h38]
    · rw [Tactic.rf_get_x10, htr]
    rotate_left 3
    · rw [Tactic.rf_get_x12, h12]
    all_goals rw [Tactic.rf_get_x27]
    all_goals rw [h58] at hc
    all_goals try rw [h58]
    all_goals try rw [BitVec.lt_def] at hc
    all_goals try rw [BitVec.le_def] at hc
    all_goals try rw [BitVec.lt_def] at hc_1
    all_goals try rw [BitVec.le_def] at hc_1
    all_goals try rw [h27] at hc hc_1
    all_goals try rw [h27]
    all_goals try simp only [zN, nT, nH, nB]
    all_goals simp only [nT, nH] at hnm
    all_goals omega

set_option rv_sym.heap true in
/-- **The zip's length with no rows** (instructions 312 to 314): `0`. -/
theorem z312_toB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top)
    {P N W RP : Word} {n : Nat}
    (hok : ∀ R M, S315B env ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S312B env ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 624, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hF, hPt, hWt, hRH, hRo⟩, hTX, hRX, hnm⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have htr : M.getMem (top + 24#64) = m.getMem (top + 24#64) := (keep_args4 hC (by omega) hx2 hB).2.2.2
  have h38 : M.getMem (top + 18446744073709551336#64) = regs .x10 := hF.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have htop := (hC.lts (by omega)).2.2
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWt (And.intro hRH (And.intro hRo
    (And.intro hTX hRX))))))
  clear hB hF hPt hWt hRH hRo hTX hRX
  rv_introT hR
  rv_symT hp stop [630] with [hlim]
  obtain ⟨hB, hF, hWt, hRH, hRo, hTX, hRX⟩ := hX.down
  refine hok _ _ ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, .inl ?_, hB, hF, hRH, hRo, hWt⟩, hTX, hRX, hnm, .inr ?_⟩
  · rfl
  · rw [Tactic.rf_get_x13, h38]
  · rw [Tactic.rf_get_x10, htr]
  all_goals rw [Tactic.rf_get_x27]
  all_goals first | exact Nat.zero_le _ | rfl

set_option rv_sym.heap true in
/-- **`transcript.checked()` and the weights' length** (instructions 315 to 329): unchecked to `Ok(rows)`, with no
    table to the terminal check, else to the terminal loop's head, the ground tag, the budget and the rows' values
    kept across the weights' spill. -/
theorem z630_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    {P N W RP : Word} {n : Nat}
    (hloop : ∀ R M, L6B env ret top regs m W RP n (zN regs) 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 660, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, SFB env ret top regs m RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, SFB env ret top regs m RP n R M ∧ R .x13 = regs .x10 →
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
  all_goals try (refine hok _ _ ⟨⟨⟨?_, hB, h38, hRH, hRo⟩, hTX.1⟩, ?_⟩ <;> rfl)
  all_goals try (refine hfin _ _ ⟨⟨?_, hB, h38, hRH, hRo⟩, hTX.1⟩; rfl)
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

end Rv64mc.Proof.Bus.TableSumcheckB

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.fin_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.fin_okB

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.ok928_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.ok928_okB

/-- info: 'Rv64mc.Proof.Bus.TableSumcheckB.z630_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.TableSumcheckB.z630_okB

/-
  Rv64mc.Proof.Bus.TableSumcheckT.TF

  Around `table_sumcheck`'s terminal loop. Before it (instructions 312 to 330 and 481 to 488): the zip's length
  `min(tables.len(), rows.len(), bus_forms.len(), weights.len())` (`z312_ok` with no rows, `z481_ok` after them),
  `transcript.checked()` (`z630_ok`), to the loop's head (`L6`). After it (instructions 455 to 480): the terminal
  check against the target, then `Ok(rows)` from the rows' header at `sp + 0xd0` into `sret` (`ok928_ok`), or `Err`
  (`fin_ok`), and the epilogue.

  ## Main definitions

  * `SF`, `tcCs`, `tcVs`, `L6`, `S315`

  ## Main results

  * `rowsT_of`, `ok928_ok`, `fin_ok`, `z481_ok`, `z312_ok`, `z630_ok`
-/

import Rv64mc.Proof.Bus.TableSumcheckT.RL

namespace Rv64mc.Proof.Bus.TableSumcheckT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Gen.Verifier.Bus.TableSumcheck (Link tmpl)

set_option hygiene false in
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **`RowsT` from `RowsOk`** and a header at `s` holding the capacity, the pointer and the length. -/
theorem rowsT_of {env : Env} {m X : MachineState} {RP L s : Word} {n : Nat} (h : RowsOk env m X RP L n)
    (hs : InWin env s 24) (hsa : s.toNat % 8 = 0) (h0 : X.getMem s = L) (h8 : X.getMem (s + 8#64) = RP)
    (h16 : X.getMem (s + 16#64) = BitVec.ofNat 64 n) (hnx : 0x10000000 ≤ (env.next m).toNat) :
    RowsT env m X s := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hlt := hs.lt
  have hn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  refine ⟨⟨hs, ⟨by simp only [Layouts.RawVecInner.byteSize]; unfold InWin at hs ⊢; omega, hsa, ?_, ?_⟩, ?_⟩,
    ?_, ?_⟩
  · rw [Runtime.GrowOne.rvCapAt_eq, Runtime.GrowOne.rvPtrAt_eq, h0, h8]
    rcases h1 with h1 | ⟨-, ha, hlo, hhi⟩
    · exact .inl h1
    · exact .inr ⟨by omega, by unfold Env.Live; omega, ha⟩
  · rw [Runtime.GrowOne.rvCapAt_eq, h0]; omega
  · rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecCap_eq, h16, h0, hn]; exact h3
  · rw [Runtime.VecHdrT.vecCap_eq, Runtime.VecHdrT.vecPtr_eq, h0, h8]
    exact h1.imp id fun ⟨_, _, hlo, hhi⟩ => ⟨hlo, hhi⟩
  · rw [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq, h16, h8, hn]
    exact h4

/-- The function's end (instruction 457): the stack pointer, `BaseM`, `sret` at `sp + 0x38`, the rows' header and
    buffer with `n` rows. -/
def SF (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (RP : Word) (n : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709551280#64 ∧ BaseM env ret top regs m M ∧
    M.getMem (top + 18446744073709551336#64) = regs .x10 ∧ RH top RP (regs .x12) n M ∧
    RowsOk env m M RP (regs .x12) n

set_option rv_sym.heap true in
/-- **`Ok(rows)` into `sret`** (instruction 464), then the epilogue. -/
theorem ok928_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostK env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {RP : Word} {n : Nat} :
    ∀ R M, SF env ret top regs m RP n R M ∧ R .x13 = regs .x10 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 928, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨⟨hR, hB, -, hRH, hRo⟩, h13⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hR' := And.intro hR h13
  clear hR h13
  rv_introT hR'
  have hwS := hC.wS
  have haS := hC.aS
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hX := PLift.up (And.intro hB (And.intro hRH hRo))
  clear hB hRH hRo
  rv_symT hp stop [152] with [hlim]
  obtain ⟨hB, ⟨r0, r8, r16, -⟩, hRo⟩ := hX.down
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
  refine ret_ok env p i L hp hk hstk hn h16 hW hx2 _ _ ⟨rfl, b3, fun _ => ?_⟩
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
theorem fin_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostK env) Out ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need) (h16 : top.toNat % 16 = 0)
    (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top) {RP : Word} {n : Nat} :
    ∀ R M, SF env ret top regs m RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hS
  have hR := hS.1
  have h38 := hS.2.2.1
  have hc0 := hS.2.1.1.2.1
  have hn0 := hS.2.1.1.1.1
  have hX := PLift.up hS
  clear hS
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  rv_introT hR
  have hwS := hC.wS
  have haS := hC.aS
  rv_symT hp stop [928, 152] with [hlim]
  rotate_right
  · refine ok928_ok env p i L hp hk hstk hn h16 hW hC hx2 _ _ ⟨⟨rfl, hX.down.2⟩, ?_⟩
    rw [Tactic.rf]; exact h38
  all_goals
    rw [h38]
    have hB := hX.down.2.1
    obtain ⟨-, -, hlt⟩ := hC.lts (by omega)
    have := hC.hS
    have hlt' := (hC.lts (by omega)).1
    have e8 : (regs .x10 + 8#64).toNat = (regs .x10).toNat + 8 := by tn
    obtain ⟨b1, -⟩ := base_out (a := regs .x10 + 8#64) (v := 14#64) hC hB hlim ⟨by omega, by omega⟩
    obtain ⟨b2, -⟩ := base_out (a := regs .x10) (v := 18446744073709551615#64) hC b1 hlim
      ⟨Nat.le_refl _, by omega⟩
    exact ret_ok env p i L hp hk hstk hn h16 hW hx2 _ _ ⟨rfl, b2, fun h => absurd MachineState.getMem_setMem_eq h⟩

/-- The frame's words the terminal loop reads: the tables, the weights (now at `sp + 0x70`), the constraint powers'
    length and pointer, the forms, the form powers' pointer and length, `sret`. -/
abbrev tcCs : List Word :=
  [18446744073709551352#64, 18446744073709551392#64, 18446744073709551328#64, 18446744073709551320#64,
    18446744073709551312#64, 18446744073709551296#64, 18446744073709551304#64, 18446744073709551336#64]

/-- Their values. -/
abbrev tcVs (regs : Reg → Word) (W : Word) : List Word :=
  [regs .x11, W, regs .x28, regs .x17, regs .x15, regs .x29, regs .x30, regs .x10]

/-- The terminal loop's head (instruction 330) at the table `t` below the zip length `Z` (at most `tables.len()`,
    the rows' `n` and `bus_forms.len()`): the rows' pointer `x8`, the weights `x11`, the tables `x12`, the size bound
    `x26`, `t` in `x22`, `Z` in `x27`; `BaseM`, the frame's words, the rows' header and buffer, the weights. -/
def L6 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (W RP : Word) (n Z t : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551280#64 ∧ R .x8 = RP ∧ R .x11 = W ∧ R .x12 = regs .x11 ∧
    R .x26 = 9223372036854775800#64) ∧ (R .x22).toNat = t ∧ (R .x27).toNat = Z ∧ t < Z ∧
    Z ≤ (regs .x12).toNat ∧ Z ≤ n ∧ Z ≤ (regs .x16).toNat ∧ BaseM env ret top regs m M ∧
    Runtime.SavedT.Saved top tcCs (tcVs regs W) M ∧ RH top RP (regs .x12) n M ∧ RowsOk env m M RP (regs .x12) n ∧
    PointOk env m M W (regs .x12)

/-- Instruction 315 (the zip's length so far in `x27`, at most `tables.len()`, the rows' `n` and `bus_forms.len()`):
    `sret` in `x13`, the transcript's address in `x10`; `BaseM`, `FR`, the rows' header and buffer, the weights. -/
def S315 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (P N W RP : Word) (n : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  (R .x2 = top + 18446744073709551280#64 ∧ R .x13 = regs .x10 ∧ R .x10 = m.getMem (top + 24#64)) ∧
    (R .x27).toNat ≤ (regs .x12).toNat ∧ (R .x27).toNat ≤ n ∧ (R .x27).toNat ≤ (regs .x16).toNat ∧
    ((R .x27).toNat = 0 ∨ R .x12 = regs .x11) ∧ BaseM env ret top regs m M ∧ FR top regs P N W M ∧
    RH top RP (regs .x12) n M ∧ RowsOk env m M RP (regs .x12) n ∧ PointOk env m M W (regs .x12)

set_option rv_sym.heap true in
/-- **The zip's length after the rows** (instructions 481 to 488): `min(tables.len(), n, bus_forms.len())`. -/
theorem z481_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top)
    {P N W RP : Word} {n : Nat}
    (hok : ∀ R M, S315 env ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S481 env ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 962, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hR, hB, hF, hPt, hWt, hRH, hRo⟩, h27, h23, h12⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have htr : M.getMem (top + 24#64) = m.getMem (top + 24#64) := (keep_args4 hC (by omega) hx2 hB).2.2.2
  have h58 : M.getMem (top + 18446744073709551368#64) = regs .x16 := hF.2.1
  have h38 : M.getMem (top + 18446744073709551336#64) = regs .x10 := hF.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have htop := (hC.lts (by omega)).2.2
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWt (And.intro hRH hRo))))
  clear hB hF hPt hWt hRH hRo
  rv_introT hR
  rv_symT hp stop [630] with [hlim]
  all_goals
    obtain ⟨hB, hF, hWt, hRH, hRo⟩ := hX.down
    have hn := hRo.2.2.1
    refine hok _ _ ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, .inr ?_, hB, hF, hRH, hRo, hWt⟩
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
    all_goals omega

set_option rv_sym.heap true in
/-- **The zip's length with no rows** (instructions 312 to 314): `0`. -/
theorem z312_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m) (hx2 : regs .x2 = top)
    {P N W RP : Word} {n : Nat}
    (hok : ∀ R M, S315 env ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S312 env ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 624, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hB, hF, hPt, hWt, hRH, hRo⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have htr : M.getMem (top + 24#64) = m.getMem (top + 24#64) := (keep_args4 hC (by omega) hx2 hB).2.2.2
  have h38 : M.getMem (top + 18446744073709551336#64) = regs .x10 := hF.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have htop := (hC.lts (by omega)).2.2
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWt (And.intro hRH hRo))))
  clear hB hF hPt hWt hRH hRo
  rv_introT hR
  rv_symT hp stop [630] with [hlim]
  obtain ⟨hB, hF, hWt, hRH, hRo⟩ := hX.down
  refine hok _ _ ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, .inl ?_, hB, hF, hRH, hRo, hWt⟩
  · rfl
  · rw [Tactic.rf_get_x13, h38]
  · rw [Tactic.rf_get_x10, htr]
  all_goals rw [Tactic.rf_get_x27]
  all_goals first | exact Nat.zero_le _ | rfl

set_option rv_sym.heap true in
/-- **`transcript.checked()` and the weights' length** (instructions 315 to 329): unchecked to `Ok(rows)`, with no
    table to the terminal check, else to the terminal loop's head. -/
theorem z630_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hn : 336 ≤ need)
    (h16 : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    {P N W RP : Word} {n : Nat}
    (hloop : ∀ Z R M, L6 env ret top regs m W RP n Z 0 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 660, ret, top⟩ :: rest, R, M⟩)
    (hfin : ∀ R M, SF env ret top regs m RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 914, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, SF env ret top regs m RP n R M ∧ R .x13 = regs .x10 →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 928, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S315 env ret top regs m P N W RP n R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hZL, hZn, hZf, h12, hB, hF, hRH, hRo, hWt⟩
  have hlim : env.stackLimit.toNat + 336 ≤ top.toNat := by omega
  have hTw : InWin env (m.getMem (top + 24#64)) Layouts.Transcript.byteSize := hC.tT.2.1
  have h38 : M.getMem (top + 18446744073709551336#64) = regs .x10 := hF.2.2.2.2.1
  have hc8 : M.getMem (top + 18446744073709551480#64) = regs .x12 := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have htop := (hC.lts (by omega)).2.2
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hWt (And.intro hRH hRo))))
  clear hB hF hWt hRH hRo
  rv_introT hR
  rv_symT hp stop [660, 914, 928] with [hlim]
  all_goals obtain ⟨hB, hF, hWt, hRH, hRo⟩ := hX.down
  all_goals try (refine hok _ _ ⟨⟨?_, hB, h38, hRH, hRo⟩, ?_⟩ <;> rfl)
  all_goals try (refine hfin _ _ ⟨?_, hB, h38, hRH, hRo⟩; rfl)
  all_goals
    first | rw [BitVec.lt_def, hc8] at hc_2 | rw [BitVec.le_def, hc8] at hc_2
    try rw [hc8] at hc
    have hnz : ((R .x27).toNat ≠ 0 ∧ (R .x27).toNat < (regs .x12).toNat) ∨
        ((regs .x12).toNat ≠ 0 ∧ (regs .x12).toNat ≤ (R .x27).toNat) := by
      first
        | exact .inl ⟨fun h => hc (BitVec.eq_of_toNat_eq h), hc_2⟩
        | exact .inr ⟨fun h => hc (BitVec.eq_of_toNat_eq h), hc_2⟩
    have h12' : R .x12 = regs .x11 := h12.resolve_left (by omega)
    have hRP : M.getMem (top + 18446744073709551496#64) = RP := hRH.2.1
    have hW' : M.getMem (top + 18446744073709551472#64) = W := hF.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨b1, n1⟩ := base_slot (a := top + 18446744073709551392#64)
      (v := M.getMem (top + 18446744073709551472#64)) hC hB hlim (by tn) (by tn)
    have hk : ∀ b : Word, b.toNat < (env.next M).toNat →
        (M.setMem (top + 18446744073709551392#64) (M.getMem (top + 18446744073709551472#64))).getMem b =
          M.getMem b := fun b hb => MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
        have := hB.1.1.2.1; have := env.layout; have : (top + 18446744073709551392#64).toNat = top.toNat - 224 := by tn
        omega))
    have hTC : Runtime.SavedT.Saved top tcCs (tcVs regs W)
        (M.setMem (top + 18446744073709551392#64) (M.getMem (top + 18446744073709551472#64))) := by
      obtain ⟨f70, f58, f78, f48, f38, f30, f18, f10, f28, f20, -⟩ := hF
      have e392 : (top + 18446744073709551392#64).toNat = top.toNat - 224 := by tn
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
    refine hloop _ _ _ ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, rfl, ?_, ?_, ?_, ?_, b1, hTC, hRH', hRo.keep (by rw [n1]) hk,
      hWt.mono (by rw [n1])⟩
    · rfl
    · rw [Tactic.rf_get_x8, hRP]
    · rw [Tactic.rf_get_x11, hW']
    · rw [Tactic.rf_get_x12, h12']
    · rfl
    · rfl
    all_goals rw [Tactic.rf_get_x27]
    all_goals try rw [hc8]
    all_goals omega

end Rv64mc.Proof.Bus.TableSumcheckT

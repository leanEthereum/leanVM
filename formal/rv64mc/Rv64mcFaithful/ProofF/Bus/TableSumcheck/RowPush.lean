/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowPush

  **`table_sumcheck`'s push of a row** (labels 1145 to 1161): to `grow_one` (label 1162) when the rows' length
  `s0` reaches their capacity (the frame's `0x1c0`); else the row `[(s2, s4, s2) | (s11, s9, s1)]` written at
  `s10 + s7` (in the rows' buffer), the length raised and spilled to `0x1d0`, the cursors advanced, back to the
  row loop's head (label 1101) or out of it (label 1167) when the length reaches the frame's `0x178`.

  ## Main definitions

  * `pushM`

  ## Main results

  * `inWin_heap`, `rw_push`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.FmAlloc

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- A word in the heap's window. -/
theorem inWin_heap {a : Word} (h1 : 0x10000000 ≤ a.toNat) (h2 : a.toNat + 8 ≤ 0x78000000) : inWindow a 8 = true := by
  simp [inWindow, h1, h2]

/-- The memory after the push: the row's six words at `d`, the length `s0 + 1` at the frame's `0x1d0`. -/
def pushM (M : MachineState) (top d : Word) (r : Reg → Word) : MachineState :=
  ((((((M.setMem d (r .x18)).setMem (d + 8#64) (r .x20)).setMem (d + 16#64) (r .x18)).setMem (d + 24#64)
    (r .x27)).setMem (d + 32#64) (r .x25)).setMem (d + 40#64) (r .x9)).setMem (top + 18446744073709551504#64)
    (r .x8 + 1#64)

set_option maxHeartbeats 750000 in -- two executor runs over the six stores and the three exits
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
/-- **Labels 1145 to 1161**: with `d = s10 + s7` the row's address in the rows' buffer `rb` (in use, not the
caller's); to label 1162 when `s0` is the capacity, else `pushM`, `s0 + 1`, `s8 + 80`, `s5 + 8`, `s7 + 48`, to label
1101 or (when `s0 + 1` is the frame's `0x178`) to label 1167. -/
theorem rw_push (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0)
    {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word} {m M : MachineState}
    (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top) (hl : ∀ b ∈ live, b ∈ lv)
    (hOs : ∀ y, Out y → ¬ (top.toNat - 104 ≤ y.toNat ∧ y.toNat < top.toNat) ∧
      ¬ (env.alloc.heap ≤ y.toNat ∧ y.toNat < env.alloc.heap + env.alloc.statSize) ∧
      (¬ (env.alloc.bottom ≤ y.toNat ∧ y.toNat < env.alloc.top) ∨ ∃ b ∈ live, b.Mem y.toNat))
    {r : Reg → Word} (h2 : r .x2 = top + 18446744073709551040#64)
    {rb : Hole} (hrb : rb ∈ lv) (hrbn : rb ∉ live) (hdl : rb.addr ≤ (r .x26 + r .x23).toNat)
    (hdh : (r .x26 + r .x23).toNat + 48 ≤ rb.addr + rb.size) (hda : (r .x26 + r .x23).toNat % 8 = 0)
    (hkg : r .x8 = M.getMem (top + 18446744073709551488#64) → ∀ r', r' .x2 = top + 18446744073709551040#64 →
      r' .x8 = r .x8 → r' .x9 = r .x9 → r' .x18 = r .x18 → r' .x19 = r .x19 → r' .x20 = r .x20 →
      r' .x21 = r .x21 → r' .x22 = r .x22 → r' .x23 = r .x23 → r' .x24 = r .x24 → r' .x25 = r .x25 →
      r' .x26 = r .x26 → r' .x27 = r .x27 → At p i Q ret top rest 2324 r' M)
    (hk : r .x8 ≠ M.getMem (top + 18446744073709551488#64) → ∀ pc r',
      (M.getMem (top + 18446744073709551416#64) ≠ r .x8 + 1#64 → pc = 2202) →
      (M.getMem (top + 18446744073709551416#64) = r .x8 + 1#64 → pc = 2334) →
      (pc = 2334 → r' .x11 = r .x8 + 1#64) →
      r' .x2 = top + 18446744073709551040#64 → r' .x8 = r .x8 + 1#64 → r' .x9 = r .x9 → r' .x18 = r .x18 →
      r' .x19 = r .x19 → r' .x20 = r .x20 → r' .x21 = r .x21 + 8#64 → r' .x22 = r .x22 →
      r' .x23 = r .x23 + 48#64 → r' .x24 = r .x24 + 80#64 → r' .x25 = r .x25 → r' .x26 = r .x26 →
      r' .x27 = r .x27 → Mx env Out live lv τ' top ret regs m (pushM M top (r .x26 + r .x23) r) →
      At p i Q ret top rest pc r' (pushM M top (r .x26 + r .x23) r)) :
    At p i Q ret top rest 2290 r M := by
  obtain ⟨-, -, -, hstc, hWn, -⟩ := id hM
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hWn.winFacts
  have hlay := env.layout
  have hsl' := hWn.stackLimit_ge
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  obtain ⟨b1, b2, -⟩ := hM.blk hrb
  have e488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := toNat_neg rfl (by omega)
  have e416 : (top + 18446744073709551416#64).toNat = top.toNat - 200 := toNat_neg rfl (by omega)
  have e504 : (top + 18446744073709551504#64).toNat = top.toNat - 112 := toNat_neg rfl (by omega)
  have d8 : (r .x26 + r .x23 + 8#64).toNat = (r .x26 + r .x23).toNat + 8 := by bv_omega
  have d16 : (r .x26 + r .x23 + 16#64).toNat = (r .x26 + r .x23).toNat + 16 := by bv_omega
  have d24 : (r .x26 + r .x23 + 24#64).toNat = (r .x26 + r .x23).toNat + 24 := by bv_omega
  have d32 : (r .x26 + r .x23 + 32#64).toNat = (r .x26 + r .x23).toNat + 32 := by bv_omega
  have d40 : (r .x26 + r .x23 + 40#64).toNat = (r .x26 + r .x23).toNat + 40 := by bv_omega
  have wi0 : inWindow (r .x26 + r .x23) 8 = true := inWin_heap (by omega) (by omega)
  have wi8 : inWindow (r .x26 + r .x23 + 8#64) 8 = true := inWin_heap (by omega) (by omega)
  have wi16 : inWindow (r .x26 + r .x23 + 16#64) 8 = true := inWin_heap (by omega) (by omega)
  have wi24 : inWindow (r .x26 + r .x23 + 24#64) 8 = true := inWin_heap (by omega) (by omega)
  have wi32 : inWindow (r .x26 + r .x23 + 32#64) 8 = true := inWin_heap (by omega) (by omega)
  have wi40 : inWindow (r .x26 + r .x23 + 40#64) 8 = true := inWin_heap (by omega) (by omega)
  have hMp : Mx env Out live lv τ' top ret regs m (pushM M top (r .x26 + r .x23) r) := by
    unfold pushM
    refine ((((((hM.store hx2 hlim hl hOs hrb hrbn ?_).store hx2 hlim hl hOs hrb hrbn ?_).store hx2 hlim hl hOs
      hrb hrbn ?_).store hx2 hlim hl hOs hrb hrbn ?_).store hx2 hlim hl hOs hrb hrbn ?_).store hx2 hlim hl hOs
      hrb hrbn ?_).stk hx2 hlim (by omega) (by omega)
    all_goals simp only [Hole.Mem, Hole.stop]
    all_goals omega
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp stop [2202, 2324, 2334] with [hL] using []
  on_goal 2 => rv_symTH hp stop [2202, 2334] with [hL] using []
  all_goals try first
    | with_reducible exact wi0
    | with_reducible exact wi8
    | with_reducible exact wi16
    | with_reducible exact wi24
    | with_reducible exact wi32
    | with_reducible exact wi40
    | exact hWn.noCodeAt wi0 (by decide)
    | exact (hWn.after (by simp only [MachineState.code_setMem])).noCodeAt wi8 (by decide)
    | exact (hWn.after (by simp only [MachineState.code_setMem])).noCodeAt wi16 (by decide)
    | exact (hWn.after (by simp only [MachineState.code_setMem])).noCodeAt wi24 (by decide)
    | exact (hWn.after (by simp only [MachineState.code_setMem])).noCodeAt wi32 (by decide)
    | exact (hWn.after (by simp only [MachineState.code_setMem])).noCodeAt wi40 (by decide)
  · refine hkg hc _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals first
      | rw [Tactic.rf_get_x8]
      | rw [Tactic.rf_get_x9]
      | rw [Tactic.rf_get_x18]
      | rw [Tactic.rf_get_x19]
      | rw [Tactic.rf_get_x20]
      | rw [Tactic.rf_get_x21]
      | rw [Tactic.rf_get_x22]
      | rw [Tactic.rf_get_x23]
      | rw [Tactic.rf_get_x24]
      | rw [Tactic.rf_get_x25]
      | rw [Tactic.rf_get_x26]
      | rw [Tactic.rf_get_x27]
  · refine hk hc_1 _ _ (fun _ => rfl) (fun h => (hc ?_).elim) (fun h => absurd h (by decide)) rfl
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hMp
    all_goals first
      | repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
        try rw [Tactic.rf_get_x8]
        with_reducible exact h
      | rw [Tactic.rf_get_x8]
      | rw [Tactic.rf_get_x9]
      | rw [Tactic.rf_get_x18]
      | rw [Tactic.rf_get_x19]
      | rw [Tactic.rf_get_x20]
      | rw [Tactic.rf_get_x21]
      | rw [Tactic.rf_get_x22]
      | rw [Tactic.rf_get_x23]
      | rw [Tactic.rf_get_x24]
      | rw [Tactic.rf_get_x25]
      | rw [Tactic.rf_get_x26]
      | rw [Tactic.rf_get_x27]
  · refine hk hc_1 _ _ (fun h => (h ?_).elim) (fun _ => rfl) (fun _ => by rw [Tactic.rf_get_x11]; exact hc) rfl
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hMp
    all_goals first
      | have hc' := hc
        repeat rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))] at hc'
        with_reducible exact hc'
      | rw [Tactic.rf_get_x8]
      | rw [Tactic.rf_get_x9]
      | rw [Tactic.rf_get_x18]
      | rw [Tactic.rf_get_x19]
      | rw [Tactic.rf_get_x20]
      | rw [Tactic.rf_get_x21]
      | rw [Tactic.rf_get_x22]
      | rw [Tactic.rf_get_x23]
      | rw [Tactic.rf_get_x24]
      | rw [Tactic.rf_get_x25]
      | rw [Tactic.rf_get_x26]
      | rw [Tactic.rf_get_x27]

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.rw_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rw_push

end Rv64mc.ProofF.Bus.TableSumcheck

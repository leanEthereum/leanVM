/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.TmHead

  **`table_sumcheck`'s terminal head** (labels 1235 to 1269): table `k`'s opcode (below 6), `n_k = N_CONSTRAINTS[op]`,
  the cursor's range checked against `cps`, the terminal and the new cursor spilled to the frame's `0x180` to `0x190`,
  the weight's limbs in `s9`, `s10`, `constraints(sp + 0x198, table, evals)` through `ConstraintsC`; to label 1270.

  ## Main definitions

  * `tmS`

  ## Main results

  * `tm_head`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Mem
import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Basic
import Rv64mcFaithful.ProofF.Layout.TableConstraints.Defs

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Layout.TableConstraints (ConstraintsC constraintsP)
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

/-- The frame after the spills of labels 1251 to 1253: the new cursor at `0x180`, the terminal's limbs at `0x188`,
`0x190`. -/
def tmS (M : MachineState) (top a7 a6 a5 : Word) : MachineState :=
  ((M.setMem (top + 18446744073709551424#64) a7).setMem (top + 18446744073709551432#64) a6).setMem
    (top + 18446744073709551440#64) a5

set_option maxHeartbeats 800000 in -- one executor run over the checks, the spills and the call, the reads renamed
set_option linter.unusedSimpArgs false in -- each branch's reads rewritten by one list; not every branch reads all
set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 1235 to 1269**: table `k` (`s8`) at `TP + 80 k`, its opcode `t.opcode < 6`, `n_k` read from
`NP + 8 · opcode` with the cursor `a0` plus `n_k` at most `cps`' length `CL` (both panics excluded), the spills
(`tmS`), the weight's limbs, the row at `RP + 48 k`, and `constraints(sp + 0x198, table, evals)` (its precondition
stated on the spilled memory `S`); to label 1270 with `ConstraintsC`'s post. -/
theorem tm_head (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {nC : Nat}
    (hC : ConstraintsC env p L.constraints.idx nC) (hroom : env.stackLimit.toNat + 0x240 + nC ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {Out : Word → Prop} {live lv : List Hole} {τ' : Nat} {regs : Reg → Word}
    {m M : MachineState} (hM : Mx env Out live lv τ' top ret regs m M) (hx2 : regs .x2 = top)
    {t : Model.TableRust} {cols : List E} {nk : Nat} {TP NP CL WP RP CP CPc : Word} {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64)
    (m176 : M.getMem (top + 18446744073709551176#64) = TP) (m408 : M.getMem (top + 18446744073709551408#64) = NP)
    (m152 : M.getMem (top + 18446744073709551152#64) = CL) (m096 : M.getMem (top + 18446744073709551096#64) = WP)
    (m400 : M.getMem (top + 18446744073709551400#64) = RP) (m144 : M.getMem (top + 18446744073709551144#64) = CP)
    (mop : M.getMem (TP + (r .x24 <<< 6 + r .x24 <<< 4) + 72#64) = BitVec.ofNat 64 t.opcode) (hop : t.opcode < 6)
    (mnk : M.getMem (NP + BitVec.ofNat 64 t.opcode <<< 3) = BitVec.ofNat 64 nk)
    (hnk : nk + (r .x10).toNat ≤ CL.toNat)
    (wop : inWindow (TP + (r .x24 <<< 6 + r .x24 <<< 4) + 72#64) 8 = true)
    (aop : (TP + (r .x24 <<< 6 + r .x24 <<< 4) + 72#64).toNat % 8 = 0)
    (wnk : inWindow (NP + BitVec.ofNat 64 t.opcode <<< 3) 8 = true)
    (ank : (NP + BitVec.ofNat 64 t.opcode <<< 3).toNat % 8 = 0)
    (ww0 : inWindow (WP + r .x24 <<< 4) 8 = true) (aw0 : (WP + r .x24 <<< 4).toNat % 8 = 0)
    (ww1 : inWindow (WP + r .x24 <<< 4 + 8#64) 8 = true) (aw1 : (WP + r .x24 <<< 4 + 8#64).toNat % 8 = 0)
    (wr0 : inWindow (RP + (r .x24 <<< 5 + r .x24 <<< 4) + 32#64) 8 = true)
    (ar0 : (RP + (r .x24 <<< 5 + r .x24 <<< 4) + 32#64).toNat % 8 = 0)
    (wr1 : inWindow (RP + (r .x24 <<< 5 + r .x24 <<< 4) + 40#64) 8 = true)
    (ar1 : (RP + (r .x24 <<< 5 + r .x24 <<< 4) + 40#64).toNat % 8 = 0)
    (hrdT : ReadAtH lv (top + 18446744073709551040#64)
      (TP + (r .x24 <<< 6 + r .x24 <<< 4) + BitVec.ofNat 64 GenF.Layouts.Table.opcode) 8)
    (sop : (tmS M top (BitVec.ofNat 64 nk + r .x10) (r .x16) (r .x15)).getMem
      (TP + (r .x24 <<< 6 + r .x24 <<< 4) + BitVec.ofNat 64 GenF.Layouts.Table.opcode) = BitVec.ofNat 64 t.opcode)
    (s32 : (tmS M top (BitVec.ofNat 64 nk + r .x10) (r .x16) (r .x15)).getMem
      (RP + (r .x24 <<< 5 + r .x24 <<< 4) + 32#64) = CPc)
    (s40 : (tmS M top (BitVec.ofNat 64 nk + r .x10) (r .x16) (r .x15)).getMem
      (RP + (r .x24 <<< 5 + r .x24 <<< 4) + 40#64) =
      BitVec.ofNat 64 cols.length) (hlen : cols.length < 2 ^ 64)
    (hcr : cols = [] ∨ ReadAtH lv (top + 18446744073709551040#64) CPc (16 * cols.length))
    (hce : ∀ k (h : k < cols.length),
      EAtH (tmS M top (BitVec.ofNat 64 nk + r .x10) (r .x16) (r .x15)) (CPc + BitVec.ofNat 64 (16 * k))
        (Model.limbs cols[k]))
    (hstop : ∀ fr st r' m', r' .x10 = 2 → (¬ Room env.alloc τ' (constraintsP t r M) ∨ (t.opcode = 4 ∧
      cols.length ≤ 13)) → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩)
    (hk : ∀ r' M' lv' (g' : LHeap), r' .x2 = top + 18446744073709551040#64 →
      r' .x8 = RP + (r .x24 <<< 5 + r .x24 <<< 4) → r' .x9 = BitVec.ofNat 64 nk →
      r' .x18 = CP + r .x10 <<< 4 → r' .x19 = r .x19 → r' .x20 = r .x24 <<< 4 → r' .x21 = r .x21 →
      r' .x22 = r .x22 → r' .x23 = r .x23 → r' .x24 = r .x24 →
      r' .x25 = (tmS M top (BitVec.ofNat 64 nk + r .x10) (r .x16) (r .x15)).getMem (WP + r .x24 <<< 4) →
      r' .x26 = (tmS M top (BitVec.ofNat 64 nk + r .x10) (r .x16) (r .x15)).getMem (WP + r .x24 <<< 4 + 8#64) →
      r' .x27 = r .x27 →
      FrameW (MayWriteH env.stackLimit env.alloc lv [] (top + 18446744073709551040#64) fun a =>
        (top + 18446744073709551448#64).toNat ≤ a.toNat ∧ a.toNat < (top + 18446744073709551448#64).toNat + 24)
        (tmS M top (BitVec.ofNat 64 nk + r .x10) (r .x16) (r .x15)) M' →
      AllocAt env.alloc M' g' lv' → PostRel lv [] τ' (constraintsP t r M) lv' → env.Static M' →
      M'.code = M.code → ¬ (t.opcode = 4 ∧ cols.length ≤ 13) →
      (∃ bs, lv' = bs ++ lv ∧ (∀ b ∈ bs, b ∉ lv) ∧
        EVecAtH M' (top + 18446744073709551448#64) ((t.constraints cols).map Model.limbs) bs) →
      At p i Q ret top rest 2540 r' M') :
    At p i Q ret top rest 2470 r M := by
  obtain ⟨-, -, -, -, hW, -⟩ := id hM
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  have hlim : env.stackLimit.toNat + 104 ≤ top.toNat := by omega
  have t424 : (top + 18446744073709551424#64).toNat = top.toNat - 192 := toNat_neg rfl (by omega)
  have t432 : (top + 18446744073709551432#64).toNat = top.toNat - 184 := toNat_neg rfl (by omega)
  have t440 : (top + 18446744073709551440#64).toNat = top.toNat - 176 := toNat_neg rfl (by omega)
  have hS : Mx env Out live lv τ' top ret regs m (tmS M top (BitVec.ofNat 64 nk + r .x10) (r .x16) (r .x15)) :=
    ((hM.stk hx2 hlim (by omega) (by omega)).stk hx2 hlim (by omega) (by omega)).stk hx2 hlim (by omega) (by omega)
  obtain ⟨⟨g, hA, hτ⟩, -, -, hst, -, -⟩ := hS
  have t448 : (top + 18446744073709551448#64).toNat = top.toNat - 168 := toNat_neg rfl (by omega)
  have t040 : (top + 18446744073709551040#64).toNat = top.toNat - 576 := toNat_neg rfl (by omega)
  have hCL := CL.isLt
  have hx10 := (r .x10).isLt
  unfold tmS at hA hst sop s32 s40 hce
  obtain ⟨hrd1, hrd2⟩ := hrdT
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp stop [2540] with [hL] using [hC t cols lv [] τ']
  all_goals try simp only [m176, m408, m152, m096, m400, m144, mop, mnk] at hc
  all_goals try simp only [m176, m408, m152, m096, m400, m144, mop, mnk] at hc_1
  all_goals try simp only [m176, m408, m152, m096, m400, m144, mop, mnk] at hc_2
  all_goals simp only [m176, m408, m152, m096, m400, m144, mop, mnk]
  all_goals try first
    | with_reducible exact wop
    | with_reducible exact aop
    | with_reducible exact wnk
    | with_reducible exact ank
    | with_reducible exact ww0
    | with_reducible exact aw0
    | with_reducible exact ww1
    | with_reducible exact aw1
    | with_reducible exact wr0
    | with_reducible exact ar0
    | with_reducible exact wr1
    | with_reducible exact ar1
    | with_reducible exact hst
    | with_reducible exact hrd2
    | (rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact hrd1)
    | (rw [s32]; exact hcr)
    | exact ⟨g, hA, by simp, hτ⟩
    | (exfalso; revert hc; simp only [BitVec.le_def, BitVec.toNat_ofNat]; omega)
    | (exfalso; revert hc_1; simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    | (exfalso; revert hc_2; simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    | (exfalso; revert hc; simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    | (simp only [Tactic.rf_set_x1, Tactic.rf_get_x10, Tactic.rf_get_x2, t448, t040]; omega)
    | (rw [Tactic.rf_set_x1, Tactic.rf_get_x11]; exact sop)
    | (rw [Tactic.rf_set_x1, Tactic.rf_get_x13, s40, BitVec.toNat_ofNat]; omega)
    | (intro k h; rw [Tactic.rf_set_x1, Tactic.rf_get_x12, s32]; exact hce k h)
    | (intro fr st r' m' hs hacc; exact hstop fr st r' m' hs.1 hs.2 hacc)
  simp only [m176, m408, m152, m096, m400, m144, mop, mnk] at hret4_14 hret4_16 hret4_17
  obtain ⟨g', lv', hA', hP', hnf, bs, e1, e2, e3⟩ := hret4_16
  refine hk _ m4 lv' g' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hA' hP' hret4_15 ?_ hnf ⟨bs, e1, e2, ?_⟩
  all_goals first
      | rw [Tactic.rf_get_x2]
      | rw [Tactic.rf_get_x8]
      | rw [Tactic.rf_get_x9]
      | rw [Tactic.rf_get_x18]
      | rw [Tactic.rf_get_x19]
      | rw [Tactic.rf_get_x20]
      | rw [Tactic.rf_get_x21]
      | rw [Tactic.rf_get_x22]
      | rw [Tactic.rf_get_x23]
      | rw [Tactic.rf_get_x24]
      | (rw [Tactic.rf_get_x25]; rfl)
      | (rw [Tactic.rf_get_x26]; rfl)
      | rw [Tactic.rf_get_x27]
      | (rw [hret4_17]; simp only [MachineState.code_setMem])
      | (rw [Tactic.rf_set_x1, Tactic.rf_get_x10] at e3; exact e3)
      | exact hret4_14

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tm_head' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tm_head

end Rv64mc.ProofF.Bus.TableSumcheck

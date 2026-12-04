/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.RowCp

  **`table_sumcheck`'s row's prefix copy and opcode check** (labels 1122 to 1131): `memcpy(fp, point, 16 h)` through
  `MemcpyGH` (labels 1122 to 1127) or the dangling `8` for `h = 0` (labels 1128 to 1131); the table's opcode at `s8`
  at most `5` (the panic excluded) in `a0`, to `TABLE_WIDTHS`' read (label 1132).

  ## Main results

  * `rw_cp`, `rw_h0`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.Basic
import Rv64mcFaithful.ProofF.Shared.Contracts.Mem

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bytecode.Evaluate (At)
open Rv64mc.GenF.Verifier.Bus.TableSumcheck (Link tmpl)

variable {env : EnvH} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame}

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 1122 to 1127**: `memcpy(a0, a1, a2)` (its precondition given), then the opcode `op ≤ 5` read at `s8`
(outside `memcpy`'s writes) into `a0`; to label 1132 with `memcpy`'s post. -/
theorem rw_cp (hp : p[i]? = some (tmpl L)) (hL : L.WF p) {nM : Nat} (hMC : MemcpyGH env p L.memcpy.idx nM)
    (hroom : env.stackLimit.toNat + 0x240 + nM ≤ top.toNat) (h16 : top.toNat % 16 = 0) {M : MachineState}
    (hW : WindowsH env top M) (hst : env.Static M) {op : Nat} {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64)
    (hrd : ReadOk env (top + 18446744073709551040#64) (r .x11) (r .x12).toNat)
    (hds : DstOk env (top + 18446744073709551040#64) (r .x10) (r .x12).toNat)
    (hap : (r .x10).toNat + (r .x12).toNat ≤ (r .x11).toNat ∨ (r .x11).toNat + (r .x12).toNat ≤ (r .x10).toNat)
    (mop : M.getMem (r .x24) = BitVec.ofNat 64 op) (hop : op ≤ 5) (w24 : inWindow (r .x24) 8 = true)
    (a24 : (r .x24).toNat % 8 = 0)
    (hnw : ¬ StackW env (top + 18446744073709551040#64)
      (fun a => (r .x10).toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < (r .x10).toNat + (r .x12).toNat) (r .x24))
    (hk : ∀ r' M', r' .x2 = top + 18446744073709551040#64 → r' .x10 = BitVec.ofNat 64 op → r' .x8 = r .x8 →
      r' .x9 = r .x9 → r' .x18 = r .x18 → r' .x19 = r .x19 → r' .x20 = r .x20 → r' .x21 = r .x21 →
      r' .x22 = r .x22 → r' .x23 = r .x23 → r' .x24 = r .x24 → r' .x25 = r .x25 → r' .x26 = r .x26 →
      r' .x27 = r .x27 →
      (∀ k, k < (r .x12).toNat → M'.getByte (r .x10 + BitVec.ofNat 64 k) = M.getByte (r .x11 + BitVec.ofNat 64 k)) →
      (∀ a : Word, ¬ ((r .x10).toNat ≤ a.toNat ∧ a.toNat < (r .x10).toNat + (r .x12).toNat) →
        ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (top + 18446744073709551040#64).toNat) →
        M'.getByte a = M.getByte a) →
      FrameW (StackW env (top + 18446744073709551040#64)
        fun a => (r .x10).toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < (r .x10).toNat + (r .x12).toNat) M M' →
      env.Static M' → M'.code = M.code → At p i Q ret top rest 2264 r' M') :
    At p i Q ret top rest 2244 r M := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp stop [2264] with [hL] using [hMC]
  all_goals try first
    | exact hrd
    | with_reducible exact w24
    | (exfalso; rw [mop] at hc; revert hc; simp only [BitVec.lt_def, BitVec.toNat_ofNat]; omega)
  refine hk _ m1 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hret1_16 hret1_17 hret1_14 hret1_15 hret1_18
  all_goals first
    | (rw [Tactic.rf_get_x10]; exact mop)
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

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.rw_cp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rw_cp

set_option linter.unusedVariables false in -- context facts the executor's closers read by scanning
set_option rv_sym.heap true in
/-- **Labels 1128 to 1131**, `h = 0`: `s4 = 8` (dangling), the opcode `op ≤ 5` read at `s8` into `a0`; to label
1132, the memory unchanged. -/
theorem rw_h0 (hp : p[i]? = some (tmpl L)) (hL : L.WF p) (hroom : env.stackLimit.toNat + 0x240 ≤ top.toNat)
    (h16 : top.toNat % 16 = 0) {M : MachineState} (hW : WindowsH env top M) {op : Nat} {r : Reg → Word}
    (h2 : r .x2 = top + 18446744073709551040#64) (mop : M.getMem (r .x24) = BitVec.ofNat 64 op) (hop : op ≤ 5)
    (w24 : inWindow (r .x24) 8 = true) (a24 : (r .x24).toNat % 8 = 0)
    (hk : ∀ r', r' .x2 = top + 18446744073709551040#64 → r' .x10 = BitVec.ofNat 64 op → r' .x20 = 8#64 →
      r' .x8 = r .x8 → r' .x9 = r .x9 → r' .x18 = r .x18 → r' .x19 = r .x19 → r' .x21 = r .x21 →
      r' .x22 = r .x22 → r' .x23 = r .x23 → r' .x24 = r .x24 → r' .x25 = r .x25 → r' .x26 = r .x26 →
      r' .x27 = r .x27 → At p i Q ret top rest 2264 r' M) :
    At p i Q ret top rest 2256 r M := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, -⟩ := hW.winFacts
  have hR := h2
  unfold At
  rv_introT hR
  rv_symTH hp stop [2264] with [hL]
  all_goals try first
    | with_reducible exact w24
    | (exfalso; rw [mop] at hc; revert hc; simp only [BitVec.lt_def, BitVec.toNat_ofNat]; omega)
  refine hk _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (rw [Tactic.rf_get_x10]; exact mop)
    | rw [Tactic.rf_get_x20]
      | rw [Tactic.rf_get_x8]
      | rw [Tactic.rf_get_x9]
      | rw [Tactic.rf_get_x18]
      | rw [Tactic.rf_get_x19]
      | rw [Tactic.rf_get_x21]
      | rw [Tactic.rf_get_x22]
      | rw [Tactic.rf_get_x23]
      | rw [Tactic.rf_get_x24]
      | rw [Tactic.rf_get_x25]
      | rw [Tactic.rf_get_x26]
      | rw [Tactic.rf_get_x27]

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.rw_h0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rw_h0

end Rv64mc.ProofF.Bus.TableSumcheck

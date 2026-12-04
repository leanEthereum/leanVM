/-
  Rv64mcFaithful.ProofF.Layout.FlushesArith.F1Seg0

  **The frame kit on a real segment of `flushes_arith`** (part F1's start, labels 0 to 28): the prologue (`sp`
  lowered by `0x1a0`, `ra`, `s0` to `s11` saved), `multiply` and `opcode` in `s2`, `s3`, `sret` in `s1`,
  `Flushes::default()` at `sp + 0x18`, then `col(0, 1)` into `sp + 0x120` through `fa_col_call`; `Base` at the bound
  `0` after the prologue through `fa_base_entry`.

  ## Main definitions

  * `F1Seg0.S1`: the state after `col(0, 1)` (label 29)

  ## Main results

  * `F1Seg0.seg0`: from the entry to `S1` at `colP`
-/

import Rv64mcFaithful.ProofF.Layout.FlushesArith.Call
import Rv64mcFaithful.ProofF.Layout.Tables.T26

namespace Rv64mc.ProofF.Layout.FlushesArith

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl getMem_sl_ne flushes_default)
open Rv64mc.GenF.Verifier.Layout.FlushesArith (Link tmpl)

namespace F1Seg0

/-- **After `col(0, 1)`** (label 29): the default `Flushes` at `sp + 0x18`, `col(0, 1)` at `sp + 0x120`,
`multiply` in `s2`, `opcode` in `s3`. -/
def S1 (V : Ent) (D : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ∃ n1, Base V.env V.sp V.R0 V.m0 V.live V.τ D n1 r M g lv ∧ r .x18 = V.R0 .x12 ∧ r .x19 = V.R0 .x11 ∧
    FlushesAtH M (sl V.sp 0x18) {} [] ∧ FormAtH M (sl V.sp 0x120) (colRust 0 1) n1

variable {V : Ent} {L : Link} {need : Nat}

set_option rv_sym.heap true in
/-- **Labels 0 to 28**: the prologue, `Flushes::default()` at `sp + 0x18`, `col(0, 1)` into `sp + 0x120`. -/
theorem seg0 (hO : Ok V L need) {P : Nat} (hP : 0 + colP ≤ P) (hS : Stops V P)
    (k : ∀ r M g lv, S1 V (0 + colP) r M g lv → At V 58 r M) : At V 0 V.R0 V.m0 := by
  have hp := hO.fx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  obtain ⟨g0, hA0, -, hτ0⟩ := hO.fx.hheap
  have h2 : V.R0 .x2 = V.sp + 416#64 := hO.fx.hsp
  have hWs : WindowsH V.env V.top V.m0 := hO.pre.2
  unfold At
  rv_introT h2
  rv_symTH hp stop [57]
  refine fa_col_call hO hP hS (fa_base_entry hO hA0 hτ0 ?_ ?_ ?_ (Tactic.rf_get_x2 ..) (Tactic.rf_get_x9 ..)) rfl
    (callee_site hL.col hL.s0 (Tactic.rf_get_x1 ..)) (o := 0x120) (by decide) (by decide) (Tactic.rf_get_x10 ..)
    fun r' M' g' lv' bc hB' hF' habi hK => k r' M' g' lv' ⟨bc, hB', ?_, ?_, ?_, ?_⟩
  · repeat refine FrameW.setMem ?_ ?_
    all_goals first
      | exact FrameW.refl _ _
      | exact fa_fw_sl hO (by decide) (by decide) (by decide)
  · simp only [MachineState.code_setMem]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (config := { decide := true }) (disch := decide) only [sl, getMem_sl_ne,
        MachineState.getMem_setMem_eq]
  · exact habi.2.2.2.1.trans (Tactic.rf_get_x18 ..)
  · exact habi.2.2.2.2.1.trans (Tactic.rf_get_x19 ..)
  · refine hK.flushes (by decide) (by decide) ?_ fun b hb => absurd hb List.not_mem_nil
    refine flushes_default ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp (config := { decide := true }) (disch := decide) only [sl, BitVec.add_assoc, BitVec.reduceAdd,
        getMem_sl_ne, MachineState.getMem_setMem_eq]
  · rw [Tactic.rf_get_x11 .., Tactic.rf_get_x12 ..] at hF'
    exact hF'

end F1Seg0

end Rv64mc.ProofF.Layout.FlushesArith

/-- info: 'Rv64mc.ProofF.Layout.FlushesArith.F1Seg0.seg0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.FlushesArith.F1Seg0.seg0

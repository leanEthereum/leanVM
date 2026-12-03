/-
  Rv64mcFaithful.ProofF.Layout.Tables.T4

  **T4 of `tables`** (`GT4`, labels 203 to 339): `keccak_cell_lanes(false)` and `(true)` stored as two constant
  tables, the two sides' tuples, to the side loop's head at side 0.

  ## Main results

  * `gT4`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.Lemmas
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model

set_option maxHeartbeats 560000 in
-- one executor run of 134 instructions, 110 frame stores, and the lane tables read back
set_option rv_sym.heap true in
theorem gT4 : GT4 := by
  intro V L need hO D hk r M g lv hC
  obtain ⟨bF, hB, ⟨h9, h8⟩, h18, h19, h20, h21, h23, h24, h25, h26, h27, hF⟩ := hC
  have hp := hO.fx.hp
  have hfr := hO.fr
  have h2 := hB.hsp
  have hA := hB.heap.1
  have hbF : ∀ b ∈ bF, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  unfold At
  rv_introT h2
  rv_symTH hp stop [680]
  all_goals try exact sl_nc hO (by simp only [MachineState.code_setMem, hB.code]) (by decide)
  refine hk _ _ g lv ⟨by decide, bF, ?_, ⟨⟨h9, h8⟩, h18, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine base_keep (lo := 0x120) (hi := 0x4b8) hO hB ?_ (by decide) (by decide) ?_ rfl
    · repeat refine FrameW.setMem ?_ (fw_sl hO (by decide) (by decide) (by decide))
      exact FrameW.refl _ _
    · simp only [MachineState.code_setMem]
  iterate 4 rfl
  · refine flushes_keep (lo := 0x120) (hi := 0x4b8) hO hA ?_ (by decide) (.inr (by decide)) hF hbF
    repeat refine FrameW.setMem ?_ (fw_sl hO (by decide) (by decide) (by decide))
    exact FrameW.refl _ _
  · intro c hc
    simp only [keccakCellsRust] at hc
    interval_cases c <;>
      simp (config := { decide := true }) (disch := decide) only [keccakCellLanesRust, OptUsizeAtH, sl,
        ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, BitVec.add_assoc, BitVec.reduceAdd, getMem_sl_ne,
        MachineState.getMem_setMem_eq, h18, h19, h20, h21, h23, h24, h25, h26, h27]
  · intro t _ ht
    interval_cases t <;>
      simp (config := { decide := true }) (disch := decide) only [SideTup, kSide, OptUsizeAtH, sl, keccakInRust,
        keccakOutRust, stateLanesRust, KeccakCol.len, KeccakCol.oddIn, KeccakCol.oddOut, KeccakCol.free,
        ↓reduceIte, Nat.reduceMul, Nat.reduceAdd, BitVec.add_assoc, BitVec.reduceAdd, getMem_sl_ne,
        MachineState.getMem_setMem_eq, h18, h23, h24]

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT4

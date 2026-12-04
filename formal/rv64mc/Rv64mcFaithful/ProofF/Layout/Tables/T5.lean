/-
  Rv64mcFaithful.ProofF.Layout.Tables.T5

  **T5 of `tables`** (`GT5`, labels 340 to 365): side `s`'s tuple read into the side's slots (the next side, the
  count base, the side, the `limb` closure's environment), to the cell loop's head at cell `0`.

  ## Main results

  * `gT5`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.Lemmas
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model

/-- The slots T5 stores into. -/
abbrev os5 : List Nat := [0x28, 0x568, 0x580, 0x18, 0x460, 0x60, 0x68, 0x30, 0x20]

set_option rv_sym.heap true in
theorem gT5 : GT5 := by
  intro V L need hO D s hk r M g lv hC
  obtain ⟨hs, bF, hB, ⟨⟨h9, h8⟩, h18, h24, h25, h27⟩, h10, hF, hL, hT⟩ := hC
  have hp := hO.fx.hp
  have hfr := hO.fr
  have h2 := hB.hsp
  have hA := hB.heap.1
  have hbF : ∀ b ∈ bF, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  obtain ⟨t1, t2, t3, t4⟩ := hT s le_rfl hs
  obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
  all_goals
    simp (config := { decide := true }) only [kSide, OptUsizeAtH, sl, keccakInRust, keccakOutRust, stateLanesRust,
      KeccakCol.len,
      KeccakCol.oddIn, KeccakCol.oddOut, KeccakCol.free, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at t1 t2 t3 t4
    unfold At
    have hR := And.intro h2 h10
    rv_introT hR
    rv_symTH hp stop [738]
    all_goals try (guard_target =~ noCodeAt _ _ _ = true
                   exact sl_nc hO (by simp only [MachineState.code_setMem, hB.code]) (by decide))
    refine hk _ _ g lv ⟨hs, by decide, bF, ?_, ⟨⟨h9, h8⟩, h18, h24, h25, h27⟩, rfl, ?_, ?_, ?_, ?_⟩
    · refine base_keepW hO hB (W := SW V os5) ?_ (fun x hx => (sw_within (a := 0) (n := 0) hO (by decide) x
        hx).imp_right And.left) (by simp only [MachineState.code_setMem]) rfl
      fw_tac
    · refine flushes_keepW hO hA (W := SW V os5) ?_ (by decide) (fun x hx => by
        have := sw_within (lo := 0) (hi := 0x600) (a := 0x4c0) (n := 48) hO (by decide) x hx; omega) hF hbF
      fw_tac
    · simp (config := { decide := true }) (disch := decide) only [SideSlots, kSide, OptUsizeAtH, sl,
        keccakInRust, keccakOutRust, keccakCntRust, keccakCellsRust, stateLanesRust, KeccakCol.len,
        KeccakCol.oddIn, KeccakCol.oddOut, KeccakCol.free, ↓reduceIte, Nat.reduceMul, Nat.reduceAdd,
        BitVec.add_assoc, BitVec.reduceAdd, BitVec.reduceMul, getMem_sl_ne, MachineState.getMem_setMem_eq,
        t1, t2, t3, t4, and_self]
    · refine laneTabs_keep (fun o h1 h2 => sw_out (os := os5) hO ?_ (by omega) (by simp [os5]; omega)) hL
      fw_tac
    · intro t h1 h2
      refine sideTup_keep (fun o h3 h4 => sw_out (os := os5) hO ?_ (by omega) (by simp [os5]; omega))
        (hT t (by omega) h2)
      fw_tac

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gT5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gT5

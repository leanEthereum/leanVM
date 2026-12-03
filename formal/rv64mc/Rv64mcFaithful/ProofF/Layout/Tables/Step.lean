/-
  Rv64mcFaithful.ProofF.Layout.Tables.Step

  **The loops' step of `tables`** (`GStep`, labels 366 to 368 and 337 to 339): after cell `c` of side `s`, the
  next cell, the next side, or past both loops.

  ## Main results

  * `gStep`
-/

import Rv64mcFaithful.ProofF.Layout.Tables.Lemmas
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.Tables

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model

set_option rv_sym.heap true in
theorem gStep : GStep := by
  intro V L need hO D s c k1 k2 k3 r M g lv hC
  obtain ⟨hs, hc, bF, hB, ⟨⟨h9, h8⟩, h18, h24, h25, h27⟩, h19, hF, hSS, hL, hT⟩ := hC
  have hp := hO.fx.hp
  have hfr := hO.fr
  have h2 := hB.hsp
  have h18' := hSS.1
  unfold At
  have hR := And.intro h2 (And.intro h19 h24)
  rv_introT hR
  rv_symTH hp stop [738, 680, 2332]
  · -- the side's last cell
    have hc13 : c + 1 = 13 := (ofNat_succ_eq (by simp [keccakCellsRust] at hc_1; omega) (by decide)).1 hc
    have hF' : FlushesAtH M (sl V.sp 0x4c0) (kfSide (s + 1)) bF := by
      obtain rfl : c = 12 := by omega
      rw [← kfCell_full]; exact hF
    rv_symTH hp stop [680, 2332]
    · -- past both loops
      have hs1 : s + 1 = 2 := (ofNat_eq (by omega) (by decide)).1 (h18'.symm.trans hc)
      refine k3 hc13 hs1 _ _ g lv ⟨bF, { hB with hsp := rfl }, ⟨h9, h8⟩, ?_⟩
      rw [← kfSide_two, ← hs1]; exact hF'
    · -- the next side
      have hs1 : s + 1 < 2 := by
        have : s + 1 ≠ 2 := fun e => hc (h18'.trans (by rw [e]))
        omega
      obtain rfl : s = 0 := by omega
      exact k2 hc13 hs1 _ _ g lv ⟨hs1, bF, { hB with hsp := rfl }, ⟨⟨h9, h8⟩, h18, rfl, h25, h27⟩, rfl, hF',
        hL, fun t h1 h2 => hT t (by omega) h2⟩
  · -- the next cell
    have hc1 : c + 1 < keccakCellsRust := by
      have : c + 1 ≠ 13 := fun e => hc ((ofNat_succ_eq (by simp [keccakCellsRust] at hc_1; omega)
        (by decide)).2 e)
      simp only [keccakCellsRust] at hc_1 ⊢; omega
    exact k1 hc1 _ _ g lv ⟨hs, hc1, bF, { hB with hsp := rfl }, ⟨⟨h9, h8⟩, h18, rfl, h25, h27⟩,
      (ofNat_succ_eq (by simp [keccakCellsRust] at hc1; omega) (by simp [keccakCellsRust] at hc1; omega)).2 rfl,
      hF, hSS, hL, hT⟩

end Rv64mc.ProofF.Layout.Tables

/-- info: 'Rv64mc.ProofF.Layout.Tables.gStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.Tables.gStep

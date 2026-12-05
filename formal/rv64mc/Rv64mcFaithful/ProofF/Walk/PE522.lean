/-
  Rv64mcFaithful.ProofF.Walk.PE522

  **The `Err` return** (labels 522 to 536): from `E522` (nothing left to free, the `Err` niche in the slot), the
  saves reloaded, `sp` raised by `0x620` and the `ret` to `Rets`'s `none` arm: the live set the entry's, the frame
  `walk`'s write set, the heap at drift `walkD`.

  ## Main results

  * `gE522`
-/

import Rv64mcFaithful.ProofF.Walk.P3Common
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)

set_option rv_sym.heap true in
/-- **Labels 522 to 536**: from `E522`, the epilogue and the `ret` to `Rets`. -/
theorem gE522 : GE522 := by
  intro V L need hO lv r M hE
  obtain ⟨⟨hfr, htag, hmod⟩, j, oc, hh⟩ := hE
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hfr.saved
  have hp := hO.fx.ctx.hp
  have hk := hO.hk
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have htop : V.sp + 0x620#64 = V.top := hO.fx.ctx.top
  simp only [hO.sl_eq] at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp
  all_goals try exact Layout.Frame.sl_win hO.fx.ctx (by decide)
  obtain ⟨τ, ⟨g, hA, -, -⟩, -⟩ := hh.budget
  have hperm : lv.Perm V.live := by simpa using hh.perm
  refine hk _ _ ⟨⟨⟨(Tactic.rf_get_x2 ..).trans htop, (Tactic.rf_get_x8 ..).trans s2, (Tactic.rf_get_x9 ..).trans s3,
    (Tactic.rf_get_x18 ..).trans s4, (Tactic.rf_get_x19 ..).trans s5, (Tactic.rf_get_x20 ..).trans s6,
    (Tactic.rf_get_x21 ..).trans s7, (Tactic.rf_get_x22 ..).trans s8, (Tactic.rf_get_x23 ..).trans s9,
    (Tactic.rf_get_x24 ..).trans s10, (Tactic.rf_get_x25 ..).trans s11, (Tactic.rf_get_x26 ..).trans s12,
    (Tactic.rf_get_x27 ..).trans s13⟩, hfr.frame, hfr.static, g, lv, hA,
    ⟨fun b hb _ => hperm.symm.subset hb, fun b hb hbl => absurd (hperm.subset hb) hbl⟩, hmod.2, ?_⟩, hfr.code⟩
  rw [hmod.1]
  exact ⟨hperm, htag⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.gE522' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gE522

end Rv64mc.ProofF.Walk

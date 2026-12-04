/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.BRet

  **The return of `build_layout`** (`GRet`, labels 166 to 180): from `CR` at a bound within `buildLayoutP`, the saves
  reloaded, `sp` raised by `0x240` and the `ret` to the contract's continuation with `BuildLayoutPost` under
  `HeapPost` at `buildLayoutP`.

  ## Main results

  * `gRet`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.Lemmas
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl)

set_option rv_sym.heap true in
theorem gRet : GRet := by
  intro V L need hO D hD r M g lv hC
  obtain ⟨B, h2, hsv, hheap, hres, hfr, hst, hcode⟩ := hC
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := hsv
  have hp := hO.fx.ctx.hp
  have hk := hO.hk
  have htop : V.sp + 0x240#64 = V.top := hO.fx.ctx.top
  unfold At Frame.At
  rv_introT h2
  rv_symTH hp
  all_goals try exact Frame.sl_win hO.fx.ctx (by decide)
  · exact (Tactic.rf_get_x1 ..).trans (s1.trans hO.pre.1.1.1)
  obtain ⟨hA, hperm, hB, -⟩ := hheap
  refine hk _ _ ⟨⟨⟨(Tactic.rf_get_x2 ..).trans htop, (Tactic.rf_get_x8 ..).trans s2, (Tactic.rf_get_x9 ..).trans s3,
    (Tactic.rf_get_x18 ..).trans s4, (Tactic.rf_get_x19 ..).trans s5, (Tactic.rf_get_x20 ..).trans s6,
    (Tactic.rf_get_x21 ..).trans s7, (Tactic.rf_get_x22 ..).trans s8, (Tactic.rf_get_x23 ..).trans s9,
    (Tactic.rf_get_x24 ..).trans s10, (Tactic.rf_get_x25 ..).trans s11, (Tactic.rf_get_x26 ..).trans s12,
    (Tactic.rf_get_x27 ..).trans s13⟩, fun a ha => hfr a fun hw => ha ?_,
    hst, g, lv, hA, ⟨fun b hb _ => hperm.symm.subset (List.mem_append_right _ hb), fun b hb hbl => ?_⟩, ?_⟩, hcode⟩
  · rcases hw with hw | hw
    · exact hw.heapW (fun b hb _ => hb) (by rw [htop, hO.pre.1.1.2])
    · exact .inr (.inl hw)
  · rcases List.mem_append.1 (hperm.subset hb) with h | h
    · have := (hB b h).2; simp only [Hole.stop] at this ⊢; omega
    · exact absurd h hbl
  · rcases hres with ⟨l, hl, hne, hL⟩ | ⟨hn, htag, hw, rfl⟩
    · exact .inl ⟨l, B, hl, hne, hL, hperm, fun b hb => (hB b hb).1⟩
    · exact .inr ⟨hn, htag, hw, by simpa using hperm⟩

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gRet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gRet

/-
  Rv64mcFaithful.ProofF.Walk.PE488

  **`E488`** (labels 488 to 497): the halves' buffer (capacity `4` in `s0`, pointer in `s5`) freed, to `E498`.

  ## Main results

  * `gE488`
-/

import Rv64mcFaithful.ProofF.Walk.PECommon

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK layout_move)

set_option rv_sym.heap true in
/-- **Labels 488 to 497**: from `E488`, the halves freed, to `E498`. -/
theorem gE488 : GE488 := by
  intro V L need hO hK bA bR bL bH lv r M hE
  obtain ⟨hfin, hann, hrows, ⟨l, hl⟩, ⟨h8, hbuf⟩, ⟨e25, e20⟩, j, oc, hh⟩ := hE
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  have hAW : Cut.allocW V.env = 0xa0002008#64 := by simp only [Cut.allocW, hae]; rfl
  rw [hAW] at e25 e20
  have hbH : bH = [(⟨(r .x21).toNat, alignSize (16 * 4)⟩ : Hole)] := buf_blk hbuf (by decide) (by decide)
  subst hbH
  have hbl := pe_mem hh (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨(r .x21).toNat, alignSize (16 * 4)⟩
  have hR : r .x2 = V.sp ∧ r .x8 = 4#64 ∧ r .x25 = 0xa0002008#64 ∧ r .x20 = 0xa0002010#64 :=
    ⟨hfin.fr.sp.trans hO.sp_eq, h8, e25, e20⟩
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have hst := hfin.fr.static
  unfold At Layout.Frame.At
  rv_introT hR
  rv_symTH hp stop [996] with [hL, hnD] using [hFree]
  · refine freePre_intro hA hbl ?_ ?_ ?_ ?_ <;> simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · rfl
  obtain ⟨f1, ⟨lv', hh'⟩, hk, hb⟩ := pe_free hO hfin hh (List.Perm.refl _) hA hτ hbu
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]) (by simp only [updReg_apply, reduceCtorEq,
      ite_false, Tactic.rf]) (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl) hret1_14 hret1_16 hret1_15 hret1_17
  refine hK bA bR bL lv' _ _ ⟨f1 _ (Tactic.rf_get_x2 ..), ?_, ?_, ⟨l, layout_move hl (pe_wk hO hk (by decide))
    hb.right⟩, ⟨?_, ?_⟩, j, oc, hh'⟩
  · rw [Tactic.rf_get_x26, Tactic.rf_get_x27]; exact hann
  · rw [Tactic.rf_get_x24]; exact hrows
  · rw [Tactic.rf_get_x25, hAW]
  · rw [Tactic.rf_get_x20, hAW]; rfl

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.gE488' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gE488

end Rv64mc.ProofF.Walk

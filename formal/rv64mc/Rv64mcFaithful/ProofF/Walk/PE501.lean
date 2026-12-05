/-
  Rv64mcFaithful.ProofF.Walk.PE501

  **`E501` and `E511`** (labels 501 to 521): `table_rows`' buffer (48 bytes, in `s8`) freed, the announced buffer's
  capacity (`s11`, eight) tested, and the announced buffer (in `s10`) freed through the allocator's static
  (`ALLOCATOR_1`, labels 512 and 513), to `E522`.

  ## Main results

  * `gE511`, `gE501`
-/

import Rv64mcFaithful.ProofF.Walk.PECommon

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)

set_option rv_sym.heap true in
/-- **Labels 511 to 521**: from `E511`, the announced buffer freed, to `E522`. -/
theorem gE511 : GE511 := by
  intro V L need hO hK bA lv r M hE
  obtain ⟨hfin, ⟨h27, hbuf⟩, j, oc, hh⟩ := hE
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hA1 := hO.fx.hA1
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  have hbA : bA = [(⟨(r .x26).toNat, alignSize (16 * 8)⟩ : Hole)] := buf_blk hbuf (by decide) (by decide)
  subst hbA
  have hbl := pe_mem hh (List.mem_singleton_self _)
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨(r .x26).toNat, alignSize (16 * 8)⟩
  have hR : r .x2 = V.sp ∧ r .x27 = 8#64 := ⟨hfin.fr.sp.trans hO.sp_eq, h27⟩
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have hst := hfin.fr.static
  unfold At Layout.Frame.At
  rv_introT hR
  rv_symTH hp stop [1044] with [hL, hnD, hA1] using [hFree]
  · refine freePre_intro hA hbl ?_ ?_ ?_ ?_ <;> simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · rw [hA1]; rfl
    · rfl
  obtain ⟨f1, ⟨lv', hh'⟩, -, -⟩ := pe_free (rest := []) hO hfin hh (List.Perm.refl _) hA hτ hbu
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hA1]; rfl)
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl) hret1_14 hret1_16 hret1_15 hret1_17
  rw [hA1]
  exact hK lv' _ _ ⟨f1 _ (Tactic.rf_get_x2 ..), j, oc, hh'⟩

set_option rv_sym.heap true in
/-- **Labels 501 to 510**: from `E501`, `table_rows` freed, the announced buffer's capacity (eight) tested, to
`E511`. -/
theorem gE501 : GE501 := by
  intro V L need hO hK _ bA bR lv r M hE
  obtain ⟨hfin, ⟨h27, hbuf⟩, hrows, ⟨e25, e20⟩, j, oc, hh⟩ := hE
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  have hAW : Cut.allocW V.env = 0xa0002008#64 := by simp only [Cut.allocW, hae]; rfl
  rw [hAW] at e25 e20
  have hbR : bR = [(⟨(r .x24).toNat, alignSize (48 * 1)⟩ : Hole)] := buf_blk hrows (by decide) (by decide)
  subst hbR
  have hbl := pe_mem hh (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨(r .x24).toNat, alignSize (48 * 1)⟩
  have hR : r .x2 = V.sp ∧ r .x27 = 8#64 ∧ r .x25 = 0xa0002008#64 ∧ r .x20 = 0xa0002010#64 :=
    ⟨hfin.fr.sp.trans hO.sp_eq, h27, e25, e20⟩
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have hst := hfin.fr.static
  unfold At Layout.Frame.At
  rv_introT hR
  rv_symTH hp stop [1022, 1044] with [hL, hnD] using [hFree]
  · refine freePre_intro hA hbl ?_ ?_ ?_ ?_ <;> simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    rfl
  obtain ⟨f1, ⟨lv', hh'⟩, -, -⟩ := pe_free hO hfin hh (List.Perm.refl _) hA hτ hbu
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rfl) hret1_14 hret1_16 hret1_15 hret1_17
  refine hK bA lv' _ _ ⟨f1 _ (Tactic.rf_get_x2 ..), ?_, j, oc, hh'⟩
  rw [Tactic.rf_get_x26, Tactic.rf_get_x27]
  exact ⟨rfl, hbuf⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.gE511' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gE511

/-- info: 'Rv64mc.ProofF.Walk.gE501' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gE501

end Rv64mc.ProofF.Walk

/-
  Rv64mcFaithful.ProofF.Walk.PE477

  **`E477` and `E479`** (labels 477 to 487): the OOD point's buffer (capacity at `sp + 0xa0`, pointer at `sp + 0x98`)
  freed where its capacity is not zero, to `E488`.

  ## Main results

  * `gE479`, `gE477`
-/

import Rv64mcFaithful.ProofF.Walk.PECommon

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK layout_move)

set_option rv_sym.heap true in
/-- **Labels 479 to 487**: from `E479`, the OOD point freed, to `E488`. -/
theorem gE479 : GE479 := by
  intro V L need hO hK bA bR bL bH bO lv r M hE
  obtain ⟨⟨⟨hfin, hann, ⟨l, hl⟩, hhv, ⟨e25, e20⟩, ⟨c, o1, o2, o3⟩⟩, hrows, j, oc, hh⟩, e13, n13⟩ := hE
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  have hAW : Cut.allocW V.env = 0xa0002008#64 := by simp only [Cut.allocW, hae]; rfl
  rw [hAW] at e25 e20
  rw [o1] at e13
  have hc0 : c ≠ 0 := fun h => n13 (by rw [e13, h])
  rw [hO.sl_eq] at o1 o3
  have hbO : bO = [(⟨(M.getMem (V.sp + 152#64)).toNat, alignSize (16 * c)⟩ : Hole)] := buf_blk o3 (by decide) hc0
  subst hbO
  have hsh : alignSize (BitVec.ofNat 64 c <<< 4).toNat = alignSize (16 * c) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; congr 1; omega
  have hbl := pe_mem hh (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨(M.getMem (V.sp + 152#64)).toNat, alignSize (16 * c)⟩
  have hR : r .x2 = V.sp ∧ r .x13 = BitVec.ofNat 64 c ∧ r .x25 = 0xa0002008#64 ∧ r .x20 = 0xa0002010#64 :=
    ⟨hfin.fr.sp.trans hO.sp_eq, e13, e25, e20⟩
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have hst := hfin.fr.static
  unfold At Layout.Frame.At
  rv_introT hR
  rv_symTH hp stop [976] with [hL, hnD] using [hFree]
  · refine freePre_intro hA hbl ?_ ?_ ?_ ?_ <;> simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    exact hsh
  obtain ⟨f1, ⟨lv', hh'⟩, hk, hb⟩ := pe_free hO hfin hh (List.Perm.refl _) hA hτ hbu
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]) (by simp only [updReg_apply, reduceCtorEq,
      ite_false, Tactic.rf]) (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact hsh) hret1_14 hret1_16 hret1_15
    hret1_17
  refine hK bA bR bL bH lv' _ _ ⟨f1 _ (Tactic.rf_get_x2 ..), ?_, ?_, ⟨l, layout_move hl (pe_wk hO hk (by decide))
    hb.left.right⟩, ?_, ⟨?_, ?_⟩, j, oc, hh'⟩
  · rw [Tactic.rf_get_x26, Tactic.rf_get_x27]; exact hann
  · rw [Tactic.rf_get_x24]; exact hrows
  · rw [Tactic.rf_get_x21, Tactic.rf_get_x8]; exact hhv
  · rw [Tactic.rf_get_x25, hAW]
  · rw [Tactic.rf_get_x20, hAW]; rfl

set_option rv_sym.heap true in
/-- **Labels 477 and 478**: from `E477`, the OOD point's capacity tested; zero to `E488`, else to `E479`. -/
theorem gE477 : GE477 := by
  intro V L need hO hK bA bR bL bH bO lv r M hE
  have h479 := gE479 V L need hO hK bA bR bL bH bO
  obtain ⟨⟨hfin, hann, hlay, hhv, ⟨e25, e20⟩, ⟨c, o1, o2, o3⟩⟩, hrows, j, oc, hh⟩ := hE
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have h2 : r .x2 = V.sp := hfin.fr.sp.trans hO.sp_eq
  have o1' := o1
  rw [hO.sl_eq] at o1'
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [958, 976] with [hL]
  · -- the capacity zero: nothing to free
    have hc : c = 0 := by
      have := congrArg BitVec.toNat (o1'.symm.trans hc)
      rw [BitVec.toNat_ofNat] at this; simp at this; omega
    subst hc
    have hbO : bO = [] := BufH.zero (by simpa using o3)
    subst hbO
    refine hK bA bR bL bH lv _ M ⟨pe_fin hO hfin (Tactic.rf_get_x2 ..), ?_, ?_, hlay, ?_, ⟨?_, ?_⟩, j, oc,
      by simpa using hh⟩
    · rw [Tactic.rf_get_x26, Tactic.rf_get_x27]; exact hann
    · rw [Tactic.rf_get_x24]; exact hrows
    · rw [Tactic.rf_get_x21, Tactic.rf_get_x8]; exact hhv
    · rw [Tactic.rf_get_x25]; exact e25
    · rw [Tactic.rf_get_x20]; exact e20
  · refine h479 lv _ M ⟨⟨⟨pe_fin hO hfin (Tactic.rf_get_x2 ..), ?_, hlay, ?_, ⟨?_, ?_⟩, ⟨c, o1, o2, o3⟩⟩, ?_, j, oc,
      hh⟩, ?_, ?_⟩
    · rw [Tactic.rf_get_x26, Tactic.rf_get_x27]; exact hann
    · rw [Tactic.rf_get_x21, Tactic.rf_get_x8]; exact hhv
    · rw [Tactic.rf_get_x25]; exact e25
    · rw [Tactic.rf_get_x20]; exact e20
    · rw [Tactic.rf_get_x24]; exact hrows
    · rw [Tactic.rf_get_x13, hO.sl_eq]
    · rw [Tactic.rf_get_x13]; exact hc

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.gE479' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gE479

/-- info: 'Rv64mc.ProofF.Walk.gE477' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gE477

end Rv64mc.ProofF.Walk

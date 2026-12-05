/-
  Rv64mcFaithful.ProofF.Walk.PL1079B

  **`E1079`'s frees of plain buffers** (labels 1085 to 1117): `xi`'s powers' buffer (capacity at `sp + 0x2f8`,
  pointer copied at `sp + 0x68`), `bytecode_point`'s (capacity at `0x298`, pointer at `0x2a0`) and the bus point's
  (capacity at `0x2b0`, pointer copied at `0x60`), each freed where its capacity is not zero, to label 1118.

  ## Main results

  * `pl1085`, `pl1096`, `pl1107`
-/

import Rv64mcFaithful.ProofF.Walk.PL1079S

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK)

variable {V : Ent} {L : Link} {need : Nat}

set_option rv_sym.heap true in
/-- **Labels 1085 to 1095**: `xi`'s powers' buffer freed where its capacity is not zero, to label 1096. -/
theorem pl1085 (hO : Ok V L need) (hK : plK1096 V) : plK1085 V := by
  intro k w lv r M h
  obtain ⟨j, oc, hh⟩ := h.heap
  obtain ⟨hv, hrest⟩ := h.f
  obtain ⟨cap, ptr, hc0, hc8, hclt, hpw, hbuf⟩ := pvec_buf hv
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  have hfin := h.fin
  have eC : M.getMem (V.sp + 760#64) = BitVec.ofNat 64 cap := by
    rw [← hc0, ← hO.sl_eq]; simp [GenF.Layouts.Vec.cap]
  have eP : M.getMem (V.sp + 104#64) = ptr := by
    rw [← hO.sl_eq (o := 0x68), h.ptrs.2.2, ← hc8, hO.sl_eq, hO.sl_eq, BitVec.add_assoc]; rfl
  simp only [GenF.Layouts.E.byteSize] at hbuf hpw
  have hsh : alignSize (BitVec.ofNat 64 cap <<< 4).toNat = alignSize (16 * cap) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; congr 1; omega
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨ptr.toNat, alignSize (16 * cap)⟩
  have hAW : Cut.allocW V.env = 0xa0002008#64 := by simp only [Cut.allocW, hae]; rfl
  have hR : r .x2 = V.sp ∧ r .x25 = 0xa0002008#64 ∧ r .x20 = 0xa0002010#64 :=
    ⟨hfin.fr.sp.trans hO.sp_eq, h.rg.2.1.trans hAW, by rw [h.rg.1, hAW]; rfl⟩
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have hst := hfin.fr.static
  have hpos : cap ≠ 0 → k.bX = [⟨ptr.toNat, alignSize (16 * cap)⟩] := fun hc => buf_blk hbuf (by decide) hc
  have hc0' : M.getMem (V.sp + 760#64) ≠ 0#64 → cap ≠ 0 := fun hc e => hc (by rw [eC, e])
  unfold At Layout.Frame.At
  rv_introT hR
  rv_symTH hp stop [2192] with [hL, hnD, eC, eP] using [hFree]
  · -- the capacity zero: nothing freed
    have hc' : cap = 0 := by
      have := congrArg BitVec.toNat (eC.symm.trans hc)
      rw [BitVec.toNat_ofNat] at this; simp at this; omega
    subst hc'
    have hb : k.bX = [] := BufH.zero (by simpa using hbuf)
    exact hK k w _ _ _ (plS_mono (plS_regs hO h (Tactic.rf_get_x2 ..) (Tactic.rf_get_x18 ..)
      ((Tactic.rf_get_x20 ..).trans hR_3.symm) ((Tactic.rf_get_x25 ..).trans hR_2.symm) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x8 ..))
      (by rw [hb]; exact List.Perm.refl _) fun _ => hrest)
  · have hb := hpos (hc0' hc)
    refine freePre_intro hA (pe_mem hh (by simp [hb])) ?_ ?_ ?_ ?_ <;>
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · rw [eP]
    · rw [eC, hsh]
  · have hb := hpos (hc0' hc)
    refine Exists.elim (plS_free (bs := w.b2 ++ w.b3 ++ w.b4 ++ w.b5)
      (b := (⟨ptr.toNat, alignSize (16 * cap)⟩ : Hole)) (F' := plF1096 V w) hO h hh
      (by rw [hb]; exact pe_perm fun a => by simp only [List.count_append, List.count_cons, List.count_nil]; omega)
      hA hτ hbu
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [eP])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [eC, hsh]) hret1_14 hret1_16
      hret1_15 hret1_17 (fun M' hk hb => plF1096_move hO hrest hk hb) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x18 ..)
      ((Tactic.rf_get_x20 ..).trans hR_3.symm) ((Tactic.rf_get_x25 ..).trans hR_2.symm) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x8 ..))
      fun lv' hS' => hK k w _ _ _ hS'

set_option rv_sym.heap true in
/-- **Labels 1096 to 1106**: `bytecode_point`'s buffer freed where its capacity is not zero, to label 1107. -/
theorem pl1096 (hO : Ok V L need) (hK : plK1107 V) : plK1096 V := by
  intro k w lv r M h
  obtain ⟨j, oc, hh⟩ := h.heap
  obtain ⟨hv, hrest⟩ := h.f
  obtain ⟨cap, ptr, hc0, hc8, hclt, hpw, hbuf⟩ := pvec_buf hv
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  have hfin := h.fin
  have eC : M.getMem (V.sp + 664#64) = BitVec.ofNat 64 cap := by
    rw [← hc0, ← hO.sl_eq]; simp [GenF.Layouts.Vec.cap]
  have eP : M.getMem (V.sp + 672#64) = ptr := by
    rw [← hc8, hO.sl_eq, BitVec.add_assoc]; rfl
  simp only [GenF.Layouts.E.byteSize] at hbuf hpw
  have hsh : alignSize (BitVec.ofNat 64 cap <<< 4).toNat = alignSize (16 * cap) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; congr 1; omega
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨ptr.toNat, alignSize (16 * cap)⟩
  have hAW : Cut.allocW V.env = 0xa0002008#64 := by simp only [Cut.allocW, hae]; rfl
  have hR : r .x2 = V.sp ∧ r .x25 = 0xa0002008#64 ∧ r .x20 = 0xa0002010#64 :=
    ⟨hfin.fr.sp.trans hO.sp_eq, h.rg.2.1.trans hAW, by rw [h.rg.1, hAW]; rfl⟩
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have hst := hfin.fr.static
  have hpos : cap ≠ 0 → w.b2 = [⟨ptr.toNat, alignSize (16 * cap)⟩] := fun hc => buf_blk hbuf (by decide) hc
  have hc0' : M.getMem (V.sp + 664#64) ≠ 0#64 → cap ≠ 0 := fun hc e => hc (by rw [eC, e])
  unfold At Layout.Frame.At
  rv_introT hR
  rv_symTH hp stop [2214] with [hL, hnD, eC, eP] using [hFree]
  · -- the capacity zero: nothing freed
    have hc' : cap = 0 := by
      have := congrArg BitVec.toNat (eC.symm.trans hc)
      rw [BitVec.toNat_ofNat] at this; simp at this; omega
    subst hc'
    have hb : w.b2 = [] := BufH.zero (by simpa using hbuf)
    exact hK k w _ _ _ (plS_mono (plS_regs hO h (Tactic.rf_get_x2 ..) (Tactic.rf_get_x18 ..)
      ((Tactic.rf_get_x20 ..).trans hR_3.symm) ((Tactic.rf_get_x25 ..).trans hR_2.symm) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x8 ..))
      (by rw [hb]; exact List.Perm.refl _) fun _ => hrest)
  · have hb := hpos (hc0' hc)
    refine freePre_intro hA (pe_mem hh (by simp [hb])) ?_ ?_ ?_ ?_ <;>
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · rw [eP]
    · rw [eC, hsh]
  · have hb := hpos (hc0' hc)
    refine Exists.elim (plS_free (bs := w.b3 ++ w.b4 ++ w.b5)
      (b := (⟨ptr.toNat, alignSize (16 * cap)⟩ : Hole)) (F' := plF1107 V w) hO h hh
      (by rw [hb]; exact pe_perm fun a => by simp only [List.count_append, List.count_cons, List.count_nil]; omega)
      hA hτ hbu
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [eP])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [eC, hsh]) hret1_14 hret1_16
      hret1_15 hret1_17 (fun M' hk hb => plF1107_move hO hrest hk hb) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x18 ..)
      ((Tactic.rf_get_x20 ..).trans hR_3.symm) ((Tactic.rf_get_x25 ..).trans hR_2.symm) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x8 ..))
      fun lv' hS' => hK k w _ _ _ hS'

set_option rv_sym.heap true in
/-- **Labels 1107 to 1117**: the bus point's buffer freed where its capacity is not zero, to label 1118. -/
theorem pl1107 (hO : Ok V L need) (hK : plK1118 V) : plK1107 V := by
  intro k w lv r M h
  obtain ⟨j, oc, hh⟩ := h.heap
  obtain ⟨hv, hrest⟩ := h.f
  obtain ⟨cap, ptr, hc0, hc8, hclt, hpw, hbuf⟩ := pvec_buf hv
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  have hfin := h.fin
  have eC : M.getMem (V.sp + 688#64) = BitVec.ofNat 64 cap := by
    rw [← hc0, ← hO.sl_eq]; simp [GenF.Layouts.Vec.cap]
  have eP : M.getMem (V.sp + 96#64) = ptr := by
    rw [← hO.sl_eq (o := 0x60), h.ptrs.2.1, ← hc8, hO.sl_eq, hO.sl_eq, BitVec.add_assoc]; rfl
  simp only [GenF.Layouts.E.byteSize] at hbuf hpw
  have hsh : alignSize (BitVec.ofNat 64 cap <<< 4).toNat = alignSize (16 * cap) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; congr 1; omega
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨ptr.toNat, alignSize (16 * cap)⟩
  have hAW : Cut.allocW V.env = 0xa0002008#64 := by simp only [Cut.allocW, hae]; rfl
  have hR : r .x2 = V.sp ∧ r .x25 = 0xa0002008#64 ∧ r .x20 = 0xa0002010#64 :=
    ⟨hfin.fr.sp.trans hO.sp_eq, h.rg.2.1.trans hAW, by rw [h.rg.1, hAW]; rfl⟩
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have hst := hfin.fr.static
  have hpos : cap ≠ 0 → w.b3 = [⟨ptr.toNat, alignSize (16 * cap)⟩] := fun hc => buf_blk hbuf (by decide) hc
  have hc0' : M.getMem (V.sp + 688#64) ≠ 0#64 → cap ≠ 0 := fun hc e => hc (by rw [eC, e])
  unfold At Layout.Frame.At
  rv_introT hR
  rv_symTH hp stop [2236] with [hL, hnD, eC, eP] using [hFree]
  · -- the capacity zero: nothing freed
    have hc' : cap = 0 := by
      have := congrArg BitVec.toNat (eC.symm.trans hc)
      rw [BitVec.toNat_ofNat] at this; simp at this; omega
    subst hc'
    have hb : w.b3 = [] := BufH.zero (by simpa using hbuf)
    exact hK k w _ _ _ (plS_mono (plS_regs hO h (Tactic.rf_get_x2 ..) (Tactic.rf_get_x18 ..)
      ((Tactic.rf_get_x20 ..).trans hR_3.symm) ((Tactic.rf_get_x25 ..).trans hR_2.symm) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x8 ..))
      (by rw [hb]; exact List.Perm.refl _) fun _ => hrest)
  · have hb := hpos (hc0' hc)
    refine freePre_intro hA (pe_mem hh (by simp [hb])) ?_ ?_ ?_ ?_ <;>
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · rw [eP]
    · rw [eC, hsh]
  · have hb := hpos (hc0' hc)
    refine Exists.elim (plS_free (bs := w.b4 ++ w.b5)
      (b := (⟨ptr.toNat, alignSize (16 * cap)⟩ : Hole)) (F' := plF1118 V w) hO h hh
      (by rw [hb]; exact pe_perm fun a => by simp only [List.count_append, List.count_cons, List.count_nil]; omega)
      hA hτ hbu
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [eP])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [eC, hsh]) hret1_14 hret1_16
      hret1_15 hret1_17 (fun M' hk hb => plF1118_move hO hrest hk hb) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x18 ..)
      ((Tactic.rf_get_x20 ..).trans hR_3.symm) ((Tactic.rf_get_x25 ..).trans hR_2.symm) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x8 ..))
      fun lv' hS' => hK k w _ _ _ hS'

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.pl1085' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pl1085

/-- info: 'Rv64mc.ProofF.Walk.pl1096' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pl1096

/-- info: 'Rv64mc.ProofF.Walk.pl1107' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pl1107

end Rv64mc.ProofF.Walk

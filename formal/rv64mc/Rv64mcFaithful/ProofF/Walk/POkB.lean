/-
  Rv64mcFaithful.ProofF.Walk.POkB

  **The `Ok` return's first segments** (labels 1197 to 1235): from `COk`, `xi`'s powers' buffer freed where its
  capacity is not zero (1204), the bus point's (1216), the forms dropped (`drop_glue::<Vec<Vec<Form>>>`, 1223), the
  totals' buffer freed (1231). Each segment moves from one stage (`StageOk`) to the next.

  ## Main results

  * `pok1224`, `pok1221`, `pok1209`, `pok1197`
-/

import Rv64mcFaithful.ProofF.Walk.POkCommon
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK)
open Rv64mc.ProofF.Layout (addN)
open Rv64mc.ProofF.Layout.DropBridge (vvB_perm vvOk_of ofNat_toNat)

variable {V : Ent} {L : Link} {need : Nat}

/-- The register file after the executor's updates, read at a register. -/
local macro "pok_rf" : tactic => `(tactic| simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])

set_option rv_sym.heap true in
/-- **Labels 1224 to 1235**: the totals' buffer freed where its capacity is not zero, to label 1236. -/
theorem pok1224 (hO : Ok V L need) (hK : pokK1236 V) : pokK1224 V := by
  intro bS bT bH bL bA lv r M h
  obtain ⟨j, oc, hh⟩ := h.heap
  obtain ⟨⟨xs, hv, h40⟩, hrest⟩ := h.f
  obtain ⟨cap, ptr, hc0, hc8, hclt, hpw, hbuf⟩ := pvec_buf hv
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  have eC : M.getMem (V.sp + 736#64) = BitVec.ofNat 64 cap := by
    rw [← hc0, ← hO.sl_eq]; simp [GenF.Layouts.Vec.cap]
  have eP : M.getMem (V.sp + 64#64) = ptr := by
    rw [← hO.sl_eq, h40, ← hc8, addN]; rfl
  simp only [GenF.Layouts.E.byteSize] at hbuf hpw
  have hsh : alignSize (BitVec.ofNat 64 cap <<< 4).toNat = alignSize (16 * cap) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; congr 1; omega
  have hpos : cap ≠ 0 → bT = [⟨ptr.toNat, alignSize (16 * cap)⟩] := fun hc => buf_blk hbuf (by decide) hc
  have hc0' : M.getMem (V.sp + 736#64) ≠ 0#64 → cap ≠ 0 := fun hc e => hc (by rw [eC, e])
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨ptr.toNat, alignSize (16 * cap)⟩
  have h232 : M.getMem (V.sp + 232#64) = 0xa0002008#64 := by
    rw [← hO.sl_eq, h.alloc.1, Cut.allocW, hae]; rfl
  have h240 : M.getMem (V.sp + 240#64) = 0xa0002010#64 := by
    rw [← hO.sl_eq, h.alloc.2, Cut.allocW, hae]; rfl
  have h2 : r .x2 = V.sp := h.fr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after h.fr.code
  have hst := h.fr.static
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [2472] with [hL, hnD, h232, h240, eC, eP] using [hFree]
  · -- the capacity zero: nothing freed
    have hc' : cap = 0 := by
      have := congrArg BitVec.toNat (eC.symm.trans hc)
      rw [BitVec.toNat_ofNat] at this; simp at this; omega
    subst hc'
    have hb0 : bT = [] := BufH.zero (by simpa using hbuf)
    subst hb0
    exact hK _ _ _ _ _ _ _ (pokS_mono (pokS_regs hO h (Tactic.rf_get_x2 ..)) (by simp) fun hf => hf.2)
  all_goals
    have hb0 := hpos (hc0' hc)
    subst hb0
    have hbl := pe_mem hh (List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _)))
  · refine freePre_intro hA hbl ?_ ?_ ?_ ?_ <;> pok_rf
    · rw [h240]
    · rw [eP]
    · rw [eC, hsh]
  all_goals
    have hm : MachineState.getMem m1 (V.sp + 232#64) = 2684362760#64 :=
      (pok_slot hO hA hbl (by pok_rf) (by pok_rf; rw [h240]) (by pok_rf; rw [eP]) (by pok_rf; rw [eC, hsh])
        hret1_14 hret1_16 (by rw [hO.sl_toNat (o := 232) (by decide)]; omega)).trans h232
    rw [hm]
  all_goals try exact hWs.alloc (a := 2684362760#64) (by omega) (by rw [hae]; decide) (by rw [hae]; decide)
  all_goals try decide
  all_goals try exact (hWs.after hret1_17).noCodeAt
                        (hWs.alloc (a := 2684362760#64) (by omega) (by rw [hae]; decide) (by rw [hae]; decide))
                        (by decide)
  exact Exists.elim (pokS_free (bs := bH ++ (bL ++ bA)) hO h hh List.perm_append_comm hA hτ hbu
    (by pok_rf) (by pok_rf; rw [h240]) (by pok_rf; rw [eP]) (by pok_rf; rw [eC, hsh]) hret1_14 hret1_16 hret1_15
    hret1_17 (fun _ hk hb => hvOk_move hO hk hb hrest) (Tactic.rf_get_x2 ..)) fun lv' hS' => hK _ _ _ _ _ _ _ hS'

set_option rv_sym.heap true in
/-- **Labels 1221 to 1223**: the forms at `sp + 0x2c8` dropped, to label 1224. -/
theorem pok1221 (hO : Ok V L need) (hK : pokK1224 V) : pokK1221 V := by
  intro bS bF bT bH bL bA lv r M h
  obtain ⟨j, oc, hh⟩ := h.heap
  obtain ⟨⟨fs, hv⟩, hrest⟩ := h.f
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  rw [hO.sl_eq] at hv
  have ea : (V.sp + 712#64).toNat = V.sp.toNat + 712 := hO.sl_toNat (o := 712) (by decide)
  have hB := vvB_perm (ofNat_toNat _) hv
  obtain ⟨hnd, hsub⟩ := pe_sub (rest := bS ++ (bT ++ (bH ++ (bL ++ bA)))) hh
    (pe_perm fun a => by simp only [List.count_append]; omega) hB
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nV, hDV, hnV⟩ := hO.callees.dropVVF
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after h.fr.code
  have hst := h.fr.static
  have h2 : r .x2 = V.sp := h.fr.sp.trans hO.sp_eq
  -- the drop's precondition at this call, proved once
  have hDrop := (hDV lv (Drop.VecVecForm.vvB M (V.sp + 712#64).toNat) τ).mono_pre
    (Pre' := fun regs m => regs .x10 = V.sp + 712#64 ∧ regs .x2 = V.sp ∧ m = M) fun regs m ⟨h10, h2', hm⟩ => by
      subst hm
      unfold Drop.VecVecForm.DropPre Drop.VecVecForm.HdrAt
      rw [h10, h2']
      refine ⟨⟨⟨?_, .inl ⟨?_, ?_⟩⟩, vvOk_of (ofNat_toNat _) hv, hnd, fun b hb => hb⟩, g, hA, hsub,
        hτ⟩ <;> rw [ea] <;> omega
  clear hDV
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [2448] with [hL, hnV] using [hDrop]
  obtain ⟨g', live', hA1, hrel, hD⟩ := hret1_16
  exact Exists.elim (pokS_drop (bs := bT ++ (bH ++ (bL ++ bA))) hO h hh List.perm_append_comm hB hA hτ hbu
    (by pok_rf) hret1_14 hA1 hrel hD hret1_15 hret1_17 (fun _ hk hb => totOk_move hO hk hb hrest)
    (Tactic.rf_get_x2 ..)) fun lv' hS' => hK _ _ _ _ _ _ _ _ hS'

set_option rv_sym.heap true in
/-- **Labels 1209 to 1220**: the bus point's buffer freed where its capacity is not zero, to label 1221. -/
theorem pok1209 (hO : Ok V L need) (hK : pokK1221 V) : pokK1209 V := by
  intro bS bQ bF bT bH bL bA lv r M h
  obtain ⟨j, oc, hh⟩ := h.heap
  obtain ⟨⟨xs, hv, h60⟩, hrest⟩ := h.f
  obtain ⟨cap, ptr, hc0, hc8, hclt, hpw, hbuf⟩ := pvec_buf hv
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  have eC : M.getMem (V.sp + 688#64) = BitVec.ofNat 64 cap := by
    rw [← hc0, ← hO.sl_eq]; simp [GenF.Layouts.Vec.cap]
  have eP : M.getMem (V.sp + 96#64) = ptr := by
    rw [← hO.sl_eq, h60, ← hc8, addN]; rfl
  simp only [GenF.Layouts.E.byteSize] at hbuf hpw
  have hsh : alignSize (BitVec.ofNat 64 cap <<< 4).toNat = alignSize (16 * cap) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; congr 1; omega
  have hpos : cap ≠ 0 → bQ = [⟨ptr.toNat, alignSize (16 * cap)⟩] := fun hc => buf_blk hbuf (by decide) hc
  have hc0' : M.getMem (V.sp + 688#64) ≠ 0#64 → cap ≠ 0 := fun hc e => hc (by rw [eC, e])
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨ptr.toNat, alignSize (16 * cap)⟩
  have h232 : M.getMem (V.sp + 232#64) = 0xa0002008#64 := by
    rw [← hO.sl_eq, h.alloc.1, Cut.allocW, hae]; rfl
  have h240 : M.getMem (V.sp + 240#64) = 0xa0002010#64 := by
    rw [← hO.sl_eq, h.alloc.2, Cut.allocW, hae]; rfl
  have h2 : r .x2 = V.sp := h.fr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after h.fr.code
  have hst := h.fr.static
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [2442] with [hL, hnD, h232, h240, eC, eP] using [hFree]
  · -- the capacity zero: nothing freed
    have hc' : cap = 0 := by
      have := congrArg BitVec.toNat (eC.symm.trans hc)
      rw [BitVec.toNat_ofNat] at this; simp at this; omega
    subst hc'
    have hb0 : bQ = [] := BufH.zero (by simpa using hbuf)
    subst hb0
    exact hK _ _ _ _ _ _ _ _ _ (pokS_mono (pokS_regs hO h (Tactic.rf_get_x2 ..)) (by simp) fun hf => hf.2)
  all_goals
    have hb0 := hpos (hc0' hc)
    subst hb0
    have hbl := pe_mem hh (List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _)))
  · refine freePre_intro hA hbl ?_ ?_ ?_ ?_ <;> pok_rf
    · rw [h240]
    · rw [eP]
    · rw [eC, hsh]
  all_goals
    have hm : MachineState.getMem m1 (V.sp + 232#64) = 2684362760#64 :=
      (pok_slot hO hA hbl (by pok_rf) (by pok_rf; rw [h240]) (by pok_rf; rw [eP]) (by pok_rf; rw [eC, hsh])
        hret1_14 hret1_16 (by rw [hO.sl_toNat (o := 232) (by decide)]; omega)).trans h232
    rw [hm]
  all_goals try exact hWs.alloc (a := 2684362760#64) (by omega) (by rw [hae]; decide) (by rw [hae]; decide)
  all_goals try decide
  all_goals try exact (hWs.after hret1_17).noCodeAt
                        (hWs.alloc (a := 2684362760#64) (by omega) (by rw [hae]; decide) (by rw [hae]; decide))
                        (by decide)
  exact Exists.elim (pokS_free (bs := bF ++ (bT ++ (bH ++ (bL ++ bA)))) hO h hh List.perm_append_comm hA hτ hbu
    (by pok_rf) (by pok_rf; rw [h240]) (by pok_rf; rw [eP]) (by pok_rf; rw [eC, hsh]) hret1_14 hret1_16 hret1_15
    hret1_17 (fun _ hk hb => fmOk_move hO hk hb hrest) (Tactic.rf_get_x2 ..)) fun lv' hS' => hK _ _ _ _ _ _ _ _ _ hS'

set_option rv_sym.heap true in
/-- **Labels 1197 to 1208**: from `COk`, `xi`'s powers' buffer freed where its capacity is not zero, to label
1209. -/
theorem pok1197 (hO : Ok V L need) (hK : pokK1209 V) : KOk V := by
  intro k bS bT bF bQ lv r M hC
  obtain ⟨hfr, hmod, hal, ⟨xs, hv, h68⟩, htot, hforms, hbus, hhv, hlay, hann, j0, oc0, hh0⟩ := hC
  have h : StageOk V bS (k.bX ++ (bQ ++ (bF ++ (bT ++ (k.bH ++ (k.bL ++ k.bA))))))
      (QOk V bQ bF bT k.bH k.bL k.bA) lv r M :=
    ⟨hfr, hmod, hal, ⟨hbus, hforms, htot, hhv, hlay, hann⟩, j0, oc0,
      heapAt_perm6 hh0 (pe_perm fun a => by simp only [List.count_append]; omega)⟩
  clear hfr hmod hal htot hforms hbus hhv hlay hann hh0
  generalize k.bX = bX at h hv
  obtain ⟨j, oc, hh⟩ := h.heap
  have hrest := h.f
  obtain ⟨cap, ptr, hc0, hc8, hclt, hpw, hbuf⟩ := pvec_buf hv
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  have eC : M.getMem (V.sp + 760#64) = BitVec.ofNat 64 cap := by
    rw [← hc0, ← hO.sl_eq]; simp [GenF.Layouts.Vec.cap]
  have eP : M.getMem (V.sp + 104#64) = ptr := by
    rw [← hO.sl_eq, h68, ← hc8, addN]; rfl
  simp only [GenF.Layouts.E.byteSize] at hbuf hpw
  have hsh : alignSize (BitVec.ofNat 64 cap <<< 4).toNat = alignSize (16 * cap) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; congr 1; omega
  have hpos : cap ≠ 0 → bX = [⟨ptr.toNat, alignSize (16 * cap)⟩] := fun hc => buf_blk hbuf (by decide) hc
  have hc0' : M.getMem (V.sp + 760#64) ≠ 0#64 → cap ≠ 0 := fun hc e => hc (by rw [eC, e])
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨ptr.toNat, alignSize (16 * cap)⟩
  have h232 : M.getMem (V.sp + 232#64) = 0xa0002008#64 := by
    rw [← hO.sl_eq, h.alloc.1, Cut.allocW, hae]; rfl
  have h240 : M.getMem (V.sp + 240#64) = 0xa0002010#64 := by
    rw [← hO.sl_eq, h.alloc.2, Cut.allocW, hae]; rfl
  have h2 : r .x2 = V.sp := h.fr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after h.fr.code
  have hst := h.fr.static
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [2418] with [hL, hnD, h232, h240, eC, eP] using [hFree]
  · -- the capacity zero: nothing freed
    have hc' : cap = 0 := by
      have := congrArg BitVec.toNat (eC.symm.trans hc)
      rw [BitVec.toNat_ofNat] at this; simp at this; omega
    subst hc'
    have hb0 : bX = [] := BufH.zero (by simpa using hbuf)
    subst hb0
    exact hK _ _ _ _ _ _ _ _ _ _ (pokS_mono (pokS_regs hO h (Tactic.rf_get_x2 ..)) (by simp) id)
  all_goals
    have hb0 := hpos (hc0' hc)
    subst hb0
    have hbl := pe_mem hh (List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _)))
  · refine freePre_intro hA hbl ?_ ?_ ?_ ?_ <;> pok_rf
    · rw [h240]
    · rw [eP]
    · rw [eC, hsh]
  all_goals
    have hm : MachineState.getMem m1 (V.sp + 232#64) = 2684362760#64 :=
      (pok_slot hO hA hbl (by pok_rf) (by pok_rf; rw [h240]) (by pok_rf; rw [eP]) (by pok_rf; rw [eC, hsh])
        hret1_14 hret1_16 (by rw [hO.sl_toNat (o := 232) (by decide)]; omega)).trans h232
    rw [hm]
  all_goals try exact hWs.alloc (a := 2684362760#64) (by omega) (by rw [hae]; decide) (by rw [hae]; decide)
  all_goals try decide
  all_goals try exact (hWs.after hret1_17).noCodeAt
                        (hWs.alloc (a := 2684362760#64) (by omega) (by rw [hae]; decide) (by rw [hae]; decide))
                        (by decide)
  exact Exists.elim (pokS_free (bs := bQ ++ (bF ++ (bT ++ (k.bH ++ (k.bL ++ k.bA))))) hO h hh List.perm_append_comm
    hA hτ hbu
    (by pok_rf) (by pok_rf; rw [h240]) (by pok_rf; rw [eP]) (by pok_rf; rw [eC, hsh]) hret1_14 hret1_16 hret1_15
    hret1_17 (fun _ hk hb => qOk_move hO hk hb hrest) (Tactic.rf_get_x2 ..)) fun lv' hS' => hK _ _ _ _ _ _ _ _ _ _ hS'

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.pok1224' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pok1224

/-- info: 'Rv64mc.ProofF.Walk.pok1221' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pok1221

/-- info: 'Rv64mc.ProofF.Walk.pok1209' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pok1209

/-- info: 'Rv64mc.ProofF.Walk.pok1197' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pok1197

end Rv64mc.ProofF.Walk

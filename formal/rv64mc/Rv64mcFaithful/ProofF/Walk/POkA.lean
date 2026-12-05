/-
  Rv64mcFaithful.ProofF.Walk.POkA

  **The `Ok` return's last segments** (labels 1236 to 1264, 522 to 536): the halves' buffer freed (1244), the layout
  dropped (`drop_glue::<Layout>`, 1251), the announced buffer freed (1259), and the epilogue with the `ret` to
  `Rets`'s `some` arm: the summary in the slot owning `bS`, the live set `bS ++ live` up to order, the heap at drift
  `walkD`. Each segment moves from one stage (`StageOk`) to the next.

  ## Main results

  * `pok522`, `pok1252`, `pok1249`, `pok1236`
-/

import Rv64mcFaithful.ProofF.Walk.POkCommon
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK)
open Rv64mc.ProofF.Layout.DropBridge (layoutB_perm_of layoutOk_of ofNat_toNat)

variable {V : Ent} {L : Link} {need : Nat}

/-- The register file after the executor's updates, read at a register. -/
local macro "pok_rf" : tactic => `(tactic| simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])

set_option rv_sym.heap true in
/-- **Labels 522 to 536 on the `Ok` path**: the epilogue and the `ret` to `Rets`'s `some` arm. -/
theorem pok522 (hO : Ok V L need) : pokK522 V := by
  intro bS lv r M h
  obtain ⟨hfr, ⟨s, hs, hw, hsum⟩, -, -, j, oc, hh⟩ := h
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
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  have hperm : lv.Perm (bS ++ V.live) := by simpa using hh.perm
  refine hk _ _ ⟨⟨⟨(Tactic.rf_get_x2 ..).trans htop, (Tactic.rf_get_x8 ..).trans s2,
    (Tactic.rf_get_x9 ..).trans s3, (Tactic.rf_get_x18 ..).trans s4, (Tactic.rf_get_x19 ..).trans s5,
    (Tactic.rf_get_x20 ..).trans s6, (Tactic.rf_get_x21 ..).trans s7, (Tactic.rf_get_x22 ..).trans s8,
    (Tactic.rf_get_x23 ..).trans s9, (Tactic.rf_get_x24 ..).trans s10, (Tactic.rf_get_x25 ..).trans s11,
    (Tactic.rf_get_x26 ..).trans s12, (Tactic.rf_get_x27 ..).trans s13⟩, hfr.frame, hfr.static, g, lv, hA,
    ⟨fun b hb _ => hperm.symm.subset (List.mem_append_right _ hb), fun b hb _ => ?_⟩, hw, ?_⟩, hfr.code⟩
  · have := hA.1.2.2.1.stop_le_hi hb
    have := hh.charged
    have := seqP_take_drop (walkCosts V.bc V.pi V.pf) j
    unfold Cut.spentTo at hbu
    unfold walkD walkP
    omega
  · rw [hs]
    exact ⟨bS, hperm, fun b hb => hh.fresh b (by simpa using hb), by simpa using hh.nodup, hsum⟩

set_option rv_sym.heap true in
/-- **Labels 1252 to 1264**: the announced buffer (capacity eight) freed, to label 522. -/
theorem pok1252 (hO : Ok V L need) (hK : pokK522 V) : pokK1252 V := by
  intro bS bA lv r M h
  obtain ⟨j, oc, hh⟩ := h.heap
  obtain ⟨h48, hbuf⟩ := h.f
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  generalize hptr : M.getMem (Cut.sl V.R0 0x50) = ptr at hbuf
  have e80 : M.getMem (V.sp + 80#64) = ptr := by rw [← hptr, hO.sl_eq]
  have e72 : M.getMem (V.sp + 72#64) = 8#64 := by rw [← h48, hO.sl_eq]
  have hbA : bA = [(⟨ptr.toNat, alignSize (16 * 8)⟩ : Hole)] := buf_blk hbuf (by decide) (by decide)
  subst hbA
  have hbl := pe_mem hh (List.mem_append_right _ (List.mem_singleton_self _))
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨ptr.toNat, alignSize (16 * 8)⟩
  have h232 : M.getMem (V.sp + 232#64) = 0xa0002008#64 := by
    rw [← hO.sl_eq, h.alloc.1, Cut.allocW, hae]; rfl
  have h240 : M.getMem (V.sp + 240#64) = 0xa0002010#64 := by
    rw [← hO.sl_eq, h.alloc.2, Cut.allocW, hae]; rfl
  have h2 : r .x2 = V.sp := h.fr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after h.fr.code
  have hst := h.fr.static
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [1044] with [hL, hnD, h232, h240, e80, e72] using [hFree]
  · exact absurd (hc.symm.trans e72) (by decide)
  · refine freePre_intro hA hbl ?_ ?_ ?_ ?_ <;> pok_rf
    · rw [h240]
    · rw [e80]
    · rw [e72]; rfl
  all_goals
    have hm : MachineState.getMem m1 (V.sp + 232#64) = 2684362760#64 :=
      (pok_slot hO hA hbl (by pok_rf) (by pok_rf; rw [h240]) (by pok_rf; rw [e80]) (by pok_rf; rw [e72]; rfl)
        hret1_14 hret1_16 (by rw [hO.sl_toNat (o := 232) (by decide)]; omega)).trans h232
    rw [hm]
  all_goals try exact hWs.alloc (a := 2684362760#64) (by omega) (by rw [hae]; decide) (by rw [hae]; decide)
  all_goals try decide
  all_goals try exact (hWs.after hret1_17).noCodeAt
                        (hWs.alloc (a := 2684362760#64) (by omega) (by rw [hae]; decide) (by rw [hae]; decide))
                        (by decide)
  exact Exists.elim (pokS_free (bs := []) (F' := fun _ => True) hO h hh (List.Perm.refl _) hA hτ hbu
    (by pok_rf) (by pok_rf; rw [h240]) (by pok_rf; rw [e80]) (by pok_rf; rw [e72]; rfl) hret1_14 hret1_16 hret1_15
    hret1_17 (fun _ _ _ => trivial) (Tactic.rf_get_x2 ..)) fun lv' hS' => hK _ _ _ _ hS'

set_option rv_sym.heap true in
/-- **Labels 1249 to 1251**: the layout at `sp + 0x4f0` dropped, to label 1252. -/
theorem pok1249 (hO : Ok V L need) (hK : pokK1252 V) : pokK1249 V := by
  intro bS bL bA lv r M h
  obtain ⟨j, oc, hh⟩ := h.heap
  obtain ⟨⟨l, hl⟩, hann⟩ := h.f
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  unfold Cut.LayAt at hl
  rw [hO.sl_eq] at hl
  have ea : (V.sp + 1264#64).toNat = V.sp.toNat + 1264 := hO.sl_toNat (o := 1264) (by decide)
  have hB := layoutB_perm_of hl
  obtain ⟨hnd, hsub⟩ := pe_sub (rest := bS ++ bA) hh (pe_perm fun a => by simp only [List.count_append]; omega) hB
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nL, hDL, hnL⟩ := hO.callees.dropLay
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after h.fr.code
  have hst := h.fr.static
  have h2 : r .x2 = V.sp := h.fr.sp.trans hO.sp_eq
  -- the drop's precondition at this call, proved once
  have hDrop := (hDL lv (Drop.VecVecForm.layoutB M (V.sp + 1264#64).toNat) τ).mono_pre
    (Pre' := fun regs m => regs .x10 = V.sp + 1264#64 ∧ regs .x2 = V.sp ∧ m = M) fun regs m ⟨h10, h2', hm⟩ => by
      subst hm
      unfold Drop.VecVecForm.DropLayoutPre Drop.VecVecForm.LHdrAt
      rw [h10, h2']
      refine ⟨⟨⟨?_, .inl ⟨?_, ?_⟩⟩, layoutOk_of (ofNat_toNat _) hl, hnd, fun b hb => hb⟩, g, hA, hsub,
        hτ⟩ <;> rw [ea] <;> omega
  clear hDL
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [2504] with [hL, hnL] using [hDrop]
  obtain ⟨g', live', hA1, hrel, hD⟩ := hret1_16
  exact Exists.elim (pokS_drop (bs := bA) (F' := AnnOk V bA) hO h hh List.perm_append_comm hB hA hτ hbu
    (by pok_rf) hret1_14 hA1 hrel hD hret1_15 hret1_17 (fun _ hk _ => annOk_move hO hk hann) (Tactic.rf_get_x2 ..))
    fun lv' hS' => hK _ _ _ _ _ hS'

set_option rv_sym.heap true in
/-- **Labels 1236 to 1248**: the halves' buffer (capacity four) freed, to label 1249. -/
theorem pok1236 (hO : Ok V L need) (hK : pokK1249 V) : pokK1236 V := by
  intro bS bH bL bA lv r M h
  obtain ⟨j, oc, hh⟩ := h.heap
  obtain ⟨⟨h8, hbuf⟩, hrest⟩ := h.f
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  generalize hptr : M.getMem (Cut.sl V.R0 0x58) = ptr at hbuf
  have e88 : M.getMem (V.sp + 88#64) = ptr := by rw [← hptr, hO.sl_eq]
  have e168 : M.getMem (V.sp + 168#64) = 4#64 := by rw [← h8, hO.sl_eq]
  have hbH : bH = [(⟨ptr.toNat, alignSize (16 * 4)⟩ : Hole)] := buf_blk hbuf (by decide) (by decide)
  subst hbH
  have hbl := pe_mem hh (List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _)))
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨ptr.toNat, alignSize (16 * 4)⟩
  have h232 : M.getMem (V.sp + 232#64) = 0xa0002008#64 := by
    rw [← hO.sl_eq, h.alloc.1, Cut.allocW, hae]; rfl
  have h240 : M.getMem (V.sp + 240#64) = 0xa0002010#64 := by
    rw [← hO.sl_eq, h.alloc.2, Cut.allocW, hae]; rfl
  have h2 : r .x2 = V.sp := h.fr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after h.fr.code
  have hst := h.fr.static
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [2498] with [hL, hnD, h232, h240, e88, e168] using [hFree]
  · exact absurd (hc.symm.trans e168) (by decide)
  · refine freePre_intro hA hbl ?_ ?_ ?_ ?_ <;> pok_rf
    · rw [h240]
    · rw [e88]
    · rw [e168]; rfl
  all_goals
    have hm : MachineState.getMem m1 (V.sp + 232#64) = 2684362760#64 :=
      (pok_slot hO hA hbl (by pok_rf) (by pok_rf; rw [h240]) (by pok_rf; rw [e88]) (by pok_rf; rw [e168]; rfl)
        hret1_14 hret1_16 (by rw [hO.sl_toNat (o := 232) (by decide)]; omega)).trans h232
    rw [hm]
  all_goals try exact hWs.alloc (a := 2684362760#64) (by omega) (by rw [hae]; decide) (by rw [hae]; decide)
  all_goals try decide
  all_goals try exact (hWs.after hret1_17).noCodeAt
                        (hWs.alloc (a := 2684362760#64) (by omega) (by rw [hae]; decide) (by rw [hae]; decide))
                        (by decide)
  exact Exists.elim (pokS_free (bs := bL ++ bA) (F' := LayOk V bL bA) hO h hh List.perm_append_comm hA hτ hbu
    (by pok_rf) (by pok_rf; rw [h240]) (by pok_rf; rw [e88]) (by pok_rf; rw [e168]; rfl) hret1_14 hret1_16 hret1_15
    hret1_17 (fun _ hk hb => layOk_move hO hk hb hrest) (Tactic.rf_get_x2 ..)) fun lv' hS' => hK _ _ _ _ _ _ hS'

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.pok522' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pok522

/-- info: 'Rv64mc.ProofF.Walk.pok1252' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pok1252

/-- info: 'Rv64mc.ProofF.Walk.pok1249' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pok1249

/-- info: 'Rv64mc.ProofF.Walk.pok1236' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pok1236

end Rv64mc.ProofF.Walk

/-
  Rv64mcFaithful.ProofF.Walk.P11B

  **P11's frees on the `Ok` path** (labels 1168 to 1196): `verify_keccak`'s slices' buffer freed where its capacity is
  not zero (`p1168`), the public point's likewise (`p1179`), the claims dropped (`p1191`), the evaluations dropped,
  to `COk` (`p1194`, through `cOk_of11`: `COk` from the last stage).

  ## Main definitions

  * `F1194`, `k1194`

  ## Main results

  * `cOk_of11`, `p1194`, `p1191`, `p1179`, `p1168`
-/

import Rv64mcFaithful.ProofF.Walk.P11Common

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK)
open Rv64mc.ProofF.Bus.TableSumcheck (RowsAtH)

local macro "pok11_rf" : tactic => `(tactic| simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])

variable {V : Ent} {L : Link} {need : Nat}

/-- The evaluations at `0x310`, and `RestOk`. -/
def F1194 (V : Ent) (k : Cut.Bk) (bT bF bQ : List Hole) (m : MachineState) : Prop :=
  (∃ evs, RowsAtH m (Cut.sl V.R0 0x310) evs k.bE) ∧ RestOk V k bT bF bQ m

/-- **Label 1194**: the claims dropped. -/
def k1194 (V : Ent) : Prop :=
  ∀ k bS bT bF bQ, From V (fun lv r M =>
    StageOk V bS (k.bE ++ blkOk k bT bF bQ) (F1194 V k bT bF bQ) lv r M) 2388

/-- **`COk` from the last stage**: the summary, the allocator's slots and `RestOk`'s buffers. -/
theorem cOk_of11 {k : Cut.Bk} {bS bT bF bQ lv : List Hole} {r : Reg → Word} {M : MachineState}
    (h : StageOk V bS (blkOk k bT bF bQ) (RestOk V k bT bF bQ) lv r M) :
    V.on Cut.COk lv r M k bS bT bF bQ := by
  obtain ⟨hfr, hsum, hal, ⟨hxi, ⟨hq, ⟨hf, ⟨ht, ⟨hhv, ⟨hl, ha⟩⟩⟩⟩⟩⟩, j, oc, hh⟩ := h
  exact ⟨hfr, hsum, hal, hxi, ht, hf, hq, hhv, hl, ha, j, oc,
    heapAt_perm6 hh (pe_perm fun a => by simp only [List.count_append]; omega)⟩

set_option rv_sym.heap true in
/-- **Labels 1194 to 1196**: the evaluations dropped, to `COk`. -/
theorem p1194 (hO : Ok V L need) (hK : KOk V) : k1194 V := by
  intro k bS bT bF bQ lv r M h
  obtain ⟨j, oc, hh⟩ := h.heap
  obtain ⟨⟨evs, hv⟩, hrest⟩ := h.f
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  rw [hO.sl_eq] at hv
  have ea : (V.sp + 784#64).toNat = V.sp.toNat + 784 := hO.sl_toNat (o := 784) (by decide)
  obtain ⟨hnd, hsub⟩ := pe_sub (rest := bS ++ blkOk k bT bF bQ) hh
    (pe_perm fun a => by simp only [List.count_append]; omega) (List.Perm.refl k.bE)
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nE, hDE, hnE⟩ := hO.callees.dropEvs
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after h.fr.code
  have hst := h.fr.static
  have h2 : r .x2 = V.sp := h.fr.sp.trans hO.sp_eq
  -- the drop's precondition at this call, proved once
  have hDrop := (hDE evs k.bE lv k.bE τ).mono_pre
    (Pre' := fun regs m => regs .x10 = V.sp + 784#64 ∧ regs .x2 = V.sp ∧ m = M) fun regs m ⟨h10, h2', hm⟩ => by
      subst hm
      unfold Drop.VecPairs.VecPairsDropPre Drop.Claim.HdrAtN
      rw [h10, h2']
      refine ⟨⟨hv, ⟨?_, .inl ⟨?_, ?_⟩⟩, hnd, fun b hb => hb⟩, g, hA, hsub, hτ⟩ <;>
        (try simp only [GenF.Layouts.Vec.byteSize]) <;> rw [ea] <;> omega
  clear hDE
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [2394] with [hL, hnE] using [hDrop]
  · intro fr st r' m' hs hacc
    refine hO.hstop fr st r' m' ⟨hs.1, .inl fun hR => hs.2 ?_⟩ hacc
    -- Budget note: the drop's `HeapStop` at peak `0` goes to `¬ Room` for `walkP` above the entry's `τ`, by
    -- `Cut.budget_own` with nothing allocated.
    have hb := Cut.budget_own (a := 0) hbu (by have := hh.charged; omega)
    unfold Room at hR ⊢
    omega
  obtain ⟨g', live', hA1, hrel, hD⟩ := hret1_16
  refine Exists.elim (pokS_drop (bs := blkOk k bT bF bQ) (F' := RestOk V k bT bF bQ) hO h hh
    List.perm_append_comm (List.Perm.refl _) hA hτ hbu
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]) hret1_14 hA1 hrel hD hret1_15 hret1_17
    (fun M' hk hb => restOk_move hO hk hb hrest) (Tactic.rf_get_x2 ..)) fun lv' hS' =>
      hK k bS bT bF bQ lv' _ _ (cOk_of11 hS')

set_option rv_sym.heap true in
/-- **Labels 1191 to 1193**: the claims dropped, to label 1194. -/
theorem p1191 (hO : Ok V L need) (hK : k1194 V) : k1191 V := by
  intro k bS bT bF bQ lv r M h
  obtain ⟨j, oc, hh⟩ := h.heap
  obtain ⟨⟨cs, hcl⟩, hrest⟩ := h.f
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  rw [hO.sl_eq] at hcl
  have ea : (V.sp + 808#64).toNat = V.sp.toNat + 808 := hO.sl_toNat (o := 808) (by decide)
  obtain ⟨hB, hlen⟩ := pe_claimsB hcl
  obtain ⟨hnd, hsub⟩ := pe_sub (rest := bS ++ (k.bE ++ blkOk k bT bF bQ)) hh
    (pe_perm fun a => by simp only [List.count_append]; omega) hB
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nC, hDC, hnC⟩ := hO.callees.dropCC
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after h.fr.code
  have hst := h.fr.static
  have h2 : r .x2 = V.sp := h.fr.sp.trans hO.sp_eq
  -- the drop's precondition at this call, proved once
  have hDrop := (hDC lv (Drop.Bus.claimsB M (V.sp + 808#64).toNat) τ).mono_pre
    (Pre' := fun regs m => regs .x10 = V.sp + 808#64 ∧ regs .x2 = V.sp ∧ m = M) fun regs m ⟨h10, h2', hm⟩ => by
      subst hm
      unfold Drop.Bus.DropVecColumnClaimPre Drop.Bus.HdrAtN
      rw [h10, h2']
      refine ⟨⟨⟨?_, .inl ⟨?_, ?_⟩⟩, hlen, hnd, fun b hb => hb⟩, g, hA, hsub, hτ⟩ <;>
        (try simp only [GenF.Layouts.Vec.byteSize]) <;> rw [ea] <;> omega
  clear hDC
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [2388] with [hL, hnC] using [hDrop]
  obtain ⟨g', live', hA1, hrel, hD⟩ := hret1_16
  refine Exists.elim (pokS_drop (bs := k.bE ++ blkOk k bT bF bQ) (F' := F1194 V k bT bF bQ) hO h hh
    List.perm_append_comm hB hA hτ hbu
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]) hret1_14 hA1 hrel hD hret1_15 hret1_17
    (fun M' hk hb => ⟨let ⟨evs, he⟩ := hrest.1; ⟨evs, rows_move6 he (pe_wk hO hk (by decide)) (BK.left hb)⟩,
      restOk_move hO hk (BK.right hb) hrest.2⟩) (Tactic.rf_get_x2 ..)) fun lv' hS' => hK k bS bT bF bQ lv' _ _ hS'

set_option rv_sym.heap true in
/-- **Labels 1179 to 1190**: the public point's buffer freed where its capacity is not zero, to label 1191. -/
theorem p1179 (hO : Ok V L need) (hK : k1191 V) : k1179 V := by
  intro k bS bT bF bQ lv r M h
  obtain ⟨j, oc, hh⟩ := h.heap
  obtain ⟨⟨cP, e340, hcP, hbP⟩, hrest⟩ := h.f
  rw [hO.sl_eq] at e340 hbP
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  have hAW : Cut.allocW V.env = 0xa0002008#64 := by simp only [Cut.allocW, hae]; rfl
  have eF0 : M.getMem (V.sp + 240#64) = 0xa0002010#64 := by rw [← hO.sl_eq, h.alloc.2, hAW]; rfl
  have eE8 : M.getMem (V.sp + 232#64) = 0xa0002008#64 := by rw [← hO.sl_eq, h.alloc.1, hAW]
  have hsh : alignSize (BitVec.ofNat 64 cP <<< 4).toNat = alignSize (16 * cP) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; congr 1; omega
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨(M.getMem (V.sp + 192#64)).toNat, alignSize (16 * cP)⟩
  have h2 : r .x2 = V.sp := h.fr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after h.fr.code
  have hst := h.fr.static
  have hpos : cP ≠ 0 → k.bP = [⟨(M.getMem (V.sp + 192#64)).toNat, alignSize (16 * cP)⟩] :=
    fun hc => buf_blk hbP (by decide) hc
  have hc0' : M.getMem (V.sp + 832#64) ≠ 0#64 → cP ≠ 0 := fun hc e => hc (by rw [e340, e])
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [2382] with [hL, hnD, eF0, eE8, e340] using [hFree]
  · -- the capacity zero: nothing freed
    have hc' : cP = 0 := by
      have := congrArg BitVec.toNat (e340.symm.trans hc)
      rw [BitVec.toNat_ofNat] at this; simp at this; omega
    subst hc'
    have hb0 : k.bP = [] := BufH.zero (by simpa using hbP)
    exact hK k bS bT bF bQ lv _ M (pokS_mono (pokS_regs hO h (Tactic.rf_get_x2 ..)) (by rw [hb0]; rfl)
      fun hf => hf.2)
  all_goals
    have hb0 := hpos (hc0' hc)
    rw [hb0] at h hh
    have hbl := pe_mem hh (List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _)))
  · refine freePre_intro hA hbl ?_ ?_ ?_ ?_ <;> pok11_rf
    · rw [eF0]
    · rw [e340, hsh]
  all_goals
    have hm : MachineState.getMem m1 (V.sp + 232#64) = 2684362760#64 :=
      (pok_slot hO hA hbl (by pok11_rf) (by pok11_rf; rw [eF0]) (by pok11_rf) (by pok11_rf; rw [e340, hsh])
        hret1_14 hret1_16 (by rw [hO.sl_toNat (o := 232) (by decide)]; omega)).trans eE8
    rw [hm]
  all_goals try exact hWs.alloc (a := 2684362760#64) (by omega) (by rw [hae]; decide) (by rw [hae]; decide)
  all_goals try decide
  all_goals try exact (hWs.after hret1_17).noCodeAt
                        (hWs.alloc (a := 2684362760#64) (by omega) (by rw [hae]; decide) (by rw [hae]; decide))
                        (by decide)
  exact Exists.elim (pokS_free (bs := k.bC ++ (k.bE ++ blkOk k bT bF bQ)) hO h hh List.perm_append_comm hA hτ hbu
    (by pok11_rf) (by pok11_rf; rw [eF0]) (by pok11_rf) (by pok11_rf; rw [e340, hsh]) hret1_14 hret1_16 hret1_15
    hret1_17 (fun _ hk hb => f1191_move hO hk hb hrest) (Tactic.rf_get_x2 ..)) fun lv' hS' => hK _ _ _ _ _ _ _ _ hS'

set_option rv_sym.heap true in
/-- **Labels 1168 to 1178**: the slices' buffer freed where its capacity is not zero, to label 1179. -/
theorem p1168 (hO : Ok V L need) (hK : k1179 V) : k1168 V := by
  intro k bS bT bF bQ lv r M ⟨h, cK, e19, hcK, hbK⟩
  obtain ⟨j, oc, hh⟩ := h.heap
  have hrest := h.f
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  have hAW : Cut.allocW V.env = 0xa0002008#64 := by simp only [Cut.allocW, hae]; rfl
  have eF0 : M.getMem (V.sp + 240#64) = 0xa0002010#64 := by rw [← hO.sl_eq, h.alloc.2, hAW]; rfl
  have eE8 : M.getMem (V.sp + 232#64) = 0xa0002008#64 := by rw [← hO.sl_eq, h.alloc.1, hAW]
  have hsh : alignSize (BitVec.ofNat 64 cK <<< 4).toNat = alignSize (16 * cK) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; congr 1; omega
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨(r .x22).toNat, alignSize (16 * cK)⟩
  have hR : r .x2 = V.sp ∧ r .x19 = BitVec.ofNat 64 cK := ⟨h.fr.sp.trans hO.sp_eq, e19⟩
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after h.fr.code
  have hst := h.fr.static
  have hpos : cK ≠ 0 → k.bK = [⟨(r .x22).toNat, alignSize (16 * cK)⟩] := fun hc => buf_blk hbK (by decide) hc
  have hc0' : BitVec.ofNat 64 cK ≠ 0#64 → cK ≠ 0 := fun hc e => hc (by rw [e])
  unfold At Layout.Frame.At
  rv_introT hR
  rv_symTH hp stop [2358] with [hL, hnD, eF0, eE8] using [hFree]
  · -- the capacity zero: nothing freed
    have hc' : cK = 0 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat] at this; simp at this; omega
    subst hc'
    have hb0 : k.bK = [] := BufH.zero (by simpa using hbK)
    exact hK k bS bT bF bQ lv _ M (pokS_mono (pokS_regs hO h (Tactic.rf_get_x2 ..)) (by rw [hb0]; rfl) id)
  all_goals
    have hb0 := hpos (hc0' hc)
    rw [hb0] at h hh
    have hbl := pe_mem hh (List.mem_append_right _ (List.mem_append_left _ (List.mem_singleton_self _)))
  · refine freePre_intro hA hbl ?_ ?_ ?_ ?_ <;> pok11_rf
    · rw [eF0]
    · rw [hsh]
  all_goals
    have hm : MachineState.getMem m1 (V.sp + 232#64) = 2684362760#64 :=
      (pok_slot hO hA hbl (by pok11_rf) (by pok11_rf; rw [eF0]) (by pok11_rf) (by pok11_rf; rw [hsh])
        hret1_14 hret1_16 (by rw [hO.sl_toNat (o := 232) (by decide)]; omega)).trans eE8
    rw [hm]
  all_goals try exact hWs.alloc (a := 2684362760#64) (by omega) (by rw [hae]; decide) (by rw [hae]; decide)
  all_goals try decide
  all_goals try exact (hWs.after hret1_17).noCodeAt
                        (hWs.alloc (a := 2684362760#64) (by omega) (by rw [hae]; decide) (by rw [hae]; decide))
                        (by decide)
  exact Exists.elim (pokS_free (bs := k.bP ++ (k.bC ++ (k.bE ++ blkOk k bT bF bQ))) hO h hh List.perm_append_comm
    hA hτ hbu (by pok11_rf) (by pok11_rf; rw [eF0]) (by pok11_rf) (by pok11_rf; rw [hsh]) hret1_14 hret1_16
    hret1_15 hret1_17 (fun _ hk hb => f1179_move hO hk hb hrest) (Tactic.rf_get_x2 ..))
    fun lv' hS' => hK _ _ _ _ _ _ _ _ hS'

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.cOk_of11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cOk_of11

/-- info: 'Rv64mc.ProofF.Walk.p1194' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p1194

/-- info: 'Rv64mc.ProofF.Walk.p1191' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p1191

/-- info: 'Rv64mc.ProofF.Walk.p1179' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p1179

/-- info: 'Rv64mc.ProofF.Walk.p1168' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms p1168

end Rv64mc.ProofF.Walk

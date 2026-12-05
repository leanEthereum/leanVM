/-
  Rv64mcFaithful.ProofF.Walk.PE437

  **`E437`** (labels 437 to 476): the bus result at `sp + 0x280` dropped field by field: its claims
  (`drop_glue::<Vec<ColumnClaim>>`, 440), `bytecode_point`'s and `point`'s buffers (448, 459), its forms
  (`drop_glue::<Vec<Vec<Form>>>`, 465), `totals`' buffer (473), to `E477`. Each segment moves from one stage
  (`PeS`) to the next.

  ## Main definitions

  * `peK441`, `peK452`, `peK463`, `peK466`: the stages' heads

  ## Main results

  * `peS_mono`, `pe437`, `pe441`, `pe452`, `pe463`, `pe466`
  * `gE437`
-/

import Rv64mcFaithful.ProofF.Walk.PE437S

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK evec_move formVecs_move)
open Rv64mc.ProofF.Layout.DropBridge (vvB_perm vvOk_of ofNat_toNat)
open Rv64mc.ProofF.Bus.VerifyBusBalance (BusResultAtH)

variable {V : Ent} {L : Link} {need : Nat}

/-- Label 452: `point`, the forms and `totals` left. -/
def peK452 (V : Ent) : Prop :=
  ∀ bA bR bL bH bO b3 b4 b5 xs3 fs xs5, From V (fun lv r M =>
    PeS V bA bR bL bH bO (b3 ++ b4 ++ b5) (fun m => EVecAtH m (Cut.sl V.R0 0x2b0) xs3 b3 ∧
      FormVecsAtH m (Cut.sl V.R0 0x2c8) fs b4 ∧ EVecAtH m (Cut.sl V.R0 0x2e0) xs5 b5) lv r M) 904

/-- Label 441: `bytecode_point`, `point`, the forms and `totals` left. -/
def peK441 (V : Ent) : Prop :=
  ∀ bA bR bL bH bO b2 b3 b4 b5 xs2 xs3 fs xs5, From V (fun lv r M =>
    PeS V bA bR bL bH bO (b2 ++ b3 ++ b4 ++ b5) (fun m => EVecAtH m (Cut.sl V.R0 0x298) xs2 b2 ∧
      EVecAtH m (Cut.sl V.R0 0x2b0) xs3 b3 ∧ FormVecsAtH m (Cut.sl V.R0 0x2c8) fs b4 ∧
      EVecAtH m (Cut.sl V.R0 0x2e0) xs5 b5) lv r M) 882

/-- Label 463: the forms and `totals` left. -/
def peK463 (V : Ent) : Prop :=
  ∀ bA bR bL bH bO b4 b5 fs xs5, From V (fun lv r M =>
    PeS V bA bR bL bH bO (b4 ++ b5) (fun m => FormVecsAtH m (Cut.sl V.R0 0x2c8) fs b4 ∧
      EVecAtH m (Cut.sl V.R0 0x2e0) xs5 b5) lv r M) 926

/-- Label 466: `totals` left. -/
def peK466 (V : Ent) : Prop :=
  ∀ bA bR bL bH bO b5 xs5, From V (fun lv r M =>
    PeS V bA bR bL bH bO b5 (fun m => EVecAtH m (Cut.sl V.R0 0x2e0) xs5 b5) lv r M) 932

/-- **A stage with fewer blocks or weaker fields.** -/
theorem peS_mono {bA bR bL bH bO bs bs' lv : List Hole} {F F' : MachineState → Prop} {r : Reg → Word}
    {M : MachineState} (h : PeS V bA bR bL bH bO bs F lv r M) (hb : bs.Perm bs') (hF : F M → F' M) :
    PeS V bA bR bL bH bO bs' F' lv r M :=
  ⟨h.e, h.rows, hF h.f, by
    obtain ⟨j, oc, hh⟩ := h.heap
    exact ⟨j, oc, heapAt_perm6 hh (hb.append_left _)⟩⟩

set_option rv_sym.heap true in
/-- **Labels 466 to 476**: `totals`' buffer freed where its capacity is not zero, to `E477`. -/
theorem pe466 (hO : Ok V L need) (hK : KE477 V) : peK466 V := by
  intro bA bR bL bH bO b5 xs5 lv r M h
  obtain ⟨j, oc, hh⟩ := h.heap
  obtain ⟨cap, ptr, hc0, hc8, hclt, hpw, hbuf⟩ := pvec_buf h.f
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  have hfin := h.e.fin
  have e736 : M.getMem (V.sp + 736#64) = BitVec.ofNat 64 cap := by
    rw [← hc0, ← hO.sl_eq]; simp [GenF.Layouts.Vec.cap]
  have e744 : M.getMem (V.sp + 744#64) = ptr := by
    rw [← hc8, hO.sl_eq, BitVec.add_assoc]; rfl
  simp only [GenF.Layouts.E.byteSize] at hbuf hpw
  have hsh : alignSize (BitVec.ofNat 64 cap <<< 4).toNat = alignSize (16 * cap) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; congr 1; omega
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨ptr.toNat, alignSize (16 * cap)⟩
  have hAW : Cut.allocW V.env = 0xa0002008#64 := by simp only [Cut.allocW, hae]; rfl
  have hR : r .x2 = V.sp ∧ r .x25 = 0xa0002008#64 ∧ r .x20 = 0xa0002010#64 :=
    ⟨hfin.fr.sp.trans hO.sp_eq, h.e.alloc.1.trans hAW, by rw [h.e.alloc.2, hAW]; rfl⟩
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have hst := hfin.fr.static
  unfold At Layout.Frame.At
  rv_introT hR
  have hpos : cap ≠ 0 → b5 = [⟨ptr.toNat, alignSize (16 * cap)⟩] := fun hc => buf_blk hbuf (by decide) hc
  have hc0' : M.getMem (V.sp + 736#64) ≠ 0#64 → cap ≠ 0 := fun hc e => hc (by rw [e736, e])
  rv_symTH hp stop [954] with [hL, hnD, e736, e744] using [hFree]
  · -- the capacity zero: nothing freed
    have hc' : cap = 0 := by
      have := congrArg BitVec.toNat (e736.symm.trans hc)
      rw [BitVec.toNat_ofNat] at this; simp at this; omega
    subst hc'
    have hb5 : b5 = [] := BufH.zero (by simpa using hbuf)
    subst hb5
    exact hK _ _ _ _ _ _ _ _ (peS_e477 (peS_regs hO h (Tactic.rf_get_x2 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x8 ..) ((Tactic.rf_get_x25 ..).trans hR_2.symm)
      ((Tactic.rf_get_x20 ..).trans hR_3.symm) (Tactic.rf_get_x24 ..)))
  · have hb5 := hpos (hc0' hc)
    subst hb5
    refine freePre_intro hA (pe_mem hh (List.mem_append_right _ (List.mem_singleton_self _))) ?_ ?_ ?_ ?_ <;>
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · rw [e744]
    · rw [e736, hsh]
  · have hb5 := hpos (hc0' hc)
    subst hb5
    obtain ⟨lv', hS'⟩ := peS_free (bs := []) (F' := fun _ => True) hO h hh (List.Perm.refl _) hA hτ hbu
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [e744])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [e736, hsh]) hret1_14 hret1_16
      hret1_15 hret1_17 (fun _ _ _ => trivial) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)
      (Tactic.rf_get_x21 ..) (Tactic.rf_get_x8 ..) ((Tactic.rf_get_x25 ..).trans hR_2.symm)
      ((Tactic.rf_get_x20 ..).trans hR_3.symm) (Tactic.rf_get_x24 ..)
    exact hK _ _ _ _ _ _ _ _ (peS_e477 hS')

set_option rv_sym.heap true in
/-- **Labels 452 to 462**: `point`'s buffer freed where its capacity is not zero, to label 463. -/
theorem pe452 (hO : Ok V L need) (hK : peK463 V) : peK452 V := by
  intro bA bR bL bH bO b0 b4 b5 xs0 fs xs5 lv r M h
  obtain ⟨j, oc, hh⟩ := h.heap
  obtain ⟨hv, hrest⟩ := h.f
  obtain ⟨cap, ptr, hc0, hc8, hclt, hpw, hbuf⟩ := pvec_buf hv
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  have hfin := h.e.fin
  have eC : M.getMem (V.sp + 688#64) = BitVec.ofNat 64 cap := by
    rw [← hc0, ← hO.sl_eq]; simp [GenF.Layouts.Vec.cap]
  have eP : M.getMem (V.sp + 696#64) = ptr := by
    rw [← hc8, hO.sl_eq, BitVec.add_assoc]; rfl
  simp only [GenF.Layouts.E.byteSize] at hbuf hpw
  have hsh : alignSize (BitVec.ofNat 64 cap <<< 4).toNat = alignSize (16 * cap) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; congr 1; omega
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨ptr.toNat, alignSize (16 * cap)⟩
  have hAW : Cut.allocW V.env = 0xa0002008#64 := by simp only [Cut.allocW, hae]; rfl
  have hR : r .x2 = V.sp ∧ r .x25 = 0xa0002008#64 ∧ r .x20 = 0xa0002010#64 :=
    ⟨hfin.fr.sp.trans hO.sp_eq, h.e.alloc.1.trans hAW, by rw [h.e.alloc.2, hAW]; rfl⟩
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have hst := hfin.fr.static
  have hpos : cap ≠ 0 → b0 = [⟨ptr.toNat, alignSize (16 * cap)⟩] := fun hc => buf_blk hbuf (by decide) hc
  have hc0' : M.getMem (V.sp + 688#64) ≠ 0#64 → cap ≠ 0 := fun hc e => hc (by rw [eC, e])
  unfold At Layout.Frame.At
  rv_introT hR
  rv_symTH hp stop [926] with [hL, hnD, eC, eP] using [hFree]
  · -- the capacity zero: nothing freed
    have hc' : cap = 0 := by
      have := congrArg BitVec.toNat (eC.symm.trans hc)
      rw [BitVec.toNat_ofNat] at this; simp at this; omega
    subst hc'
    have hb0 : b0 = [] := BufH.zero (by simpa using hbuf)
    subst hb0
    exact hK _ _ _ _ _ b4 b5 fs xs5 _ _ _ (peS_mono (peS_regs hO h (Tactic.rf_get_x2 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x8 ..) ((Tactic.rf_get_x25 ..).trans hR_2.symm)
      ((Tactic.rf_get_x20 ..).trans hR_3.symm) (Tactic.rf_get_x24 ..)) (by simp) fun _ => hrest)
  · have hb0 := hpos (hc0' hc)
    subst hb0
    refine freePre_intro hA (pe_mem hh (List.mem_append_right _ (by simp))) ?_ ?_ ?_ ?_ <;>
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · rw [eP]
    · rw [eC, hsh]
  · have hb0 := hpos (hc0' hc)
    subst hb0
    obtain ⟨lv', hS'⟩ := peS_free (bs := b4 ++ b5) (b := (⟨ptr.toNat, alignSize (16 * cap)⟩ : Hole))
      (F' := fun m => FormVecsAtH m (Cut.sl V.R0 0x2c8) fs b4 ∧ EVecAtH m (Cut.sl V.R0 0x2e0) xs5 b5) hO h hh
      (pe_perm fun a => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) hA hτ hbu
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [eP])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [eC, hsh]) hret1_14 hret1_16
      hret1_15 hret1_17 (fun M' hk hb => ⟨formVecs_move hrest.1 (pe_wk hO hk (by decide)) hb.left,
        evec_move hrest.2 (pe_wk hO hk (by decide)) hb.right⟩)
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x8 ..)
      ((Tactic.rf_get_x25 ..).trans hR_2.symm)
      ((Tactic.rf_get_x20 ..).trans hR_3.symm) (Tactic.rf_get_x24 ..)
    exact hK _ _ _ _ _ b4 b5 fs xs5 _ _ _ hS'

set_option rv_sym.heap true in
/-- **Labels 441 to 451**: `bytecode_point`'s buffer freed where its capacity is not zero, to label 452. -/
theorem pe441 (hO : Ok V L need) (hK : peK452 V) : peK441 V := by
  intro bA bR bL bH bO b0 b3 b4 b5 xs0 xs3 fs xs5 lv r M h
  obtain ⟨j, oc, hh⟩ := h.heap
  obtain ⟨hv, hrest⟩ := h.f
  obtain ⟨cap, ptr, hc0, hc8, hclt, hpw, hbuf⟩ := pvec_buf hv
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  have hfin := h.e.fin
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
    ⟨hfin.fr.sp.trans hO.sp_eq, h.e.alloc.1.trans hAW, by rw [h.e.alloc.2, hAW]; rfl⟩
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have hst := hfin.fr.static
  have hpos : cap ≠ 0 → b0 = [⟨ptr.toNat, alignSize (16 * cap)⟩] := fun hc => buf_blk hbuf (by decide) hc
  have hc0' : M.getMem (V.sp + 664#64) ≠ 0#64 → cap ≠ 0 := fun hc e => hc (by rw [eC, e])
  unfold At Layout.Frame.At
  rv_introT hR
  rv_symTH hp stop [904] with [hL, hnD, eC, eP] using [hFree]
  · -- the capacity zero: nothing freed
    have hc' : cap = 0 := by
      have := congrArg BitVec.toNat (eC.symm.trans hc)
      rw [BitVec.toNat_ofNat] at this; simp at this; omega
    subst hc'
    have hb0 : b0 = [] := BufH.zero (by simpa using hbuf)
    subst hb0
    exact hK _ _ _ _ _ b3 b4 b5 xs3 fs xs5 _ _ _ (peS_mono (peS_regs hO h (Tactic.rf_get_x2 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x8 ..) ((Tactic.rf_get_x25 ..).trans hR_2.symm)
      ((Tactic.rf_get_x20 ..).trans hR_3.symm) (Tactic.rf_get_x24 ..)) (by simp) fun _ => hrest)
  · have hb0 := hpos (hc0' hc)
    subst hb0
    refine freePre_intro hA (pe_mem hh (List.mem_append_right _ (by simp))) ?_ ?_ ?_ ?_ <;>
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · rw [eP]
    · rw [eC, hsh]
  · have hb0 := hpos (hc0' hc)
    subst hb0
    obtain ⟨lv', hS'⟩ := peS_free (bs := b3 ++ b4 ++ b5) (b := (⟨ptr.toNat, alignSize (16 * cap)⟩ : Hole))
      (F' := fun m => EVecAtH m (Cut.sl V.R0 0x2b0) xs3 b3 ∧ FormVecsAtH m (Cut.sl V.R0 0x2c8) fs b4 ∧
        EVecAtH m (Cut.sl V.R0 0x2e0) xs5 b5) hO h hh
      (pe_perm fun a => by simp only [List.count_append, List.count_cons, List.count_nil]; omega) hA hτ hbu
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [eP])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [eC, hsh]) hret1_14 hret1_16
      hret1_15 hret1_17 (fun M' hk hb => ⟨evec_move hrest.1 (pe_wk hO hk (by decide)) hb.left.left,
        formVecs_move hrest.2.1 (pe_wk hO hk (by decide)) hb.left.right,
        evec_move hrest.2.2 (pe_wk hO hk (by decide)) hb.right⟩)
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x8 ..)
      ((Tactic.rf_get_x25 ..).trans hR_2.symm)
      ((Tactic.rf_get_x20 ..).trans hR_3.symm) (Tactic.rf_get_x24 ..)
    exact hK _ _ _ _ _ b3 b4 b5 xs3 fs xs5 _ _ _ hS'

set_option rv_sym.heap true in
/-- **Labels 463 to 465**: the forms at `sp + 0x2c8` dropped, to label 466. -/
theorem pe463 (hO : Ok V L need) (hK : peK466 V) : peK463 V := by
  intro bA bR bL bH bO b4 b5 fs xs5 lv r M h
  obtain ⟨j, oc, hh⟩ := h.heap
  obtain ⟨hv, hrest⟩ := h.f
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  have hfin := h.e.fin
  rw [hO.sl_eq] at hv
  have ea : (V.sp + 712#64).toNat = V.sp.toNat + 712 := hO.sl_toNat (o := 712) (by decide)
  have hB := vvB_perm (ofNat_toNat _) hv
  obtain ⟨hnd, hsub⟩ := pe_sub (rest := bA ++ bR ++ bL ++ bH ++ bO ++ b5) hh
    (pe_perm fun a => by simp only [List.count_append]; omega) hB
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nV, hDV, hnV⟩ := hO.callees.dropVVF
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have hst := hfin.fr.static
  have h2 : r .x2 = V.sp := hfin.fr.sp.trans hO.sp_eq
  -- the drop's precondition at this call, proved once
  have hDrop := (hDV lv (Drop.VecVecForm.vvB M (V.sp + 712#64).toNat) τ).mono_pre
    (Pre' := fun regs m => regs .x10 = V.sp + 712#64 ∧ regs .x2 = V.sp ∧ m = M) fun regs m ⟨h10, h2', hm⟩ => by
      subst hm
      unfold Drop.VecVecForm.DropPre Drop.VecVecForm.HdrAt
      rw [h10, h2']
      refine ⟨⟨⟨?_, .inl ⟨?_, ?_⟩⟩, vvOk_of (ofNat_toNat _) hv, hnd, fun b hb => hb⟩, g, hA, hsub, hτ⟩ <;>
        rw [ea] <;> omega
  clear hDV
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [932] with [hL, hnV] using [hDrop]
  obtain ⟨g', live', hA1, hrel, hD⟩ := hret1_16
  refine Exists.elim (peS_drop (bs := b5) (F' := fun m => EVecAtH m (Cut.sl V.R0 0x2e0) xs5 b5) hO h hh
    (List.perm_append_comm) hB hA hτ hbu (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
    hret1_14 hA1 hrel hD hret1_15 hret1_17 (fun M' hk hb => evec_move hrest (pe_wk hO hk (by decide)) hb)
    (Tactic.rf_get_x2 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x8 ..)
    (Tactic.rf_get_x25 ..) (Tactic.rf_get_x20 ..) (by rw [Tactic.rf_get_x24]; exact h.rows))
    fun lv' hS' => hK _ _ _ _ _ _ _ _ _ _ hS'

set_option rv_sym.heap true in
/-- **Labels 437 to 440**: `table_rows`' pointer loaded into `s8` and the claims dropped, to label 441. -/
theorem pe437 (hO : Ok V L need) (hK : peK441 V) : KE437 V := by
  intro bA bR bL bH bO bB lv r M hE
  obtain ⟨he, hrows, ⟨bus, b1, b2, b3, b4, b5, h1, h2, h3, h4, h5, rfl⟩, j, oc, hh⟩ := hE
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  have hfin := he.fin
  have esl : ∀ o : Nat, Cut.sl V.R0 0x280 + BitVec.ofNat 64 o = Cut.sl V.R0 (0x280 + o) := fun o => by
    rw [hO.sl_eq, hO.sl_eq, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
  rw [esl] at h1 h2 h3 h4 h5
  simp only [GenF.Layouts.BusResult.claims, GenF.Layouts.BusResult.bytecode_point, GenF.Layouts.BusResult.point,
    GenF.Layouts.BusResult.forms, GenF.Layouts.BusResult.totals, Nat.reduceAdd] at h1 h2 h3 h4 h5
  rw [hO.sl_eq] at h1
  rw [hO.sl_eq] at hrows
  have ea : (V.sp + 640#64).toNat = V.sp.toNat + 640 := hO.sl_toNat (o := 640) (by decide)
  obtain ⟨hB, hlen⟩ := pe_claimsB h1
  obtain ⟨hnd, hsub⟩ := pe_sub (rest := bA ++ bR ++ bL ++ bH ++ bO ++ (b2 ++ b3 ++ b4 ++ b5)) hh
    (pe_perm fun a => by simp only [List.count_append]; omega) hB
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nC, hDC, hnC⟩ := hO.callees.dropCC
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have hst := hfin.fr.static
  have h2 : r .x2 = V.sp := hfin.fr.sp.trans hO.sp_eq
  -- the drop's precondition at this call, proved once
  have hDrop := (hDC lv (Drop.Bus.claimsB M (V.sp + 640#64).toNat) τ).mono_pre
    (Pre' := fun regs m => regs .x10 = V.sp + 640#64 ∧ regs .x2 = V.sp ∧ m = M) fun regs m ⟨h10, h2', hm⟩ => by
      subst hm
      unfold Drop.Bus.DropVecColumnClaimPre Drop.Bus.HdrAtN
      rw [h10, h2']
      refine ⟨⟨⟨?_, .inl ⟨?_, ?_⟩⟩, hlen, hnd, fun b hb => hb⟩, g, hA, hsub, hτ⟩ <;>
        (try simp only [GenF.Layouts.Vec.byteSize]) <;> rw [ea] <;> omega
  clear hDC
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [882] with [hL, hnC] using [hDrop]
  obtain ⟨g', live', hA1, hrel, hD⟩ := hret1_16
  obtain ⟨f1, ⟨lv', hh'⟩, hk, hb⟩ := pe_drop (rest := bA ++ bR ++ bL ++ bH ++ bO ++ (b2 ++ b3 ++ b4 ++ b5)) hO hfin hh
    (pe_perm fun a => by simp only [List.count_append]; omega) hB hA hτ hbu
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]) hret1_14 hA1 hrel hD hret1_15 hret1_17
  exact hK bA bR bL bH bO b2 b3 b4 b5 _ _ _ _ lv' _ _ ⟨pe_eo hO he (f1 _ (Tactic.rf_get_x2 ..)) hk
    hb.left.left.left.right (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x21 ..)
    (Tactic.rf_get_x8 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x20 ..), by rw [Tactic.rf_get_x24]; exact hrows,
    ⟨evec_move h2 (pe_wk hO hk (by decide)) hb.right.left.left.left,
      evec_move h3 (pe_wk hO hk (by decide)) hb.right.left.left.right,
      formVecs_move h4 (pe_wk hO hk (by decide)) hb.right.left.right,
      evec_move h5 (pe_wk hO hk (by decide)) hb.right.right⟩, j, oc, hh'⟩

/-- **`E437` to `E477`**: the five segments composed. -/
theorem gE437 : GE437 := fun _ _ _ hO hK => pe437 hO (pe441 hO (pe452 hO (pe463 hO (pe466 hO hK))))

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.peS_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms peS_mono

/-- info: 'Rv64mc.ProofF.Walk.pe466' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pe466

/-- info: 'Rv64mc.ProofF.Walk.pe452' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pe452

/-- info: 'Rv64mc.ProofF.Walk.pe441' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pe441

/-- info: 'Rv64mc.ProofF.Walk.pe463' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pe463

/-- info: 'Rv64mc.ProofF.Walk.pe437' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pe437

/-- info: 'Rv64mc.ProofF.Walk.gE437' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gE437

end Rv64mc.ProofF.Walk

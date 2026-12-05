/-
  Rv64mcFaithful.ProofF.Walk.PL1079C

  **The end of `E1079`'s path** (labels 1118 to 1137): the forms at `sp + 0x2c8` dropped
  (`drop_glue::<Vec<Vec<Form>>>`, 1120), `totals`' buffer (capacity at `0x2e0`, pointer copied at `0x40`) freed where
  its capacity is not zero, the halves' capacity loaded into `s0`, and the OOD point's capacity tested where `s2 = 1`
  (1136): nonzero to `E479`, else to `E488`.

  ## Main results

  * `pl1118`, `pl1121`, `pl_ult`, `pl_e488`, `pl1132`
-/

import Rv64mcFaithful.ProofF.Walk.PL1079S

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK)
open Rv64mc.ProofF.Layout.DropBridge (vvB_perm vvOk_of ofNat_toNat)

variable {V : Ent} {L : Link} {need : Nat}

set_option rv_sym.heap true in
/-- **Labels 1118 to 1120**: the forms at `sp + 0x2c8` (`s0`) dropped, to label 1121. -/
theorem pl1118 (hO : Ok V L need) (hK : plK1121 V) : plK1118 V := by
  intro k w lv r M h
  obtain ⟨j, oc, hh⟩ := h.heap
  obtain ⟨hv, hrest⟩ := h.f
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  have hfin := h.fin
  rw [hO.sl_eq] at hv
  have ea : (V.sp + 712#64).toNat = V.sp.toNat + 712 := hO.sl_toNat (o := 712) (by decide)
  have hB := vvB_perm (ofNat_toNat _) hv
  obtain ⟨hnd, hsub⟩ := pe_sub (rest := k.bA ++ k.bR ++ k.bL ++ k.bH ++ k.bO ++ w.b5) hh
    (pe_perm fun a => by simp only [List.count_append]; omega) hB
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nV, hDV, hnV⟩ := hO.callees.dropVVF
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have hst := hfin.fr.static
  have hR : r .x2 = V.sp ∧ r .x8 = V.sp + 712#64 :=
    ⟨hfin.fr.sp.trans hO.sp_eq, h.rg.2.2.2.2.2.2.trans (hO.sl_eq _)⟩
  -- the drop's precondition at this call, proved once
  have hDrop := (hDV lv (Drop.VecVecForm.vvB M (V.sp + 712#64).toNat) τ).mono_pre
    (Pre' := fun regs m => regs .x10 = V.sp + 712#64 ∧ regs .x2 = V.sp ∧ m = M) fun regs m ⟨h10, h2', hm⟩ => by
      subst hm
      unfold Drop.VecVecForm.DropPre Drop.VecVecForm.HdrAt
      rw [h10, h2']
      refine ⟨⟨⟨?_, .inl ⟨?_, ?_⟩⟩, vvOk_of (ofNat_toNat _) hv, hnd, fun b hb => hb⟩, g, hA, hsub, hτ⟩
        <;> rw [ea] <;> omega
  clear hDV
  unfold At Layout.Frame.At
  rv_introT hR
  rv_symTH hp stop [2242] with [hL, hnV] using [hDrop]
  obtain ⟨g', live', hA1, hrel, hD⟩ := hret1_16
  refine Exists.elim (plS_drop (bs := w.b5) (F' := plF1121 V w) hO h hh List.perm_append_comm hB hA hτ hbu
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]) hret1_14 hA1 hrel hD hret1_15 hret1_17
    (fun M' hk hb => plF1121_move hO hrest hk hb) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x18 ..)
    (Tactic.rf_get_x20 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x24 ..)
    (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) ((Tactic.rf_get_x8 ..).trans hR_2.symm))
    fun lv' hS' => hK k w _ _ _ hS'

set_option rv_sym.heap true in
/-- **Labels 1121 to 1131**: `totals`' buffer freed where its capacity is not zero, to label 1132. -/
theorem pl1121 (hO : Ok V L need) (hK : plK1132 V) : plK1121 V := by
  intro k w lv r M h
  obtain ⟨j, oc, hh⟩ := h.heap
  have hv := h.f
  obtain ⟨cap, ptr, hc0, hc8, hclt, hpw, hbuf⟩ := pvec_buf hv
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  have hfin := h.fin
  have eC : M.getMem (V.sp + 736#64) = BitVec.ofNat 64 cap := by
    rw [← hc0, ← hO.sl_eq]; simp [GenF.Layouts.Vec.cap]
  have eP : M.getMem (V.sp + 64#64) = ptr := by
    rw [← hO.sl_eq (o := 0x40), h.ptrs.1, ← hc8, hO.sl_eq, hO.sl_eq, BitVec.add_assoc]; rfl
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
  have hpos : cap ≠ 0 → w.b5 = [⟨ptr.toNat, alignSize (16 * cap)⟩] := fun hc => buf_blk hbuf (by decide) hc
  have hc0' : M.getMem (V.sp + 736#64) ≠ 0#64 → cap ≠ 0 := fun hc e => hc (by rw [eC, e])
  unfold At Layout.Frame.At
  rv_introT hR
  rv_symTH hp stop [2264] with [hL, hnD, eC, eP] using [hFree]
  · -- the capacity zero: nothing freed
    have hc' : cap = 0 := by
      have := congrArg BitVec.toNat (eC.symm.trans hc)
      rw [BitVec.toNat_ofNat] at this; simp at this; omega
    subst hc'
    have hb : w.b5 = [] := BufH.zero (by simpa using hbuf)
    exact hK k _ _ _ (plS_mono (plS_regs hO h (Tactic.rf_get_x2 ..) (Tactic.rf_get_x18 ..)
      ((Tactic.rf_get_x20 ..).trans hR_3.symm) ((Tactic.rf_get_x25 ..).trans hR_2.symm) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x8 ..))
      (by rw [hb]) fun _ => trivial)
  · have hb := hpos (hc0' hc)
    refine freePre_intro hA (pe_mem hh (by simp [hb])) ?_ ?_ ?_ ?_ <;>
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · rw [eP]
    · rw [eC, hsh]
  · have hb := hpos (hc0' hc)
    refine Exists.elim (plS_free (bs := [])
      (b := (⟨ptr.toNat, alignSize (16 * cap)⟩ : Hole)) (F' := fun _ => True) hO h hh
      (by rw [hb]; exact List.Perm.refl _)
      hA hτ hbu
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [eP])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [eC, hsh]) hret1_14 hret1_16
      hret1_15 hret1_17 (fun M' hk hb => trivial) (Tactic.rf_get_x2 ..) (Tactic.rf_get_x18 ..)
      ((Tactic.rf_get_x20 ..).trans hR_3.symm) ((Tactic.rf_get_x25 ..).trans hR_2.symm) (Tactic.rf_get_x21 ..)
      (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x8 ..))
      fun lv' hS' => hK k _ _ _ hS'

/-- **The test at 1133 and 1134** with `s2 = 1`: `(0 < a3) & 1` is zero exactly where `a3` is. -/
theorem pl_ult (a : Word) : BinOp.ult.eval 0#64 a &&& 1#64 = 0#64 ↔ a = 0#64 := by
  show (if BitVec.ult 0#64 a then 1#64 else 0#64) &&& 1#64 = 0#64 ↔ a = 0#64
  by_cases ha : a = 0#64
  · subst ha; decide
  · have h0 : 0 < a.toNat := by bv_omega
    have h1 : BitVec.ult 0#64 a = true := by simp [BitVec.ult, h0]
    rw [h1]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h ha⟩

/-- **`E488` at the end of the path** where the OOD point holds no block, at any register file with `walk`'s `sp`,
the late ladder's registers and the halves' capacity in `s0`. -/
theorem pl_e488 (hO : Ok V L need) {k : Cut.Bk} {lv : List Hole} {F : MachineState → Prop} {r r' : Reg → Word}
    {M : MachineState} (h : PlS V k [] F lv r M) (hbO : k.bO = []) (r2 : r' .x2 = V.sp)
    (e20 : r' .x20 = r .x20) (e25 : r' .x25 = r .x25) (e21 : r' .x21 = r .x21) (e24 : r' .x24 = r .x24)
    (e26 : r' .x26 = r .x26) (e27 : r' .x27 = r .x27) (e8 : r' .x8 = M.getMem (Cut.sl V.R0 0xa8)) :
    Cut.E488 V.env V.bc V.pi V.pf V.bbs V.pbs V.live V.R0 V.m0 V.τ lv r' M k.bA k.bR k.bL k.bH := by
  obtain ⟨hfin, ⟨h20, h25, h21, h24, h26, h27, -⟩, -, hann, hrows, hhv, hlay, -, -, j, oc, hh⟩ := h
  rw [hbO] at hh
  refine ⟨pe_fin hO hfin r2, by rw [e26, e27, h26, h27]; exact hann, by rw [e24, h24]; exact hrows, hlay,
    by rw [e21, e8, h21]; exact hhv, ⟨e25.trans h25, e20.trans h20⟩, j, oc, by simpa using hh⟩

set_option rv_sym.heap true in
/-- **Labels 1132 to 1137**: the OOD point's capacity tested where `s2 = 1`; nonzero to `E479`, else to `E488`. -/
theorem pl1132 (hO : Ok V L need) (h479 : KE479 V) (h488 : KE488 V) : plK1132 V := by
  intro k lv r M h
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hfin := h.fin
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have h2 : r .x2 = V.sp := hfin.fr.sp.trans hO.sp_eq
  have e8 : V.sp + 168#64 = Cut.sl V.R0 0xa8 := (hO.sl_eq _).symm
  rcases h.ood with ⟨h18, c, o1, o2, o3⟩ | ⟨h18, hbO⟩
  · have hR := And.intro h2 h18
    have o1' := o1
    rw [hO.sl_eq] at o1'
    unfold At Layout.Frame.At
    rv_introT hR
    rv_symTH hp stop [958, 976] with [hL]
    · have hne : M.getMem (V.sp + 160#64) ≠ 0#64 := fun ha => hc ((pl_ult _).2 ha)
      obtain ⟨hfin, ⟨h20, h25, h21, h24, h26, h27, -⟩, -, hann, hrows, hhv, hlay, -, -, j, oc, hh⟩ := h
      refine h479 k.bA k.bR k.bL k.bH k.bO lv _ M ⟨⟨⟨pe_fin hO hfin (Tactic.rf_get_x2 ..), ?_, hlay, ?_,
        ⟨(Tactic.rf_get_x25 ..).trans h25, (Tactic.rf_get_x20 ..).trans h20⟩, c, o1, o2, o3⟩, ?_, j, oc,
        by simpa using hh⟩, by rw [Tactic.rf_get_x13, hO.sl_eq], by rw [Tactic.rf_get_x13]; exact hne⟩
      · rw [Tactic.rf_get_x26, Tactic.rf_get_x27, h26, h27]; exact hann
      · rw [Tactic.rf_get_x21, Tactic.rf_get_x8, h21, e8]; exact hhv
      · rw [Tactic.rf_get_x24, h24]; exact hrows
    · have hz : c = 0 := by
        have := congrArg BitVec.toNat (o1'.symm.trans ((pl_ult _).1 hc))
        rw [BitVec.toNat_ofNat] at this; simp at this; omega
      subst hz
      exact h488 k.bA k.bR k.bL k.bH lv _ M (pl_e488 hO h (BufH.zero (by simpa using o3)) (Tactic.rf_get_x2 ..)
        (Tactic.rf_get_x20 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x24 ..)
        (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (by rw [Tactic.rf_get_x8, e8]))
  · have hR := And.intro h2 h18
    unfold At Layout.Frame.At
    rv_introT hR
    rv_symTH hp stop [958, 976] with [hL]
    · exact absurd (BitVec.and_zero) hc
    · exact h488 k.bA k.bR k.bL k.bH lv _ M (pl_e488 hO h hbO (Tactic.rf_get_x2 ..)
        (Tactic.rf_get_x20 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x24 ..)
        (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (by rw [Tactic.rf_get_x8, e8]))

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.pl1118' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pl1118

/-- info: 'Rv64mc.ProofF.Walk.pl1121' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pl1121

/-- info: 'Rv64mc.ProofF.Walk.pl_ult' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pl_ult

/-- info: 'Rv64mc.ProofF.Walk.pl_e488' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pl_e488

/-- info: 'Rv64mc.ProofF.Walk.pl1132' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pl1132

end Rv64mc.ProofF.Walk

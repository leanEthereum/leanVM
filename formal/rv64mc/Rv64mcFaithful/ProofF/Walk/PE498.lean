/-
  Rv64mcFaithful.ProofF.Walk.PE498

  **`E498`** (labels 498 to 500): the layout at `sp + 0x4f0` dropped (`drop_glue::<Layout>`), to `E501`.

  ## Main results

  * `gE498`
-/

import Rv64mcFaithful.ProofF.Walk.PECommon

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Layout.DropBridge (layoutB_perm_of layoutOk_of ofNat_toNat)

set_option rv_sym.heap true in
/-- **Labels 498 to 500**: from `E498`, the layout dropped, to `E501`. -/
theorem gE498 : GE498 := by
  intro V L need hO hK bA bR bL lv r M hE
  obtain ⟨hfin, hann, hrows, ⟨l, hl⟩, ⟨e25, e20⟩, j, oc, hh⟩ := hE
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  have hal : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  unfold Cut.LayAt at hl
  rw [hO.sl_eq] at hl
  have ea : (V.sp + 1264#64).toNat = V.sp.toNat + 1264 := hO.sl_toNat (o := 1264) (by decide)
  have hB := layoutB_perm_of hl
  obtain ⟨hnd, hsub⟩ := pe_sub (rest := bA ++ bR) hh (List.Perm.refl _) hB
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nL, hDL, hnL⟩ := hO.callees.dropLay
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have hst := hfin.fr.static
  have h2 : r .x2 = V.sp := hfin.fr.sp.trans hO.sp_eq
  -- the drop's precondition at this call, proved once
  have hDrop := (hDL lv (Drop.VecVecForm.layoutB M (V.sp + 1264#64).toNat) τ).mono_pre
    (Pre' := fun regs m => regs .x10 = V.sp + 1264#64 ∧ regs .x2 = V.sp ∧ m = M) fun regs m ⟨h10, h2', hm⟩ => by
      subst hm
      unfold Drop.VecVecForm.DropLayoutPre Drop.VecVecForm.LHdrAt
      rw [h10, h2']
      refine ⟨⟨⟨?_, .inl ⟨?_, ?_⟩⟩, layoutOk_of (ofNat_toNat _) hl, hnd, fun b hb => hb⟩, g, hA, hsub, hτ⟩ <;>
        rw [ea] <;> omega
  clear hDL
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [1002] with [hL, hnL] using [hDrop]
  obtain ⟨g', live', hA1, hrel, hD⟩ := hret1_16
  obtain ⟨f1, ⟨lv', hh'⟩, -, -⟩ := pe_drop (rest := bA ++ bR) hO hfin hh (List.Perm.refl _) hB hA hτ hbu
    (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]) hret1_14 hA1 hrel hD hret1_15 hret1_17
  refine hK bA bR lv' _ _ ⟨f1 _ (Tactic.rf_get_x2 ..), ?_, ?_, ⟨?_, ?_⟩, j, oc, hh'⟩
  · rw [Tactic.rf_get_x26, Tactic.rf_get_x27]; exact hann
  · rw [Tactic.rf_get_x24]; exact hrows
  · rw [Tactic.rf_get_x25]; exact e25
  · rw [Tactic.rf_get_x20]; exact e20

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.gE498' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gE498

end Rv64mc.ProofF.Walk

/-
  Rv64mcFaithful.ProofF.Walk.PL1068

  **`E1068`** (labels 1068 to 1078): the public point's buffer (capacity at `sp + 0x340`, pointer at `sp + 0xc0`)
  freed where its capacity is not zero, to `E1079`.

  ## Main results

  * `gE1068`
-/

import Rv64mcFaithful.ProofF.Walk.PLCommon

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK)

set_option rv_sym.heap true in
/-- **Labels 1068 to 1078**: from `E1068`, the public point freed, to `E1079`. -/
theorem gE1068 : GE1068 := by
  intro V L need hO hK k lv r M hE
  obtain ⟨hlate, hrg, hood, ⟨cP, p1, p2, p3⟩, j, oc, hh⟩ := hE
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  have hfin := hlate.fin
  have hAW : Cut.allocW V.env = 0xa0002008#64 := by simp only [Cut.allocW, hae]; rfl
  have eC : M.getMem (V.sp + 832#64) = BitVec.ofNat 64 cP := by rw [← hO.sl_eq]; exact p1
  have eP : M.getMem (V.sp + 192#64) = M.getMem (Cut.sl V.R0 0xc0) := by rw [hO.sl_eq]
  have hsh : alignSize (BitVec.ofNat 64 cP <<< 4).toNat = alignSize (16 * cP) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; congr 1; omega
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨(M.getMem (Cut.sl V.R0 0xc0)).toNat, alignSize (16 * cP)⟩
  have hR : r .x2 = V.sp ∧ r .x25 = 0xa0002008#64 ∧ r .x20 = 0xa0002010#64 :=
    ⟨hfin.fr.sp.trans hO.sp_eq, hrg.2.1.trans hAW, by rw [hrg.1, hAW]; rfl⟩
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have hst := hfin.fr.static
  have hpos : cP ≠ 0 → k.bP = [⟨(M.getMem (Cut.sl V.R0 0xc0)).toNat, alignSize (16 * cP)⟩] :=
    fun hc => buf_blk p3 (by decide) hc
  have hc0' : M.getMem (V.sp + 832#64) ≠ 0#64 → cP ≠ 0 := fun hc e => hc (by rw [eC, e])
  unfold At Layout.Frame.At
  rv_introT hR
  rv_symTH hp stop [2158] with [hL, hnD, eC, eP] using [hFree]
  · -- the capacity zero: nothing freed
    have hc' : cP = 0 := by
      have := congrArg BitVec.toNat (eC.symm.trans hc)
      rw [BitVec.toNat_ofNat] at this; simp at this; omega
    subst hc'
    have hb : k.bP = [] := BufH.zero (by simpa using p3)
    rw [hb] at hh
    refine hK k lv _ M ⟨pl_late hO hlate (pe_fin hO hfin (Tactic.rf_get_x2 ..)) (fun _ _ => rfl) (fun _ _ => rfl),
      pl_regs hO hrg (fun _ _ => rfl) ((Tactic.rf_get_x20 ..).trans hR_3.symm)
        ((Tactic.rf_get_x25 ..).trans hR_2.symm) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x8 ..),
      pl_ood hO hood (fun _ _ => rfl) (Tactic.rf_get_x18 ..), j, oc, by simpa using hh⟩
  · have hb := hpos (hc0' hc)
    rw [hb] at hh
    refine freePre_intro hA (pe_mem hh (List.mem_append_right _ (List.mem_singleton_self _))) ?_ ?_ ?_ ?_ <;>
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · rw [eP]
    · rw [eC, hsh]
  · have hb := hpos (hc0' hc)
    rw [hb] at hh
    obtain ⟨f1, ⟨lv', hh'⟩, hk, hbk⟩ := pe_free hO hfin hh (List.Perm.refl _) hA hτ hbu
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [eP])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [eC, hsh]) hret1_14 hret1_16 hret1_15
      hret1_17
    exact hK k lv' _ _ ⟨pl_late hO hlate (f1 _ (Tactic.rf_get_x2 ..)) hk hbk,
      pl_regs hO hrg hk ((Tactic.rf_get_x20 ..).trans hR_3.symm)
        ((Tactic.rf_get_x25 ..).trans hR_2.symm) (Tactic.rf_get_x21 ..)
        (Tactic.rf_get_x24 ..) (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..) (Tactic.rf_get_x8 ..),
      pl_ood hO hood hk (Tactic.rf_get_x18 ..), j, oc, hh'⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.gE1068' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gE1068

end Rv64mc.ProofF.Walk

/-
  Rv64mcFaithful.ProofF.Walk.PL1053

  **`E1053`** (labels 1053 to 1067): `s2 = 1` (the OOD point held), the late ladder's registers reloaded from the
  frame (`s4`, `s5`, `s8`, `s0 = sp + 0x2c8`), `verify_keccak`'s slices' buffer (capacity `s3`, pointer `s6`) freed
  where its capacity is not zero, to `E1068`.

  ## Main results

  * `gE1053`
-/

import Rv64mcFaithful.ProofF.Walk.PLCommon

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Multilinear.ExtendClaims (WK BK)

set_option rv_sym.heap true in
/-- **Labels 1053 to 1067**: from `E1053`, the slices' buffer freed, to `E1068`. -/
theorem gE1053 : GE1053 := by
  intro V L need hO hK k lv r M hE
  obtain ⟨hlate, ⟨c, o1, o2, o3⟩, hpt, ⟨cK, e19, hcK, hbK⟩, e25, ⟨e26, e27⟩, j, oc, hh⟩ := hE
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hae := hO.fx.ctx.hae
  have hfrn := hO.frn
  have hfin := hlate.fin
  have hAW : Cut.allocW V.env = 0xa0002008#64 := by simp only [Cut.allocW, hae]; rfl
  rw [hAW] at e25
  have eF0 : M.getMem (V.sp + 240#64) = 0xa0002010#64 := by rw [← hO.sl_eq, hlate.alloc.2, hAW]; rfl
  have hsh : alignSize (BitVec.ofNat 64 cK <<< 4).toNat = alignSize (16 * cK) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]; congr 1; omega
  obtain ⟨τ, ⟨g, hA, -, hτ⟩, hbu⟩ := hh.budget
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  have hFree := Shared.free_contract hae hD g lv ⟨(r .x22).toNat, alignSize (16 * cK)⟩
  have hR : r .x2 = V.sp ∧ r .x19 = BitVec.ofNat 64 cK ∧ r .x25 = 0xa0002008#64 :=
    ⟨hfin.fr.sp.trans hO.sp_eq, e19, e25⟩
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfin.fr.code
  have hst := hfin.fr.static
  have hpos : cK ≠ 0 → k.bK = [⟨(r .x22).toNat, alignSize (16 * cK)⟩] := fun hc => buf_blk hbK (by decide) hc
  have hc0' : BitVec.ofNat 64 cK ≠ 0#64 → cK ≠ 0 := fun hc e => hc (by rw [e])
  unfold At Layout.Frame.At
  rv_introT hR
  rv_symTH hp stop [2136] through [2118] with [hL, hnD, eF0] using [hFree]
  · -- the capacity zero: nothing freed
    have hc' : cK = 0 := by
      have := congrArg BitVec.toNat hc
      rw [BitVec.toNat_ofNat] at this; simp at this; omega
    subst hc'
    have hb : k.bK = [] := BufH.zero (by simpa using hbK)
    rw [hb] at hh
    refine hK k lv _ M ⟨pl_late hO hlate (pe_fin hO hfin (Tactic.rf_get_x2 ..)) (fun _ _ => rfl) (fun _ _ => rfl),
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, .inl ⟨Tactic.rf_get_x18 .., c, o1, o2, o3⟩, hpt, j, oc, by simpa using hh⟩
    · rw [Tactic.rf_get_x20, ← hO.sl_eq]; exact hlate.alloc.2
    · rw [Tactic.rf_get_x25, hAW]
    · rw [Tactic.rf_get_x21, hO.sl_eq]
    · rw [Tactic.rf_get_x24, hO.sl_eq]
    · rw [Tactic.rf_get_x26]; exact e26
    · rw [Tactic.rf_get_x27]; exact e27
    · rw [Tactic.rf_get_x8, hO.sl_eq]
  · have hb := hpos (hc0' hc)
    rw [hb] at hh
    refine freePre_intro hA (pe_mem hh (List.mem_append_right _ (List.mem_singleton_self _))) ?_ ?_ ?_ ?_ <;>
      simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
    · exact eF0
    · exact hsh
  · have hb := hpos (hc0' hc)
    rw [hb] at hh
    obtain ⟨f1, ⟨lv', hh'⟩, hk, hbk⟩ := pe_free hO hfin hh (List.Perm.refl _) hA hτ hbu
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact eF0)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; exact hsh) hret1_14 hret1_16 hret1_15
      hret1_17
    refine hK k lv' _ _ ⟨pl_late hO hlate (f1 _ (Tactic.rf_get_x2 ..)) hk hbk.left,
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, .inl ⟨Tactic.rf_get_x18 .., c, ?_, o2, ?_⟩, ?_, j, oc, hh'⟩
    · rw [Tactic.rf_get_x20, eF0, hAW]; rfl
    · rw [Tactic.rf_get_x25, hAW]
    · rw [Tactic.rf_get_x21, pe_sl hO hk (o := 0x58) (by decide), hO.sl_eq]
    · rw [Tactic.rf_get_x24, pe_sl hO hk (o := 0x88) (by decide), hO.sl_eq]
    · rw [Tactic.rf_get_x26, pe_sl hO hk (o := 0x50) (by decide)]; exact e26
    · rw [Tactic.rf_get_x27, pe_sl hO hk (o := 0x48) (by decide)]; exact e27
    · rw [Tactic.rf_get_x8, hO.sl_eq]
    · rw [pe_sl hO hk (o := 0xa0) (by decide)]; exact o1
    · rw [pe_sl hO hk (o := 0x98) (by decide)]; exact o3
    · obtain ⟨cP, p1, p2, p3⟩ := hpt
      exact ⟨cP, (pe_sl hO hk (o := 0x340) (by decide)).trans p1, p2,
        by rw [pe_sl hO hk (o := 0xc0) (by decide)]; exact p3⟩

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.gE1053' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gE1053

end Rv64mc.ProofF.Walk

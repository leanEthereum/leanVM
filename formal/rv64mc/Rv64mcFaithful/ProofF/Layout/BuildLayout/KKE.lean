/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.KKE

  **The end of table `t`'s kappas** (labels 872 to 893, in `GKT`): table `t`'s `vec![height; width]` copied onto the
  kappas by `memcpy`, the kappas' length raised, the buffer freed (`deallocate`, `used` lowered), then to `KT` at
  `t + 1` or to `KD`.

  ## Main results

  * `segE`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.KKS
import Rv64mcFaithful.ProofF.Layout.BuildLayout.GCommon

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl tab getMem_sl_ne)
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)

namespace KKE

variable {V : Ent} {L : Link} {need : Nat}

set_option rv_sym.heap true in
/-- **Labels 872 to 893**: the copy, the free, the next table or the kappas done. -/
theorem segE (hO : Ok V L need) {D t : Nat} (k1 : t + 1 < 6 → From V (V.on KT D (t + 1)) 1588)
    (k2 : t + 1 = 6 → From V (V.on KD D) 2006) : ∀ r M g lv, KM V D t (kc (t + 1)) r M g lv → At V 1744 r M := by
  intro r M g lv ⟨ht, bK, bt, hP0, h1c0, h1c8, hK, h22, h1d0, hT, h19, h23, h24, h27, h8, h9a, h9, h18, h26, h20⟩
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, hTl, -⟩ := id hP0
  have h2 := hB.hsp
  have hae := hCx.hae
  obtain ⟨nD, hD, hnD⟩ := hO.callees.dealloc
  obtain ⟨nM, hmc, hnM⟩ := hO.callees.memcpy
  have hw0 := wd_pos t ht
  have hw92 := (tab_facts.1 t ht).2.2
  have hbt := uel_blocks hT
  have hbt' : bt = [⟨(r .x25).toNat, alignSize (8 * wd t)⟩] := by
    rw [hbt]; unfold Alloc.Hyps.oldBlocks; simp [show wd t ≠ 0 by omega]
  have hFree := Shared.free_contract hae hD g lv ⟨(r .x25).toNat, alignSize (8 * wd t)⟩
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hf8 : M.getMem (sl V.sp 0xf8) = 2684362760#64 := hTl.2.2.2.2.2
  -- the two blocks
  have hroom : (kapE V.R0 V.m0 V.rows t).length + wd t ≤ kc (t + 1) := by
    have h1 := capAfter_ge ((tablesRust.take (t + 1)).map (·.width)) 5 5 le_rfl
    have h3 := kap_length (V.R0 .x12).toNat (lgb (nbc V.m0 V.R0)) V.rows t
    simp only [kc, kapE, wd]
    rw [h3]
    rw [take_succ_tab ht] at h1 ⊢
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at h1 ⊢
    omega
  have hbK : bK = [⟨(r .x21).toNat, alignSize (8 * kc (t + 1))⟩] := by
    rw [uel_blocks hK]; unfold Alloc.Hyps.oldBlocks; simp [show kc (t + 1) ≠ 0 by omega]
  obtain ⟨hdj, hin⟩ := post0_blocks hP0
  rw [hbK, hbt'] at hdj hin
  simp only [List.singleton_append, List.pairwise_cons, List.not_mem_nil,
    IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true, List.mem_cons, forall_eq_or_imp] at hdj hin
  obtain ⟨⟨hkl, -⟩, htl, -⟩ := hin
  have hkb := Frame.blk_bd hCx hB.heap.1 hkl
  have htb := Frame.blk_bd hCx hB.heap.1 htl
  have hkk := hB.heap.1.1.2.2.1.block _ hkl
  have htk := hB.heap.1.1.2.2.1.block _ htl
  have hbot := hB.heap.1.1.1
  have htp := hB.heap.1.1.2.1
  simp only [Hole.stop, Disj] at hkb htb hkk htk hdj
  have hak := le_alignSize (8 * kc (t + 1))
  have hat := le_alignSize (8 * wd t)
  have hsz8 : (BitVec.ofNat 64 (8 * wd t)).toNat = 8 * wd t := by rw [BitVec.toNat_ofNat]; omega
  have hdst : (r .x21 + BitVec.ofNat 64 (kapE V.R0 V.m0 V.rows t).length <<< 3).toNat =
      (r .x21).toNat + 8 * (kapE V.R0 V.m0 V.rows t).length := by
    rw [shl3 _ (by omega), toNat_add_ofNat (by omega)]
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h19 (And.intro h23 (And.intro h24 (And.intro h26 (And.intro h22 h20)))))
  rv_introT hR
  rv_symTH hp stop [1588, 2006] with [hL, hnD, hnM] using [hFree, hmc]
  all_goals try exact hB.static
  all_goals try (rw [hsz8]; exact .inr ⟨hWs.heap (by rw [BitVec.toNat_ofNat]; omega)
    (by rw [BitVec.toNat_ofNat]; omega), .inl (by omega)⟩)
  all_goals try (exfalso; exact absurd (ofNat_eq_zero (by omega) hc_1) (by omega))
  -- after the copy: `Post0` kept, the slot `0x1d0` stored
  all_goals
    have hfc : FrameW (fun a => (⟨(r .x21).toNat, alignSize (8 * kc (t + 1))⟩ : Hole).Mem a.toNat ∨
        (V.env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < V.sp.toNat)) M m1 := fun a ha => hret1_14 a fun h => ha (by
      rcases h with h | h
      · exact .inr h
      · refine .inl ?_
        rw [hdst, hsz8] at h
        simp only [Hole.Mem, Hole.stop]; omega)
    have hPc : Post0 V.env V.sp V.R0 V.m0 V.live V.τ V.rows D (bK ++ bt) r m1 g lv := by
      simpa using post0_trans (Bn := []) (r' := r) (M' := m1) (D' := D) (g' := g) (lv' := lv) hP0
        (fun B hBt hB0 => by simpa using base_cpyB hCx hB0 (hBt _ (by simp [hbK])) hfc hret1_18 h2 trivial)
        (fun o ho => hfc _ fun h => by
          have := Frame.sl_toNat hCx (Λ := lay) (o := o) (by
            simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho; show o < 0x240; omega)
          rcases h with h | h <;> (try simp only [Hole.Mem, Hole.stop] at h) <;> omega)
        (fun c hc hn y hy => hfc y fun h => by
          rcases h with h | h
          · exact notMem_live hB.heap.1 hkl hc (fun e => hn (by rw [e, hbK]; simp)) hy h
          · have := Frame.blk_heap hCx hB.heap.1 hc
            simp only [Hole.Mem, Hole.stop] at hy; omega)
    have hPs := post0_slot hCx hPc (o := 0x1d0) (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (kapE V.R0 V.m0 V.rows t).length + BitVec.ofNat 64 (wd t)) h2
  all_goals try (obtain ⟨_, _, _, _, _, ⟨hBs, -⟩, -⟩ := id hPs
                 refine Shared.freePre_intro hBs.heap.1 htl ?_ ?_ ?_ ?_ <;>
                   simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]
                 rw [shl3 _ (by omega), hsz8])
  all_goals
    obtain ⟨g', hP2, hKe⟩ := post0_free hCx hPs (b := ⟨(r .x25).toNat, alignSize (8 * wd t)⟩)
      (by simp [hbK, hbt'])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [hae]; rfl)
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf])
      (by simp only [updReg_apply, reduceCtorEq, ite_false, Tactic.rf]; rw [shl3 _ (by omega), hsz8])
      hret2_14 hret2_16 hret2_15 hret2_17 r2 hret2_1
    have e1 : MachineState.getMem m2 (V.sp + 248#64) = 2684362760#64 := by
      obtain ⟨_, _, _, _, _, -, hTl2, -⟩ := id hP2
      have hs := hTl2.2.2.2.2.2
      rwa [show sl V.sp 0xf8 = V.sp + 248#64 from rfl, MachineState.getMem_setMem_ne (fun h => by
        have := congrArg BitVec.toNat h
        rw [show (V.sp + 248#64).toNat = V.sp.toNat + 248 from toNat_add_ofNat (by omega)] at this
        obtain ⟨a1, -, -, -⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
        rw [hae] at a1; simp only [AllocEnv.image] at a1; simp at this; omega)] at hs
    rw [e1]
  all_goals try decide
  all_goals try exact hWs.noCodeAt_of_code (by simp [hret2_17, hret1_18]) (by decide) (by decide)
  -- the facts both exits read
  all_goals
    have hne : (⟨(r .x21).toNat, alignSize (8 * kc (t + 1))⟩ : Hole) ≠
        ⟨(r .x25).toNat, alignSize (8 * wd t)⟩ :=
      fun h => by injection h with h1 h3; omega
    have hEr : (bK ++ bt).erase ⟨(r .x25).toNat, alignSize (8 * wd t)⟩ = bK := by
      rw [hbK, hbt', List.singleton_append, List.erase_cons_tail (by simpa using hne)]; simp
    rw [hEr] at hP2
    have hkl' := (List.mem_erase_of_ne hne).2 hkl
    have e464 : (V.sp + 464#64).toNat = V.sp.toNat + 464 := toNat_add_ofNat (by omega)
    obtain ⟨a1, -, -, -⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
    have hsl : ∀ o, o < 0x240 → o ≠ 0x1d0 → MachineState.getMem (MachineState.setMem m2 2684362760#64
        (MachineState.getMem m2 2684362760#64 - r2 .x11)) (sl V.sp o) = M.getMem (sl V.sp o) := fun o ho hn => by
      have := Frame.sl_toNat hCx (Λ := lay) (o := o) ho
      rw [hKe.1 o ho, MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [this, e464]; omega))]
      exact hfc _ fun h => by rcases h with h | h <;> (try simp only [Hole.Mem, Hole.stop] at h) <;> omega
    have hkw : ∀ i, i < (kapE V.R0 V.m0 V.rows t).length → MachineState.getMem (MachineState.setMem m2
        2684362760#64 (MachineState.getMem m2 2684362760#64 - r2 .x11)) (r .x21 + BitVec.ofNat 64 (8 * i)) =
        M.getMem (r .x21 + BitVec.ofNat 64 (8 * i)) := fun i hi => by
      have ea : (r .x21 + BitVec.ofNat 64 (8 * i)).toNat = (r .x21).toNat + 8 * i := toNat_add_ofNat (by omega)
      rw [hKe.2 _ hkl' _ (by simp only [Hole.Mem, Hole.stop]; rw [ea]; omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ea, e464]; omega))]
      exact hret1_14 _ fun h => by
        rcases h with h | h
        · omega
        · rw [hdst, hsz8] at h; omega
    have hnw : ∀ i, i < wd t → MachineState.getMem (MachineState.setMem m2 2684362760#64
        (MachineState.getMem m2 2684362760#64 - r2 .x11))
        (r .x21 + BitVec.ofNat 64 (8 * ((kapE V.R0 V.m0 V.rows t).length + i))) =
        BitVec.ofNat 64 (htt V.rows t) := fun i hi => by
      have ea : (r .x21 + BitVec.ofNat 64 (8 * ((kapE V.R0 V.m0 V.rows t).length + i))).toNat =
          (r .x21).toNat + 8 * ((kapE V.R0 V.m0 V.rows t).length + i) := toNat_add_ofNat (by omega)
      rw [hKe.2 _ hkl' _ (by simp only [Hole.Mem, Hole.stop]; rw [ea]; omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [ea, e464]; omega))]
      have e : r .x21 + BitVec.ofNat 64 (8 * ((kapE V.R0 V.m0 V.rows t).length + i)) =
          r .x21 + BitVec.ofNat 64 (kapE V.R0 V.m0 V.rows t).length <<< 3 + BitVec.ofNat 64 (8 * i) := by
        rw [shl3 _ (by omega), BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_add]
      rw [e, getMem_copy (k := i) (by rw [hdst]; omega) (by omega) (by rw [hdst, hsz8]; omega)
        (by rw [hsz8]; omega) (by rw [hsz8]; omega) hret1_16, bufU_get hT (by simp; omega)]
      simp
    have hK1 := bufW_app hK hroom (by have := htt_le V.rows t; omega) hkw hnw
    rw [← kap_succ _ _ _ ht] at hK1
    have hlen1 : (kapE V.R0 V.m0 V.rows (t + 1)).length = (kapE V.R0 V.m0 V.rows t).length + wd t := by
      simp only [kapE]; rw [kap_succ _ _ _ ht, List.length_append, List.length_replicate]
    have e108 := hsl 0x108 (by decide) (by decide)
  · -- the next table
    rcases Nat.lt_or_ge (t + 1) 6 with h6 | h6
    · refine k1 h6 _ _ g' _ ⟨h6, bK, post0_regs hP2 (Tactic.rf_get_x2 ..), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        (Tactic.rf_get_x18 ..).trans h18, Tactic.rf_get_x26 ..⟩
      · exact (hsl 0x1c0 (by decide) (by decide)).trans h1c0
      · rw [Tactic.rf_get_x21]; exact (hsl 0x1c8 (by decide) (by decide)).trans h1c8
      · rw [Tactic.rf_get_x21]; exact hK1
      · rw [Tactic.rf_get_x22, hlen1, BitVec.ofNat_add_ofNat]
      · rw [Tactic.rf_get_x22, hKe.1 0x1d0 (by decide)]; exact MachineState.getMem_setMem_eq ..
      · rw [Tactic.rf_get_x10, h27]; simp only [tP]; rw [e108, BitVec.add_assoc, BitVec.ofNat_add_ofNat, Nat.mul_succ]
      · rw [Tactic.rf_get_x8, h8]; simp only [tP]; rw [e108]
      · rw [Tactic.rf_get_x9]; exact h9a
      · intro i hi; rw [Tactic.rf_get_x9]; exact h9 i hi
    · exfalso; apply hc; rw [h27, h8]; simp only [tP]
      obtain rfl : t = 5 := by omega
      rw [BitVec.add_assoc]; rfl
  · -- the kappas done
    rcases Nat.lt_or_ge (t + 1) 6 with h6 | h6
    · exfalso
      rw [h27, h8] at hc; simp only [tP, BitVec.add_assoc] at hc
      have := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp hc)
      simp at this; omega
    · obtain rfl : t = 5 := by omega
      have e6 : tablesRust.take (5 + 1) = tablesRust := List.take_of_length_le (by decide +kernel)
      refine k2 rfl _ _ g' _ ⟨bK, post0_regs hP2 (Tactic.rf_get_x2 ..), ?_, ?_, ?_, Tactic.rf_get_x20 ..,
        Tactic.rf_get_x26 ..⟩
      · rw [← e6]; exact (hsl 0x1c0 (by decide) (by decide)).trans h1c0
      · rw [Tactic.rf_get_x21, ← e6]; exact hK1
      · rw [Tactic.rf_get_x22, hlen1, BitVec.ofNat_add_ofNat]

end KKE

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.KKE.segE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.KKE.segE

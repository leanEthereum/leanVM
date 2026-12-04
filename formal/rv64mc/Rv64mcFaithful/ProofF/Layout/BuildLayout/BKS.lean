/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.BKS

  **KS of `build_layout`** (`GKS`, labels 750 to 793): `keccak_shape` (table 5's height at `sp + 0xf0`), the kappas'
  buffer (`40` bytes, `allocate_first_fit` into `sp + 0x160`, `halt` on `Err`, the part's stop) with the five global
  columns' kappas, `used` raised, the kappas' loop registers, to `KT` at table `0`.

  ## Main results

  * `gKS`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.BMem
import Rv64mcFaithful.ProofF.Layout.BuildLayout.FH
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl getMem_sl_ne)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)

set_option hygiene false in
/-- The address disequalities of the part's reads and stores, from the facts `gKS` names. -/
local macro "ks_ne" : tactic => `(tactic| first
  | decide
  | (apply hus <;> decide) | (apply Ne.symm; apply hus <;> decide)
  | (apply hsb <;> decide) | (apply Ne.symm; apply hsb <;> decide)
  | (apply hps <;> decide) | (apply Ne.symm; apply hps <;> decide)
  | (apply hpu <;> decide) | (apply Ne.symm; apply hpu <;> decide)
  | (apply hp0 <;> decide) | (apply Ne.symm; apply hp0 <;> decide))

set_option hygiene false in
/-- Reads through the part's stores. -/
local macro "ks_rd" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp (disch := ks_ne) only [getMem_sl_ne,
  MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne, s38, s30, s28, s60, s108, h5] $[$loc]?)

set_option maxHeartbeats 410000 in
set_option rv_sym.heap true in
theorem gKS : GKS := by
  intro V L need hO D hS k r M g lv hC
  obtain ⟨bh, bT, bu, bl, bc, hHd, hTl, hV, s1, s2, s3, h20⟩ := id hC
  obtain ⟨hB, hF, hHt⟩ := hHd
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hAl := hO.fx.hA
  have hfr := hCx.fr
  have h2 := hB.hsp
  have hae := hCx.hae
  have eA : (2684362760#64 : Word).toNat = V.env.alloc.heap := by rw [hae]; rfl
  have ha := hO.callees.aff.site hae (g := g) (lv := lv) hB.heap.2.2.2 eA
  have hH := hO.callees.halt
  have hA' := AllocAtS.intro hB.heap.1
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 352#64).toNat = V.sp.toNat + 0x160 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 360#64).toNat = (V.sp + 352#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 368#64).toNat = (V.sp + 352#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have h40 : M.getMem (V.sp + 64#64) = 6#64 := hTl.2.2.1
  have h28 : M.getMem (V.sp + 40#64) = 6#64 := hTl.2.1
  have h60 : M.getMem (V.sp + 96#64) = M.getMem (V.sp + 264#64) := hTl.2.2.2.2.1
  obtain ⟨hG, hl6, f20, f30, f38, f48, f70⟩ := hF
  -- table 5's height
  have hinH : ∀ c ∈ bh, c ∈ lv := fun c hc => hB.heap.2.1.symm.subset (List.mem_append_left _
    (List.mem_append_left _ hc))
  obtain ⟨-, hw5, ha5, -⟩ := buf_acc hWs hHt hB.heap.1 hinH (t := 40) (by omega)
  have hhl : ((hts V.rows).take 6).length = 6 := by simp [hts, hl6, tableLogFloorsRust]
  have hv5 := bufU_get hHt (show 5 < ((hts V.rows).take 6).length by omega)
  have hall : ∀ x ∈ hts V.rows, x ≤ 64 := by
    intro x hx
    unfold hts at hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := List.mem_map.1 hx
    have hb : b ∈ tableLogFloorsRust := (List.of_mem_zip hab).2
    have : b ≤ 9 := by simp [tableLogFloorsRust] at hb; omega
    have := FH.log_le a
    simp only; omega
  have hh5 : (hts V.rows).getD 5 0 ≤ 64 := by
    rw [List.getD_eq_getElem?_getD]
    cases h : (hts V.rows)[5]? with
    | none => simp
    | some x => simpa using hall x (List.mem_of_getElem? h)
  have h5 : M.getMem (M.getMem (V.sp + 104#64) + 40#64) = BitVec.ofNat 64 ((hts V.rows).getD 5 0) := by
    have e : ((hts V.rows).take 6)[5]'(by omega) = (hts V.rows).getD 5 0 := by
      have : 5 < (hts V.rows).length := by simp [hts, hl6, tableLogFloorsRust]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]
    rw [← e]; exact hv5
  have hk0 : kapE V.R0 V.m0 V.rows 0 = [(V.R0 .x12).toNat, (V.R0 .x12).toNat, (V.R0 .x12).toNat,
      lgb (nbc V.m0 V.R0), (hts V.rows).getD 5 0 + 6] := by
    simp only [kapE, kap, List.take_zero, columnKappasRust, List.foldl_nil, keccakShapeOf, keccakDepthRust,
      slotBits_twelve]
    rfl
  have hlb : lgb (nbc V.m0 V.R0) ≤ 30 := by
    obtain ⟨L', hL', g1, g2, g3, g4, g5⟩ := hG
    simp only [lgb, hL', Option.getD_some]; omega
  unfold At Frame.At
  have hR := And.intro h2 h20
  rv_introT hR
  rv_symTH hp stop [1588, 2860, 1802] with [hL, hAl] using [ha, hH]
  · exact absurd hc (by rw [h40]; decide)
  all_goals try exact hw5
  all_goals try exact ha5 rfl
  · exact hB.static
  · -- `Err`: the part's stop
    intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    unfold Room at hr ⊢
    rw [show cKS = alignSize 40 from rfl] at hr
    rw [show (40#64 : Word).toNat = 40 from rfl]
    omega
  -- `Ok`: the block
  all_goals
    obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 (by first | exact hc_2 | exact hc)
    have hq := hN.ptr (V.sp + 352#64) rfl
    have hD := hN.done (V.sp + 368#64) e16
    simp only [show (40#64 : Word).toNat = 40 from rfl, show (8#64 : Word).toNat = 8 from rfl] at hD
    subst hq
    have hwf := hWs.winFacts
    unfold WinFacts at hwf
    have hst := V.env.static_setMem hret1_15 (a := 2684362760#64)
      (v := MachineState.getMem m1 2684362760#64 + MachineState.getMem m1 (V.sp + 368#64)) (by rw [eA]; omega)
    have hBu := (Frame.allocS hCx (o := 0x160) (by decide) (by decide) hB hret1_14 hD hst hret1_17 (r' := r) h2
      trivial).1
    have hal := le_alignSize 40
    have hhi := hD.hi
    have hE : BufW 8 UEl (MachineState.setMem m1 2684362760#64 (MachineState.getMem m1 2684362760#64 +
        MachineState.getMem m1 (V.sp + 368#64))) (MachineState.getMem m1 (V.sp + 352#64)) 5 ([] : List Nat)
        [⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize 40⟩] :=
      ⟨[⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize 40⟩], [], by simp, by omega, by omega,
        .inr ⟨by omega, _, rfl, rfl, rfl⟩, rfl, fun k hk => absurd hk (by simp), by simp⟩
    have hacc : ∀ t, t + 8 ≤ 40 →
        inWindow (MachineState.getMem m1 (V.sp + 352#64) + BitVec.ofNat 64 t) 8 = true ∧
        (t % 8 = 0 → (MachineState.getMem m1 (V.sp + 352#64) + BitVec.ofNat 64 t).toNat % 8 = 0) := fun t ht => by
      obtain ⟨-, w, a, -⟩ := buf_acc hWs hE hBu.heap.1 (fun b hb => by simp at hb; simp [hb]) (t := t) (by omega)
      exact ⟨w, a⟩
    have h0 := hacc 0 (by decide)
    simp only [BitVec.add_zero] at h0
  all_goals try first
    | exact (hacc _ (by decide)).1
    | exact (hacc _ (by decide)).2 rfl
    | exact h0.1
    | exact hWs.noCodeAt_of_code (by simp [hret1_17]) (hacc _ (by decide)).1 (by decide)
    | exact hWs.noCodeAt_of_code (by simp [hret1_17]) h0.1 (by decide)
    | exact h0.2 trivial
  -- the words read after the call
  all_goals
    have s38 : MachineState.getMem m1 (V.sp + 56#64) = V.R0 .x12 :=
      (Frame.site_keep hCx hret1_14 (o := 0x160) (o' := 0x38) (by decide) (by decide) (by decide)).trans f38
    have s30 : MachineState.getMem m1 (V.sp + 48#64) = BitVec.ofNat 64 (lgb (nbc V.m0 V.R0)) :=
      (Frame.site_keep hCx hret1_14 (o := 0x160) (o' := 0x30) (by decide) (by decide) (by decide)).trans f30
    have s28 : MachineState.getMem m1 (V.sp + 40#64) = 6#64 :=
      (Frame.site_keep hCx hret1_14 (o := 0x160) (o' := 0x28) (by decide) (by decide) (by decide)).trans h28
    have s60 : MachineState.getMem m1 (V.sp + 96#64) = M.getMem (V.sp + 264#64) :=
      (Frame.site_keep hCx hret1_14 (o := 0x160) (o' := 0x60) (by decide) (by decide) (by decide)).trans h60
    have s108 : MachineState.getMem m1 (V.sp + 264#64) = M.getMem (V.sp + 264#64) :=
      Frame.site_keep hCx hret1_14 (o := 0x160) (o' := 0x108) (by decide) (by decide) (by decide)
    have hsp : 2684362760 + 48 ≤ V.sp.toNat := by
      have := (imgFacts hae).1; have := (imgFacts hae).2.1; omega
    have htop : V.env.alloc.top = 0x78000000 := (imgFacts hae).2.2.2.2.2.2.2.2.2.2.2
    have hpb := hWs.top_le
    have hus : ∀ o, o < 0x240 → V.sp + BitVec.ofNat 64 o ≠ 2684362760#64 := fun o ho =>
      Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; simp only [BitVec.toNat_ofNat]; omega)
    have hsb : ∀ o k, o < 0x240 → k < 40 →
        V.sp + BitVec.ofNat 64 o ≠ MachineState.getMem m1 (V.sp + 352#64) + BitVec.ofNat 64 k := fun o k ho hk =>
      Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega), toNat_add_ofNat (by omega)]; omega)
    have hps : ∀ o, o < 0x240 → V.sp + BitVec.ofNat 64 o ≠ MachineState.getMem m1 (V.sp + 352#64) := fun o ho =>
      Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)
    have hpu : ∀ k, k < 40 → MachineState.getMem m1 (V.sp + 352#64) + BitVec.ofNat 64 k ≠ 2684362760#64 :=
      fun k hk => Tactic.ne_of_toNat (by
        rw [toNat_add_ofNat (by omega)]; simp only [BitVec.toNat_ofNat]; omega)
    have hp0 : ∀ k, 0 < k → k < 40 →
        MachineState.getMem m1 (V.sp + 352#64) + BitVec.ofNat 64 k ≠ MachineState.getMem m1 (V.sp + 352#64) :=
      fun k h0 hk => Tactic.ne_of_toNat (by rw [toNat_add_ofNat (by omega)]; omega)
  · ks_rd at hc
    exact absurd hc (by decide)
  ks_rd
  -- `used` first, next to the allocation
  rw [setMem_comm _ (hpu 32 (by decide)), setMem_comm _ (hus 240 (by decide))]
  rw [show cKS = alignSize 40 from rfl] at k
  have hK' := (Frame.allocS hCx (o := 0x160) (by decide) (by decide) hB hret1_14 hD hst hret1_17 (r' := r) h2
    trivial).2
  have hblk : ∀ j, j < 40 → Hole.Mem ⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize 40⟩
      (MachineState.getMem m1 (V.sp + 352#64) + BitVec.ofNat 64 j).toNat := fun j hj => by
    simp only [Hole.Mem, Hole.stop]; rw [toNat_add_ofNat (by omega)]; omega
  have hb0 : Hole.Mem ⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize 40⟩
      (MachineState.getMem m1 (V.sp + 352#64)).toNat := by simp only [Hole.Mem, Hole.stop]; omega
  have hP1 := cx_post0 (Bn := [⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize 40⟩]) (r' := r) hC
    (fun B hB0 => Frame.base_keep hCx (Frame.allocS hCx (o := 0x160) (by decide) (by decide) hB0 hret1_14 hD hst
      hret1_17 (r' := r) h2 trivial).1 (lo := 0xf0) (hi := 0xf8)
      (FrameW.setMem (FrameW.refl _ _) (Frame.fw_sl hCx (by decide) (by decide) (by decide))) (by decide)
      (by decide) (by simp only [MachineState.code_setMem]) h2 trivial)
    (fun o ho hne => by
      have ho' : o < 0x160 := by simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega
      have := Frame.sl_toNat hCx (Λ := lay) (o := o) (show o < 0x240 by omega)
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [this, toNat_add_ofNat (by omega)]; omega))]
      exact hK'.1 o (show o < 0x240 by omega) (.inl ho'))
    (fun c hc y hy => by
      have := Frame.blk_heap hCx hB.heap.1 hc
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by
        rw [toNat_add_ofNat (by omega)]; simp only [Hole.Mem, Hole.stop] at hy; omega))]
      exact hK'.2 c hc y hy)
    (MachineState.getMem_setMem_eq ..)
  have hP2 := post0_store hCx hP1 (List.mem_singleton_self _) (hblk 32 (by decide))
    (BitVec.ofNat 64 ((hts V.rows).getD 5 0) + 6#64) h2
  have hP3 := post0_store hCx hP2 (List.mem_singleton_self _) hb0 (V.R0 .x12) h2
  have hP4 := post0_store hCx hP3 (List.mem_singleton_self _) (hblk 8 (by decide)) (V.R0 .x12) h2
  have hP5 := post0_store hCx hP4 (List.mem_singleton_self _) (hblk 16 (by decide)) (V.R0 .x12) h2
  have hP6 := post0_store hCx hP5 (List.mem_singleton_self _) (hblk 24 (by decide))
    (BitVec.ofNat 64 (lgb (nbc V.m0 V.R0))) h2
  have hP7 := post0_slot hCx hP6 (o := 0x1c0) (by decide) (by decide) (by decide) 5#64 h2
  have hP8 := post0_slot hCx hP7 (o := 0x1c8) (by decide) (by decide) (by decide)
    (MachineState.getMem m1 (V.sp + 352#64)) h2
  have hP9 := post0_slot hCx hP8 (o := 0x1d0) (by decide) (by decide) (by decide) 5#64 h2
  refine k _ _ g' _ ⟨by decide, _, post0_slot hCx hP8 (o := 0x1d0) (by decide) (by decide) (by decide) 5#64
    (Tactic.rf_get_x2 ..), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Tactic.rf_get_x18 .., Tactic.rf_get_x26 ..⟩
  · ks_rd; rfl
  · rw [Tactic.rf_get_x21]; ks_rd
  · rw [Tactic.rf_get_x21, hk0, show capAfter 5 5 ((tablesRust.take 0).map (·.width)) = 5 from rfl]
    refine ⟨[⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize 40⟩], [[], [], [], [], []], by simp,
      by decide, by omega, .inr ⟨by omega, _, rfl, rfl, rfl⟩, by simp, fun j hj _ => ?_, by simp⟩
    simp only [List.length_cons, List.length_nil] at hj
    interval_cases j
    · refine ⟨BitVec.isLt _, ?_, rfl⟩
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      ks_rd; simp
    · refine ⟨BitVec.isLt _, ?_, rfl⟩
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      ks_rd; simp
    · refine ⟨BitVec.isLt _, ?_, rfl⟩
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      ks_rd; simp
    · refine ⟨by simp only [List.getElem_cons_succ, List.getElem_cons_zero]; omega, ?_, rfl⟩
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      ks_rd
    · refine ⟨by simp only [List.getElem_cons_succ, List.getElem_cons_zero]; omega, ?_, rfl⟩
      simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      ks_rd; simp [BitVec.ofNat_add]
  · rw [Tactic.rf_get_x22, hk0]; rfl
  · rw [Tactic.rf_get_x22]; exact MachineState.getMem_setMem_eq ..
  · rw [Tactic.rf_get_x10]; simp only [tP, sl]; ks_rd; simp
  · rw [Tactic.rf_get_x8]; simp only [tP, sl]; ks_rd
    rw [show (6#64 <<< 6 + 6#64 <<< 4 : Word) = BitVec.ofNat 64 (80 * 6) by decide]
  · rw [Tactic.rf_get_x9]; exact hO.fx.hWa
  · rw [Tactic.rf_get_x9, hO.fx.hWa]; exact widths_mem hO.fx

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gKS' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gKS

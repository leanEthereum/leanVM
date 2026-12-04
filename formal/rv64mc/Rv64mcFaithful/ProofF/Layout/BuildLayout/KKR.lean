/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.KKR

  **The kappas' `reserve` for table `t`** (labels 850 to 858, in `GKT`): where the kappas lack room for table `t`'s
  width, `do_reserve` of `w` (`FReserve.reserve_call`, header at `sp + 0x1c0`, the part's stop at the bound raised by
  `rsvC`), the kappas' pointer and length reloaded, to label 872 at capacity `kc (t + 1)`.

  ## Main results

  * `kc_succ`, `segR`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.KKS

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl tab getMem_sl_ne)
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)

/-- **The kappas' capacity after table `t`**: `reserve`'s of `w` from the one before. -/
theorem kc_succ (lm lb : Nat) (rows : List Word) {t : Nat} (ht : t < 6) :
    kc (t + 1) = rsvCap (kc t) (kap lm lb rows t).length (wd t) := by
  simp only [kc]
  rw [take_succ_tab ht, List.map_append, List.map_singleton, capAfter_append, kap_length]

namespace KKR

variable {V : Ent} {L : Link} {need : Nat}

set_option rv_sym.heap true in
/-- **Labels 850 to 858**: the kappas' `reserve` of table `t`'s width, to label 872. -/
theorem segR (hO : Ok V L need) {D t : Nat}
    (hS : Stops V (D + rsvC 8 (kc t) (kapE V.R0 V.m0 V.rows t).length (wd t)))
    (k : ∀ r M g lv, KM V (D + rsvC 8 (kc t) (kapE V.R0 V.m0 V.rows t).length (wd t)) t (kc (t + 1)) r M g lv →
      At V 1744 r M) :
    ∀ r M g lv, KM V D t (kc t) r M g lv → ¬ wd t ≤ kc t - (kapE V.R0 V.m0 V.rows t).length →
      At V 1700 r M := by
  intro r M g lv ⟨ht, bK, bt, hP0, h1c0, h1c8, hK, h22, h1d0, hT, h19, h23, h24, h27, h8, h9a, h9, h18, h26, h20⟩ hroom
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, -⟩, -⟩ := id hP0
  have h2 := hB.hsp
  have hw92 := (tab_facts.1 t ht).2.2
  have hnc := kc_succ (V.R0 .x12).toNat (lgb (nbc V.m0 V.R0)) V.rows ht
  obtain ⟨nR, hRC, hnR⟩ := hO.callees.reserve
  have hold := uel_blocks hK
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h22 (And.intro h23 h26))
  rv_introT hR
  rv_symTH hp stop [1711] with [hL]
  refine FReserve.reserve_call (El := UEl) (sz := 8) (Bo := bh ++ (bT ++ bu ++ bl ++ bc) ++ bt) hCx hRC
    (by show 0x240 + nR ≤ need; omega) uel_move (by decide) (by decide) (n := wd t) hroom
    (by simp only [wd]; omega) (by decide) hS
    (Frame.base_perm { hB with hsp := Tactic.rf_get_x2 .. } (by
      rw [← hold]; simp only [List.append_assoc, List.perm_append_left_iff]; exact List.perm_append_comm)) hK
    (fun b hb => .inr (by rw [← hold]; exact hb)) (by rw [hold]; unfold Alloc.Hyps.oldBlocks; split <;> simp)
    (pc := 1711) (by body_at) (callee_site hL.doReserveAndHandleGlobal hL.s25 (Tactic.rf_get_x1 ..))
    (o := 0x1c0) (by decide) (by decide) (by decide) h1c0 h1c8 (Tactic.rf_get_x10 ..) (Tactic.rf_get_x11 ..)
    (Tactic.rf_get_x12 ..) (Tactic.rf_get_x13 ..) ?_
  intro r' M' g' lv' q hB' hc' hq' ⟨E', _, hbsE, hV'⟩ habi hK'
  have eE : E' = [] := by
    have := hbsE; rw [hold] at this
    exact List.append_cancel_left (this.symm.trans (List.append_nil _).symm)
  subst eE
  obtain ⟨a2, a8, a9, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27⟩ := habi
  simp only [Tactic.rf_get_x8, Tactic.rf_get_x9, Tactic.rf_get_x18, Tactic.rf_get_x19, Tactic.rf_get_x20,
    Tactic.rf_get_x21, Tactic.rf_get_x22, Tactic.rf_get_x23, Tactic.rf_get_x24, Tactic.rf_get_x25,
    Tactic.rf_get_x26, Tactic.rf_get_x27] at a8 a9 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27
  have hBo : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ bc), b ∈ bh ++ (bT ++ bu ++ bl ++ bc) ++ bt := fun b hb =>
    List.mem_append_left _ hb
  obtain ⟨g'', hP1⟩ := post0_rsv hCx hP0 (Bo := bh ++ (bT ++ bu ++ bl ++ bc))
    (Frame.base_perm hB (by simp)) (Frame.base_perm hB' (by
      simp only [List.append_assoc, List.perm_append_left_iff]; exact List.perm_append_comm))
    (hK'.mono hBo) (fun o ho => by simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho; omega)
  have hkb : ∀ y, Rv64mc.ProofF.Layout.InBlocks bt y → M'.getMem y = M.getMem y := fun y ⟨c, hc, hm⟩ =>
    hK'.2 c (List.mem_append_right _ hc) y hm
  have e1d0 := hK'.1 0x1d0 (by decide) (.inr (by decide))
  have e108 := hK'.1 0x108 (by decide) (.inl (by decide))
  unfold Frame.At
  have hR3 := And.intro a2 (And.intro a19 (And.intro a23 (And.intro a24 (And.intro a25 a27))))
  rv_introT hR3
  rv_symTH hp stop [1744] with [hL]
  refine k _ _ g'' _ ⟨ht, _, bt, post0_regs hP1 (Tactic.rf_get_x2 ..), by rw [hnc]; exact hc', rfl, ?_, ?_, ?_,
    bufW_keep uEl_keep hT hkb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hq2 : M'.getMem (V.sp + 456#64) = q := hq'
    rw [Tactic.rf_get_x21, hq2, hnc]; exact hV'
  · rw [Tactic.rf_get_x22]; exact e1d0.trans (h1d0.trans h22)
  · rw [Tactic.rf_get_x22]
  · rw [Tactic.rf_get_x19]; exact h19
  · rw [Tactic.rf_get_x23]
  · rw [Tactic.rf_get_x24]; exact h24
  · rw [Tactic.rf_get_x27, h27]; simp only [tP]; rw [e108]
  · rw [Tactic.rf_get_x8, a8, h8]; simp only [tP]; rw [e108]
  · rw [Tactic.rf_get_x9, a9]; exact h9a
  · intro i hi; rw [Tactic.rf_get_x9, a9]; exact h9 i hi
  · rw [Tactic.rf_get_x18, a18, h18]
  · rw [Tactic.rf_get_x26, a26]
  · rw [Tactic.rf_get_x20, a20, h20]

end KKR

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.KKR.segR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.KKR.segR

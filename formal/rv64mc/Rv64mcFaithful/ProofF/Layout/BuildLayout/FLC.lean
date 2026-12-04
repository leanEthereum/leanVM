/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.FLC

  **LC of `build_layout`** (`GLC`, labels 489 to 514): pull's form `k < nf` read (its term count `nt`, never `0` by
  `counts_pos`), the clone's terms' buffer (`40 nt` bytes, `allocate_first_fit` into `sp + 0x160`, `halt` on `Err`,
  the part's stop), `used` raised, to pull's term loop head `LT` at term `0`.

  ## Main results

  * in `FLC`: `S994`, `segA`, `segB`
  * `gLC`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.FUC

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)
open Rv64mc.ProofF.Layout.Tables (sl getMem_sl_ne)
open Rv64mc.ProofF.Layout.Frame (KpO)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)
open FUF (tlp_move)
open FUC (x40 fEl_keep fm_at ntm_lt tlp_regs)

namespace FLC

variable {V : Ent} {L : Link} {need : Nat}

/-- **Label 497** at form `k` of pull's flush `j`: `LC`'s facts, the term count `nt` in `s3`, the terms' pointer in
`s7`, `40 nt` in `s9`; the words read from the tables' value in blocks in use. -/
def S994 (V : Ent) (D t j k : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  j < nfl true t ∧ k < nfm true t j ∧ 0 < ntm true t j k ∧ 40 * ntm true t j k < 2 ^ 64 ∧ ∃ bF,
    TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t (vcap (·.flushes.push.length) (t + 1))
      (vcap (·.flushes.pull.length) (t + 1)) (vcap (·.countColumns.length) t) (blk V.rows (t + 1)).1
      ((blk V.rows t).2.1 ++ ((fls true t).take j).map (bb V.rows t)) (blk V.rows t).2.2 bF r M g lv ∧
    BufW GenF.Layouts.Form.byteSize FormAtH M (M.getMem (sl V.sp 0xd8)) (nfm true t j) ((cds true t j).take k) bF ∧
    r .x9 = fmP M (flP V.sp M true t j) k ∧
    M.getMem (sl V.sp 0xe0) = fmP M (flP V.sp M true t j) (nfm true t j) ∧ r .x22 = BitVec.ofNat 64 k ∧
    r .x8 = BitVec.ofNat 64 (nfm true t j - k) ∧ M.getMem (sl V.sp 0xa0) = BitVec.ofNat 64 (nfm true t j) ∧
    M.getMem (sl V.sp 0xa8) = BitVec.ofNat 64 j ∧
    M.getMem (sl V.sp 0xb0) = BitVec.ofNat 64 ((blk V.rows t).2.1.length + j) ∧
    M.getMem (sl V.sp 0x128) = BitVec.ofNat 64 (blk V.rows (t + 1)).1.length ∧
    M.getMem (sl V.sp 0xb8) = BitVec.ofNat 64 (blk V.rows (t + 1)).1.length ∧
    M.getMem (sl V.sp 0x90) = M.getMem (sl V.sp 0x138) ∧
    M.getMem (sl V.sp 0x158) = BitVec.ofNat 64 (blk V.rows t).2.2.length ∧
    M.getMem (sl V.sp 0x80) = BitVec.ofNat 64 (nfl true t) ∧
    M.getMem (sl V.sp 0x98) = M.getMem (tP V.sp M t + 0x38#64) ∧ M.getMem (sl V.sp 0x78) = BitVec.ofNat 64 t ∧
    r .x19 = BitVec.ofNat 64 (ntm true t j k) ∧ r .x23 = M.getMem (fmP M (flP V.sp M true t j) k + 8#64) ∧
    r .x25 = BitVec.ofNat 64 (40 * ntm true t j k) ∧ (∃ b ∈ lv, b.Mem (tP V.sp M t + 0x38#64).toNat) ∧
    (∃ b ∈ lv, b.Mem (flP V.sp M true t j + 8#64).toNat) ∧
    ∃ b ∈ lv, b.Mem (fmP M (flP V.sp M true t j) k + 8#64).toNat

set_option rv_sym.heap true in
/-- **Labels 489 to 496**: form `k`'s header read (`k < nf`, so 418 is not taken; its term count never `0`:
`counts_pos`, so 553 is not taken). -/
theorem segA (hO : Ok V L need) {D t j k : Nat} (kS : ∀ r M g lv, S994 V D t j k r M g lv → At V 994 r M) :
    From V (V.on LC D t j k) 978 := by
  intro r M g lv ⟨hj, hk, bF, hT, hFb, h9, he0, h22, h8, ha0, ha8, hb0, h128, hb8, h90, h158, h80, h98, h78⟩
  have hTc := hT
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := hTc
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ bF), b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hbT : ∀ b ∈ bT, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hpos := ((counts_pos.1 t ht).2.2.2.2 j hj).2 k hk
  have hnf : (cds true t j).length < 1000 := FUF.nfm_lt true t ht j hj
  obtain ⟨⟨bP, -, hbPl, hmP⟩, hA8, -, -⟩ := FUF.fl_at hWs hB.heap.1 hbT hTl true ht hj
  simp only [ite_true] at hmP hA8
  obtain ⟨-, -, b8, -, hb8l, hm8⟩ := hA8 8 (.inl rfl)
  obtain ⟨hF8, hnt, hn64⟩ := fm_at hWs hB.heap.1 hbT hTl true ht hj hk
  obtain ⟨w8, l8, c8, -, hc8l, hmc8⟩ := hF8 8 (.inl rfl)
  obtain ⟨w16, l16, -⟩ := hF8 16 (.inr rfl)
  simp only [sl] at he0
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h9 (And.intro h22 h8))
  rv_introT hR
  rv_symTH hp stop [994, 836, 1106] with [hL]
  · rw [he0] at hc
    exact absurd (add_ofNat_inj (by omega) (by omega) hc) (by omega)
  · exact w16
  · exact absurd (ofNat_eq_zero (by omega) (hnt.symm.trans hc)) (by omega)
  · exact w8
  refine kS _ _ g lv ⟨hj, hk, hpos, hn64, bF, tlp_regs hT (Tactic.rf_get_x2 ..), hFb, Tactic.rf_get_x9 .., he0,
    Tactic.rf_get_x22 .., Tactic.rf_get_x8 .., ha0, ha8, hb0, h128, hb8, h90, h158, h80, h98, h78, ?_, ?_, ?_,
    ⟨bP, hbPl, hmP⟩, ⟨b8, hb8l, hm8⟩, ⟨c8, hc8l, hmc8⟩⟩
  · rw [Tactic.rf_get_x19, hnt]
  · rw [Tactic.rf_get_x23]
  · rw [Tactic.rf_get_x25, hnt, x40 hn64]

set_option rv_sym.heap true in
/-- **Labels 497 to 514**: the clone's terms' buffer (`40 nt` bytes, `allocate_first_fit` into `sp + 0x160`, `halt`
on `Err`, the part's stop), `used` raised, its pointer at `sp + 0xe8`, to `LT` at term `0`. -/
theorem segB (hO : Ok V L need) {D t j k : Nat} (hS : Stops V (D + cC true t j k))
    (kU : From V (V.on LT (D + cC true t j k) t j k 0) 1056) :
    ∀ r M g lv, S994 V D t j k r M g lv → At V 994 r M := by
  intro r M g lv ⟨hj, hk, hpos, hn64, bF, hT, hFb, h19, he0, h22, h8, ha0, ha8, hb0, h128, hb8, h90, h158, h80, h98,
    h78, h20, h18, h23, ⟨bP, hbP, hmP⟩, ⟨b8, hb8l, hm8⟩, ⟨c8, hc8l, hmc8⟩⟩
  have hTc := hT
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := hTc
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
  have hf8 : M.getMem (sl V.sp 0xf8) = 2684362760#64 := hTl.2.2.2.2.2
  simp only [sl] at hf0
  have hsz : (BitVec.ofNat 64 (40 * ntm true t j k)).toNat = 40 * ntm true t j k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hcC : cC true t j k = alignSize (40 * ntm true t j k) := by
    simp only [cC, bufCost, GenF.Layouts.VecUsizeE.byteSize, Nat.pos_iff_ne_zero.1 hpos, ite_false]
  rw [hcC] at hS kU
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h19 (And.intro h20 (And.intro h18 (And.intro h22 (And.intro h8 h23)))))
  rv_introT hR
  rv_symTH hp stop [1056] with [hL, hAl] using [ha, hH]
  · exact hB.static
  · rw [hsz]; have := ntm_lt true t ht j hj k hk; simp only [show (8#64 : Word).toNat = 8 from rfl]; omega
  · intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    rw [hsz]
    unfold Room at hr ⊢
    omega
  all_goals have e1 : MachineState.getMem m1 (V.sp + 248#64) = 2684362760#64 :=
    (Frame.site_keep hCx hret1_14 (o := 0x160) (o' := 0xf8) (by decide) (by decide) (by decide)).trans hf8
  all_goals rw [e1]
  all_goals try decide
  all_goals try exact hWs.noCodeAt_of_code hret1_17 (by decide) (by decide)
  obtain ⟨q, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
  have hq := hN.ptr (V.sp + 352#64) rfl
  have hD := hN.done (V.sp + 368#64) e16
  simp only [hsz, show (8#64 : Word).toNat = 8 from rfl] at hD
  subst hq
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have hst := V.env.static_setMem hret1_15 (a := 2684362760#64)
    (v := MachineState.getMem m1 2684362760#64 + MachineState.getMem m1 (V.sp + 368#64)) (by rw [eA]; omega)
  have hBm := fun B (hB0 : Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) =>
    (Frame.allocS hCx (o := 0x160) (by decide) (by decide) hB0 hret1_14 hD hst hret1_17 h2 trivial).1
  have hB1 := hBm _ hB
  have hK := (Frame.allocS hCx (o := 0x160) (by decide) (by decide) hB hret1_14 hD hst hret1_17 h2 trivial).2
  generalize MachineState.setMem m1 2684362760#64
    (MachineState.getMem m1 2684362760#64 + MachineState.getMem m1 (V.sp + 368#64)) = Ma at hBm hB1 hK ⊢
  generalize hMf : Ma.setMem (V.sp + 232#64) (MachineState.getMem m1 (V.sp + 352#64)) = Mf
  have hfw : FrameW (Frame.FW V.toEnt 0xe8 0xf0) Ma Mf := by
    rw [← hMf]
    exact FrameW.setMem (FrameW.refl _ _) (Frame.fw_sl hO.fx.ctx (by decide) (by decide) (by decide))
  have hcd : Mf.code = Ma.code := by rw [← hMf]; simp only [MachineState.code_setMem]
  have sk : ∀ o, o < 0x240 → o ≠ 0xe8 →
      Mf.getMem (V.sp + BitVec.ofNat 64 o) = Ma.getMem (V.sp + BitVec.ofNat 64 o) := fun o ho h1 => by
    rw [← hMf, getMem_sl_ne (FOT.ofNat_ne (by omega) (by decide) h1)]
  have se8 : Mf.getMem (V.sp + 232#64) = MachineState.getMem m1 (V.sp + 352#64) := by
    rw [← hMf]; simp only [MachineState.getMem_setMem_eq]
  have hWr : ∀ x, Frame.FW V.toEnt 0xe8 0xf0 x → V.sp.toNat + lay.lo ≤ x.toNat ∧ x.toNat < V.sp.toNat + lay.hi :=
    fun x hx => by
      unfold Frame.FW at hx; change V.sp.toNat + _ ≤ _ ∧ _ < V.sp.toNat + _ at hx
      exact ⟨by show V.sp.toNat + 0x20 ≤ _; omega, by show _ < V.sp.toNat + 0x1d8; omega⟩
  have hWl : ∀ x, Frame.FW V.toEnt 0xe8 0xf0 x → V.sp.toNat ≤ x.toNat := fun x hx => (hWr x hx).1.trans' (by omega)
  have hS0 : ∀ o, o < 0x160 → o ≠ 0xe8 → Mf.getMem (sl V.sp o) = M.getMem (sl V.sp o) :=
    fun o h1 h2 => (sk o (by omega) h2).trans (hK.1 o (by show o < 0x240; omega) (.inl h1))
  have hkk : ∀ b ∈ lv, ∀ a : Word, b.Mem a.toNat → Mf.getMem a = M.getMem a := fun b hb a hm =>
    (FOT.frame_bk hO hB1.heap.1 hfw hWl (X := [b]) (by simp [hb]) a ⟨b, by simp, hm⟩).trans (hK.2 b hb a hm)
  have e108 : Mf.getMem (sl V.sp 0x108) = M.getMem (sl V.sp 0x108) := hS0 0x108 (by decide) (by decide)
  have etP : tP V.sp Mf t = tP V.sp M t := by simp only [tP, e108]
  have eP : Mf.getMem (tP V.sp M t + 56#64) = M.getMem (tP V.sp M t + 56#64) := hkk bP hbP _ hmP
  have eflP : flP V.sp Mf true t j = flP V.sp M true t j := by
    simp only [flP, etP, ite_true]; rw [eP]
  have eF8 : Mf.getMem (flP V.sp M true t j + 8#64) = M.getMem (flP V.sp M true t j + 8#64) := hkk b8 hb8l _ hm8
  have efm : fmP Mf (flP V.sp Mf true t j) = fmP M (flP V.sp M true t j) := by
    funext i; simp only [fmP]; rw [eflP, eF8]
  have eT8 : Mf.getMem (fmP M (flP V.sp M true t j) k + 8#64) = M.getMem (fmP M (flP V.sp M true t j) k + 8#64) :=
    hkk c8 hc8l _ hmc8
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ bF), b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hal := le_alignSize (40 * ntm true t j k)
  have hhi := hD.hi
  refine kU _ _ g' (⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize (40 * ntm true t j k)⟩ :: lv)
    ⟨hj, hk, hpos, bF, [⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize (40 * ntm true t j k)⟩], ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hs : ∀ p ∈ FOT.tlpSlots, Mf.getMem (sl V.sp p) = M.getMem (sl V.sp p) := by
      intro p hp
      simp only [FOT.tlpSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
      exact hS0 p (by omega) (by omega)
    exact tlp_move hT (fun B hB0 => Frame.base_keepW hCx (hBm B hB0) hfw hWr hcd (Tactic.rf_get_x2 ..) trivial) hs hkk
  · rw [hS0 0xd8 (by decide) (by decide)]
    exact bufW_keep fEl_keep hFb fun y ⟨b, hb, hm⟩ => hkk b (hin b (by simp [hb])) y hm
  · rw [List.take_zero]
    have h1 := hhi; have h2 := hal; have h3 := hn64; have h4 := hpos
    simp only [ntm] at h1 h2 h3 h4
    simp only [BufW, GenF.Layouts.VecUsizeE.byteSize, sl] at h3 ⊢
    rw [se8]
    exact ⟨[⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize (40 * ntm true t j k)⟩], [], by simp,
      by omega, by omega, .inr ⟨by omega, _, rfl, rfl, rfl⟩, rfl, fun k hk => absurd hk (by simp), by simp⟩
  · rw [Tactic.rf_get_x21]; simp only [sl]; rw [se8]
  · rw [Tactic.rf_get_x23, efm]; simp [tmP, eT8]
  · rw [Tactic.rf_get_x20]; rfl
  · rw [Tactic.rf_get_x25]; rfl
  · rw [Tactic.rf_get_x19]
  · rw [Tactic.rf_get_x9, efm]
  · rw [efm, hS0 0xe0 (by decide) (by decide)]; exact he0
  · rw [Tactic.rf_get_x22]
  · rw [Tactic.rf_get_x8]
  all_goals try rw [etP, eP]
  all_goals try rw [hS0 0x138 (by decide) (by decide)]
  all_goals rw [hS0 _ (by decide) (by decide)]
  all_goals first
    | exact ha0 | exact ha8 | exact hb0 | exact h128 | exact hb8 | exact h90 | exact h158 | exact h80 | exact h98
    | exact h78

end FLC

/-- **LC** (labels 489 to 514). -/
theorem gLC : GLC := fun _ _ _ hO _ _ _ _ _ hS k => FLC.segA hO (FLC.segB hO hS k)

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gLC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gLC

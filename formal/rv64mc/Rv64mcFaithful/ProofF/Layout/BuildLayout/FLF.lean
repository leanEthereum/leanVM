/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.FLF

  **LF of `build_layout`** (`GLF`, labels 442 to 475): pull's flush `j` read (its form count `nf`, never `0` by
  `counts_pos`), the clone's forms' buffer (`24 nf` bytes, `allocate_first_fit` into `sp + 0x160`, `halt` on `Err`,
  the part's stop), `used` raised, to pull's form loop head `LC` at form `0`.

  ## Main results

  * in `FLF`: `S910`, `segA`, `segB`
  * `gLF`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.FUF

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)
open Rv64mc.ProofF.Layout.Tables (sl getMem_sl_ne)
open Rv64mc.ProofF.Layout.Frame (KpO)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)
open FUF (x24 fl_at tlp_move nfm_lt)

namespace FLF

variable {V : Ent} {L : Link} {need : Nat}

/-- **Label 455** at flush `j`: `LF`'s `TLp` and slots, `j` at `sp + 0xa8`, pull's length at `sp + 0xb0`, the form
count `nf` in `s3`, the forms' pointer in `s1`, `24 nf` in `s2`; the flushes' pointer word and the forms' pointer word
in blocks in use. -/
def S910 (V : Ent) (D t j : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  j < nfl true t ∧ 0 < nfm true t j ∧ 24 * nfm true t j < 2 ^ 64 ∧
    TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t (vcap (·.flushes.push.length) (t + 1))
      (vcap (·.flushes.pull.length) (t + 1)) (vcap (·.countColumns.length) t) (blk V.rows (t + 1)).1
      ((blk V.rows t).2.1 ++ ((fls true t).take j).map (bb V.rows t)) (blk V.rows t).2.2 [] r M g lv ∧
    M.getMem (sl V.sp 0x128) = BitVec.ofNat 64 (blk V.rows (t + 1)).1.length ∧
    M.getMem (sl V.sp 0xb8) = BitVec.ofNat 64 (blk V.rows (t + 1)).1.length ∧
    M.getMem (sl V.sp 0x90) = M.getMem (sl V.sp 0x138) ∧
    M.getMem (sl V.sp 0x158) = BitVec.ofNat 64 (blk V.rows t).2.2.length ∧
    M.getMem (sl V.sp 0x80) = BitVec.ofNat 64 (nfl true t) ∧
    M.getMem (sl V.sp 0x98) = M.getMem (tP V.sp M t + 0x38#64) ∧ M.getMem (sl V.sp 0x78) = BitVec.ofNat 64 t ∧
    M.getMem (sl V.sp 0xa8) = BitVec.ofNat 64 j ∧
    M.getMem (sl V.sp 0xb0) = BitVec.ofNat 64 ((blk V.rows t).2.1.length + j) ∧
    r .x19 = BitVec.ofNat 64 (nfm true t j) ∧ r .x9 = M.getMem (flP V.sp M true t j + 8#64) ∧
    r .x18 = BitVec.ofNat 64 (24 * nfm true t j) ∧ r .x21 = 0xa0002010#64 ∧
    (∃ b ∈ lv, b.Mem (tP V.sp M t + 0x38#64).toNat) ∧ ∃ b ∈ lv, b.Mem (flP V.sp M true t j + 8#64).toNat

set_option rv_sym.heap true in
/-- **Labels 442 to 454**: flush `j`'s header read, its form count (never `0`: `counts_pos`, so 555 is not taken),
`j` and pull's length into their slots. -/
theorem segA (hO : Ok V L need) {D t j : Nat} (k : ∀ r M g lv, S910 V D t j r M g lv → At V 910 r M) :
    From V (V.on LF D t j) 884 := by
  intro r M g lv ⟨hj, hT, h128, hb8, h90, h14, h158, h13, h8, h80, h98, h78, h20, h21⟩
  have hTc := hT
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := hTc
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ []), b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hbT : ∀ b ∈ bT, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hpos := (counts_pos.1 t ht).2.2.2.2 j hj
  have hj64 : 24 * j < 2 ^ 64 := by
    have : (fls true t).length < 100 := by interval_cases t <;> decide +kernel
    omega
  obtain ⟨⟨bP, hbP, hbPl, hmP⟩, hA8, hnf, hn64⟩ := fl_at hWs hB.heap.1 hbT hTl true ht hj
  simp only [ite_true] at hbP hmP hA8 hnf
  obtain ⟨w8, l8, b8, -, hb8l, hm8⟩ := hA8 8 (.inl rfl)
  obtain ⟨w16, l16, -⟩ := hA8 16 (.inr rfl)
  have hhp : ∀ {b : Hole} {a : Word}, b ∈ lv → b.Mem a.toNat → a.toNat < 0x78000000 := fun hb hm => by
    have := Frame.blk_heap hO.fx.ctx hB.heap.1 hb; simp only [Hole.Mem, Hole.stop] at hm; omega
  have n8 := hhp hb8l hm8
  have eJ := x24 hj64
  have ha0' : M.getMem (V.sp + 152#64) = M.getMem (tP V.sp M t + 0x38#64) := h98
  simp only [sl] at h128 hb8 h90 h158 h80 h78
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h13 (And.intro h14 h21))
  rv_introT hR
  rv_symTH hp stop [910, 1110] with [hL]
  · rw [ha0', eJ]; exact w16
  · rw [ha0', eJ]; exact l16
  · rw [ha0', eJ] at hc
    exact absurd (ofNat_eq_zero (by omega) (hnf.symm.trans hc)) (by omega)
  · rw [ha0', eJ]; exact w8
  · rw [ha0', eJ]; exact l8
  have nP : (tP V.sp M t + 56#64).toNat < 0x78000000 := hhp hbPl hmP
  have rd : ∀ a : Word, a.toNat < 0x78000000 → ((M.setMem (V.sp + 168#64) (BitVec.ofNat 64 j)).setMem (V.sp + 176#64)
      (BitVec.ofNat 64 ((blk V.rows t).2.1.length + j))).getMem a = M.getMem a :=
    fun a ha => by
      rw [MachineState.getMem_setMem_ne (FOT.heap_ne hO (.inl ha) (o := 0xb0) (by decide)),
        MachineState.getMem_setMem_ne (FOT.heap_ne hO (.inl ha) (o := 0xa8) (by decide))]
  have e108 : ((M.setMem (V.sp + 168#64) (BitVec.ofNat 64 j)).setMem (V.sp + 176#64)
      (BitVec.ofNat 64 ((blk V.rows t).2.1.length + j))).getMem (sl V.sp 0x108) = M.getMem (sl V.sp 0x108) := by
    simp (disch := decide) only [sl, getMem_sl_ne]
  have etP : tP V.sp ((M.setMem (V.sp + 168#64) (BitVec.ofNat 64 j)).setMem (V.sp + 176#64)
      (BitVec.ofNat 64 ((blk V.rows t).2.1.length + j))) t = tP V.sp M t := by simp only [tP, e108]
  have eP : ((M.setMem (V.sp + 168#64) (BitVec.ofNat 64 j)).setMem (V.sp + 176#64)
      (BitVec.ofNat 64 ((blk V.rows t).2.1.length + j))).getMem (tP V.sp M t + 56#64) =
      M.getMem (tP V.sp M t + 56#64) := rd _ nP
  have eflP : flP V.sp ((M.setMem (V.sp + 168#64) (BitVec.ofNat 64 j)).setMem (V.sp + 176#64)
      (BitVec.ofNat 64 ((blk V.rows t).2.1.length + j))) true t j = flP V.sp M true t j := by
    simp only [flP, etP, ite_true]; rw [eP]
  have e9 : M.getMem (M.getMem (V.sp + 152#64) + (BitVec.ofNat 64 j <<< 4 + BitVec.ofNat 64 j <<< 3) + 16#64) =
      BitVec.ofNat 64 (nfm true t j) := by rw [ha0', eJ]; exact hnf
  have e19 : ((M.setMem (V.sp + 168#64) (BitVec.ofNat 64 j)).setMem (V.sp + 176#64)
      (BitVec.ofNat 64 ((blk V.rows t).2.1.length + j))).getMem
      (M.getMem (V.sp + 152#64) + (BitVec.ofNat 64 j <<< 4 + BitVec.ofNat 64 j <<< 3) + 8#64) =
      M.getMem (flP V.sp M true t j + 8#64) := by rw [ha0', eJ]; exact rd _ n8
  rw [ha0'] at e9 e19
  refine k _ _ g lv ⟨hj, hpos.1, hn64, FOT.tlp_store hO (FOT.tlp_store hO hT (o := 0xa8) (by decide) (by decide)
    (by decide) _ h2) (o := 0xb0) (by decide) (by decide) (by decide) _ (Tactic.rf_get_x2 ..), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, Tactic.rf_get_x21 .., ⟨bP, hbPl, ?_⟩, ⟨b8, hb8l, ?_⟩⟩
  all_goals simp (disch := decide) only [sl, getMem_sl_ne, MachineState.getMem_setMem_eq, Tactic.rf_get_x9,
    Tactic.rf_get_x19, Tactic.rf_get_x18, e9, e19, eflP, etP, eP, x24 hn64, rd _ n8, h128, hb8, h90, h158, h80, h78,
    ha0']
  all_goals first | exact hmP | exact hm8

set_option rv_sym.heap true in
/-- **Labels 455 to 475**: the clone's forms' buffer (`24 nf` bytes, `allocate_first_fit` into `sp + 0x160`, `halt`
on `Err`, the part's stop), `used` raised, the form loop's slots, to `LC` at form `0`. -/
theorem segB (hO : Ok V L need) {D t j : Nat} (hS : Stops V (D + cF true t j))
    (k : From V (V.on LC (D + cF true t j) t j 0) 978) : ∀ r M g lv, S910 V D t j r M g lv → At V 910 r M := by
  intro r M g lv ⟨hj, hpos, hn64, hT, h128, hb8, h90, h158, h80, h98, h78, ha8, hb0, h19, h9, h18, h21,
    ⟨bP, hbP, hmP⟩, ⟨b8, hb8l, hm8⟩⟩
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
  have hsz : (BitVec.ofNat 64 (24 * nfm true t j)).toNat = 24 * nfm true t j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hcF : cF true t j = alignSize (24 * nfm true t j) := by
    simp only [cF, bufCost, GenF.Layouts.Form.byteSize, Nat.pos_iff_ne_zero.1 hpos, ite_false]
  rw [hcF] at hS k
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h19 (And.intro h18 (And.intro h9 h21)))
  rv_introT hR
  rv_symTH hp stop [978] with [hL, hAl] using [ha, hH]
  · exact hB.static
  · rw [hsz]; have := nfm_lt true t ht j hj; simp only [show (8#64 : Word).toNat = 8 from rfl]; omega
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
  generalize hMf : ((Ma.setMem (V.sp + 224#64) (M.getMem (flP V.sp M true t j + 8#64) +
    BitVec.ofNat 64 (24 * nfm true t j))).setMem (V.sp + 160#64) (BitVec.ofNat 64 (nfm true t j))).setMem
    (V.sp + 216#64) (MachineState.getMem m1 (V.sp + 352#64)) = Mf
  have hfw : FrameW (Frame.FW V.toEnt 0xa0 0xe8) Ma Mf := by
    rw [← hMf]
    refine FrameW.setMem (FrameW.setMem (FrameW.setMem (FrameW.refl _ _) ?_) ?_) ?_
    all_goals exact Frame.fw_sl hO.fx.ctx (by decide) (by decide) (by decide)
  have hcd : Mf.code = Ma.code := by rw [← hMf]; simp only [MachineState.code_setMem]
  have sk : ∀ o, o < 0x240 → o ≠ 0xe0 → o ≠ 0xa0 → o ≠ 0xd8 →
      Mf.getMem (V.sp + BitVec.ofNat 64 o) = Ma.getMem (V.sp + BitVec.ofNat 64 o) := fun o ho h1 h2 h3 => by
    rw [← hMf, getMem_sl_ne (FOT.ofNat_ne (by omega) (by decide) h3),
      getMem_sl_ne (FOT.ofNat_ne (by omega) (by decide) h2), getMem_sl_ne (FOT.ofNat_ne (by omega) (by decide) h1)]
  have se0 : Mf.getMem (V.sp + 224#64) =
      M.getMem (flP V.sp M true t j + 8#64) + BitVec.ofNat 64 (24 * nfm true t j) := by
    rw [← hMf]; simp (disch := decide) only [getMem_sl_ne, MachineState.getMem_setMem_eq]
  have sa0 : Mf.getMem (V.sp + 160#64) = BitVec.ofNat 64 (nfm true t j) := by
    rw [← hMf]; simp (disch := decide) only [getMem_sl_ne, MachineState.getMem_setMem_eq]
  have sd8 : Mf.getMem (V.sp + 216#64) = MachineState.getMem m1 (V.sp + 352#64) := by
    rw [← hMf]; simp only [MachineState.getMem_setMem_eq]
  have hWr : ∀ x, Frame.FW V.toEnt 0xa0 0xe8 x → V.sp.toNat + lay.lo ≤ x.toNat ∧ x.toNat < V.sp.toNat + lay.hi :=
    fun x hx => by
      unfold Frame.FW at hx; change V.sp.toNat + _ ≤ _ ∧ _ < V.sp.toNat + _ at hx
      exact ⟨by show V.sp.toNat + 0x20 ≤ _; omega, by show _ < V.sp.toNat + 0x1d8; omega⟩
  have hWl : ∀ x, Frame.FW V.toEnt 0xa0 0xe8 x → V.sp.toNat ≤ x.toNat := fun x hx => (hWr x hx).1.trans' (by omega)
  have hS0 : ∀ o, o < 0x160 → o ≠ 0xe0 → o ≠ 0xa0 → o ≠ 0xd8 → Mf.getMem (sl V.sp o) = M.getMem (sl V.sp o) :=
    fun o h1 h2 h3 h4 => (sk o (by omega) h2 h3 h4).trans (hK.1 o (by show o < 0x240; omega) (.inl h1))
  have hkk : ∀ b ∈ lv, ∀ a : Word, b.Mem a.toNat → Mf.getMem a = M.getMem a := fun b hb a hm =>
    (FOT.frame_bk hO hB1.heap.1 hfw hWl (X := [b]) (by simp [hb]) a ⟨b, by simp, hm⟩).trans (hK.2 b hb a hm)
  have e108 : Mf.getMem (sl V.sp 0x108) = M.getMem (sl V.sp 0x108) :=
    hS0 0x108 (by decide) (by decide) (by decide) (by decide)
  have etP : tP V.sp Mf t = tP V.sp M t := by simp only [tP, e108]
  have eP : Mf.getMem (tP V.sp M t + 56#64) = M.getMem (tP V.sp M t + 56#64) := hkk bP hbP _ hmP
  have eflP : flP V.sp Mf true t j = flP V.sp M true t j := by
    simp only [flP, etP, ite_true]; rw [eP]
  have eF8 : Mf.getMem (flP V.sp M true t j + 8#64) = M.getMem (flP V.sp M true t j + 8#64) := hkk b8 hb8l _ hm8
  have hal := le_alignSize (24 * nfm true t j)
  have hhi := hD.hi
  refine k _ _ g' (⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize (24 * nfm true t j)⟩ :: lv) ⟨hj,
    hpos, [⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize (24 * nfm true t j)⟩], ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hs : ∀ p ∈ FOT.tlpSlots, Mf.getMem (sl V.sp p) = M.getMem (sl V.sp p) := by
      intro p hp
      simp only [FOT.tlpSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
      exact hS0 p (by omega) (by omega) (by omega) (by omega)
    simpa only [List.nil_append] using tlp_move hT
      (fun B hB0 => Frame.base_keepW hCx (hBm B hB0) hfw hWr hcd (Tactic.rf_get_x2 ..) trivial) hs hkk
  · rw [List.take_zero]
    have h1 := hhi; have h2 := hal; have h3 := hn64; have h4 := hpos
    simp only [nfm] at h1 h2 h3 h4
    simp only [BufW, GenF.Layouts.Form.byteSize, sl] at h3 ⊢
    rw [sd8]
    exact ⟨[⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize (24 * nfm true t j)⟩], [], by simp,
      by omega, by omega, .inr ⟨by omega, _, rfl, rfl, rfl⟩, rfl, fun k hk => absurd hk (by simp), by simp⟩
  · rw [Tactic.rf_get_x9, eflP]; simp [fmP, eF8]
  · simp only [sl]; rw [se0, eflP]; simp only [fmP, eF8]
  · rw [Tactic.rf_get_x22]
  · rw [Tactic.rf_get_x8]; rfl
  · simp only [sl]; rw [sa0]
  all_goals try rw [etP, eP]
  all_goals try rw [hS0 0x138 (by decide) (by decide) (by decide) (by decide)]
  all_goals rw [hS0 _ (by decide) (by decide) (by decide) (by decide)]
  all_goals first
    | exact ha8 | exact hb0 | exact h128 | exact hb8 | exact h90 | exact h158 | exact h80 | exact h98 | exact h78

end FLF

/-- **LF** (labels 442 to 475). -/
theorem gLF : GLF := fun _ _ _ hO _ _ _ hS k => FLF.segA hO (FLF.segB hO hS k)

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gLF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gLF

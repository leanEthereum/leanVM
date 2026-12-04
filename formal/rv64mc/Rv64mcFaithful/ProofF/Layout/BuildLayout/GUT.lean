/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.GUT

  **UT of `build_layout`** (`GUT`, labels 373 to 397, 360 to 372, 321 to 333, 263 to 287, 402 to 417, 732 to 741):
  push's term `q < nt` read; its monomial cloned (the dangling pointer `8` where it is empty, else `8 |mono|` bytes,
  `allocate_first_fit` into `sp + 0x160`, `halt` on `Err`, the part's stop, then `memcpy`); the term stored in the
  clone's terms' buffer; after the last term the form's header in the forms' buffer; after the last form flush `j`'s
  block in push; then push's next flush, or pull's fields and its `reserve` (`do_reserve_and_handle` where the room
  is short), to pull's flush loop head `LF` at flush `0`.

  ## Main results

  * in `GUT`: `addc`, `tEl_keep`, `S752`, `S722`, `segA` (labels 373 to 375), `segM` (376 to 397), `UB`, `ut_of`,
    `nd_ne`, `dec1`, `dec40`, `ub_post`, `segT` (361 to 372), `S526`, `uc_post`, `uc_526`, `uc_668`, `segF` (321 to
    333)
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.GCommon

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)
open Rv64mc.ProofF.Layout.Tables (sl getMem_sl_ne)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)
open FUF (x24 tlp_move)
open FUC (x40 tlp_regs)

namespace GUT

variable {V : Ent} {L : Link} {need : Nat}

/-- Term `q` of push's form `k` of flush `j` of table `t`. -/
abbrev te (t j k q : Nat) : List Nat × LeanVM.Parameters.E := (tms false t j k).getD q default

/-- Two offsets added to a word, as one. -/
theorem addc (x : Word) (a b c : Nat) (h : (a + b) % 2 ^ 64 = c % 2 ^ 64) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, BitVec.ofNat_add_ofNat]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  exact h

/-- A term kept by its words and its blocks. -/
theorem tEl_keep : ∀ (M M' : MachineState) (p : Word) (x : List Nat × LeanVM.Parameters.E) (eb : List Hole),
    TermAtH M p x eb → p.toNat + 40 < 2 ^ 64 →
    (∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + 40 → M'.getMem y = M.getMem y) →
    (∀ y, InBlocks eb y → M'.getMem y = M.getMem y) → TermAtH M' p x eb := by
  intro M M' p x eb ⟨h1, h2⟩ hp hk hb
  have hw := Multilinear.ExtendClaims.WK.of_rk hk hp
  have h1' : VecAtH usizeBytes (fun M a n eb => (n < 2 ^ 64 ∧ M.getMem a = BitVec.ofNat 64 n) ∧ eb = []) M
    (p + BitVec.ofNat 64 0) x.1 eb := h1
  exact ⟨Multilinear.ExtendClaims.vec_move (fun M M' a n eb' he ha hk' _ =>
      ⟨⟨he.1.1, (hk' a le_rfl (by show _ < _ + 8; omega)).trans he.1.2⟩, he.2⟩) (by decide) h1'
      (hw.sub (o := 0) (m := 24) (by decide) (by decide)) hb,
    Multilinear.ExtendClaims.eAt_move h2 (hw.sub (o := 24) (m := 16) (by decide) (by decide))⟩

/-- **Label 376** at term `q`: `UT`'s facts, the monomial's length `n > 0` in `s5`. -/
def S752 (V : Ent) (D t j k q : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  V.on UT D t j k q r M g lv ∧ 0 < (te t j k q).1.length ∧ r .x21 = BitVec.ofNat 64 (te t j k q).1.length

/-- **Label 361** at term `q`: `UT`'s facts at `D`, the monomial's clone (`n` words, capacity `n`) at `s9` owning
`bm` (listed after the terms' buffer's blocks), `n` in `s5`. -/
def S722 (V : Ent) (D t j k q : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  j < (fls false t).length ∧ k < (cds false t j).length ∧ q < (tms false t j k).length ∧ ∃ bF bQ bm,
    TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t (vcap (·.flushes.push.length) (t + 1))
      (vcap (·.flushes.pull.length) t) (vcap (·.countColumns.length) t)
      ((blk V.rows t).1 ++ ((fls false t).take j).map (bb V.rows t)) (blk V.rows t).2.1 (blk V.rows t).2.2
      (bF ++ bQ ++ bm) r M g lv ∧
    BufW GenF.Layouts.Form.byteSize FormAtH M (M.getMem (sl V.sp 0xd8)) (cds false t j).length
      ((cds false t j).take k) bF ∧
    BufW GenF.Layouts.VecUsizeE.byteSize TermAtH M (M.getMem (sl V.sp 0xe8)) (tms false t j k).length
      ((tms false t j k).take q) bQ ∧
    BufW 8 UEl M (r .x25) (te t j k q).1.length (te t j k q).1 bm ∧
    r .x21 = BitVec.ofNat 64 (te t j k q).1.length ∧
    r .x24 = M.getMem (sl V.sp 0xe8) + BitVec.ofNat 64 (16 + 40 * q) ∧
    r .x18 = tmP M (fmP M (flP V.sp M false t j) k) q ∧ r .x9 = BitVec.ofNat 64 ((tms false t j k).length - q) ∧
    r .x23 = BitVec.ofNat 64 (40 * ((tms false t j k).length - q)) ∧
    r .x20 = BitVec.ofNat 64 (tms false t j k).length ∧ r .x19 = fmP M (flP V.sp M false t j) k ∧
    M.getMem (sl V.sp 0xe0) = fmP M (flP V.sp M false t j) (cds false t j).length ∧ r .x22 = BitVec.ofNat 64 k ∧
    r .x8 = BitVec.ofNat 64 ((cds false t j).length - k) ∧
    M.getMem (sl V.sp 0xa8) = BitVec.ofNat 64 (cds false t j).length ∧ M.getMem (sl V.sp 0xb0) = BitVec.ofNat 64 j ∧
    M.getMem (sl V.sp 0xb8) = BitVec.ofNat 64 ((blk V.rows t).1.length + j) ∧
    M.getMem (sl V.sp 0x140) = BitVec.ofNat 64 (blk V.rows t).2.1.length ∧
    M.getMem (sl V.sp 0x158) = BitVec.ofNat 64 (blk V.rows t).2.2.length ∧
    M.getMem (sl V.sp 0x98) = BitVec.ofNat 64 (fls false t).length ∧
    M.getMem (sl V.sp 0xa0) = M.getMem (tP V.sp M t + 0x20#64) ∧ M.getMem (sl V.sp 0x78) = BitVec.ofNat 64 t

set_option rv_sym.heap true in
/-- **Labels 373 to 375 (and 360)**: term `q`'s monomial's length and pointer read (`q < nt`, so 321 is not taken);
an empty monomial gets the dangling pointer `8`. -/
theorem segA (hO : Ok V L need) {D t j k q : Nat} (kN : ∀ r M g lv, S752 V D t j k q r M g lv → At V 752 r M)
    (kE : ∀ r M g lv, S722 V D t j k q r M g lv → At V 722 r M) : From V (V.on UT D t j k q) 746 := by
  intro r M g lv hU
  have hU' := hU
  obtain ⟨hj, hk, hq, bF, bQ, hT, hFb, hQb, h24, h18, h9, h23, h20, h19, he0, h22, h8, ha8, hb0, hb8, h140, h158,
    h98, ha0, h78⟩ := hU'
  have hTc := hT
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := hTc
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ (bF ++ bQ)), b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hbT : ∀ b ∈ bT, b ∈ lv := fun b hb => hin b (by simp [hb])
  obtain ⟨eb, hFm, hsub⟩ := GCommon.fm_form hTl false ht hj hk
  obtain ⟨hw, hlen, -, -, -⟩ := GCommon.tm_at hWs hB.heap.1 hFm (fun b hb => hbT b (hsub b hb)) hq
  obtain ⟨w8, -⟩ := hw 8 (.inl rfl)
  obtain ⟨w16, l16, -⟩ := hw 16 (.inr (.inl rfl))
  have hn64 : 40 * (tms false t j k).length < 2 ^ 64 := (FUC.fm_at hWs hB.heap.1 hbT hTl false ht hj hk).2.2
  have hnm : 8 * (te t j k q).1.length < 2 ^ 64 := by
    obtain ⟨-, -, -, -, c, bs, ⟨-, -, hle, -, hpc, -⟩, -⟩ := GCommon.tm_at hWs hB.heap.1 hFm
      (fun b hb => hbT b (hsub b hb)) hq
    have : (te t j k q).1.length = (((cds false t j).getD k {}).terms.getD q default).1.length := rfl
    omega
  have h23' : r .x23 ≠ 0#64 := by
    rw [h23]; intro h; have := ofNat_eq_zero (by omega) h; omega
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h18 h23')
  rv_introT hR
  rv_symTH hp stop [752, 722] with [hL]
  · exact absurd hc h23'
  · exact w16
  · -- the empty monomial: the dangling pointer
    have h0 : (te t j k q).1.length = 0 := ofNat_eq_zero (by omega) (hlen.symm.trans hc)
    rv_symTH hp stop [722] with [hL]
    apply kE _ _ g lv
    refine ⟨hj, hk, hq, bF, bQ, [], by rw [List.append_nil]; exact tlp_regs hT (Tactic.rf_get_x2 ..), hFb, hQb,
      ⟨[], [], by rw [h0], by rw [h0]; decide, by rw [Tactic.rf_get_x25, h0]; decide, .inl ⟨by omega, rfl⟩,
        by rw [h0]; rfl,
        fun i hi => absurd hi (by omega), rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, he0, ?_, ?_, ha8, hb0, hb8, h140, h158,
      h98, ha0, h78⟩
    · rw [Tactic.rf_get_x21]; exact hlen
    all_goals first
      | exact (Tactic.rf_get_x24 ..).trans h24 | exact (Tactic.rf_get_x9 ..).trans h9
      | exact (Tactic.rf_get_x23 ..).trans h23 | exact (Tactic.rf_get_x20 ..).trans h20
      | exact (Tactic.rf_get_x19 ..).trans h19 | exact (Tactic.rf_get_x22 ..).trans h22
      | exact (Tactic.rf_get_x8 ..).trans h8 | exact Tactic.rf_get_x18 ..
  · apply kN _ _ g lv
    refine ⟨⟨hj, hk, hq, bF, bQ, tlp_regs hT (Tactic.rf_get_x2 ..), hFb, hQb, ?_, ?_, ?_, ?_, ?_, ?_,
      he0, ?_, ?_, ha8, hb0, hb8, h140, h158, h98, ha0, h78⟩, ?_, ?_⟩
    all_goals first
      | exact (Tactic.rf_get_x24 ..).trans h24 | exact (Tactic.rf_get_x9 ..).trans h9
      | exact (Tactic.rf_get_x23 ..).trans h23 | exact (Tactic.rf_get_x20 ..).trans h20
      | exact (Tactic.rf_get_x19 ..).trans h19 | exact (Tactic.rf_get_x22 ..).trans h22
      | exact (Tactic.rf_get_x8 ..).trans h8 | exact Tactic.rf_get_x18 ..
      | exact Nat.pos_of_ne_zero fun h0 => hc (by rw [hlen]; exact congrArg (BitVec.ofNat 64) h0)
      | exact (Tactic.rf_get_x21 ..).trans hlen


set_option maxHeartbeats 240000 in
set_option rv_sym.heap true in
/-- **Labels 376 to 397**: the monomial's clone (`8 n` bytes, `allocate_first_fit` into `sp + 0x160`, `halt` on
`Err`, the part's stop), `used` raised, the monomial's words copied in by `memcpy`. -/
theorem segM (hO : Ok V L need) {D t j k q : Nat} (hS : Stops V (D + cT false t j k q))
    (kC : ∀ r M g lv, S722 V (D + cT false t j k q) t j k q r M g lv → At V 722 r M) :
    ∀ r M g lv, S752 V D t j k q r M g lv → At V 752 r M := by
  intro r M g lv ⟨⟨hj, hk, hq, bF, bQ, hT, hFb, hQb, h24, h18, h9, h23, h20, h19, he0, h22, h8, ha8, hb0, hb8, h140,
    h158, h98, ha0, h78⟩, hpos, h21⟩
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
  obtain ⟨nM, hmc, hnM⟩ := hO.callees.memcpy
  have hA' := AllocAtS.intro hB.heap.1
  have hWt : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hWs : WindowsH V.env V.sp M := hWt.callee (by omega)
  obtain ⟨a1, a2, a3, a4⟩ := Rv64mc.ProofF.Auto.allocFacts V.env hWs
  have e0 : (V.sp + 352#64).toNat = V.sp.toNat + 0x160 := toNat_add_ofNat (by omega)
  have e8 : (V.sp + 360#64).toNat = (V.sp + 352#64).toNat + 8 := by rw [toNat_add_ofNat (by omega), e0]
  have e16 : (V.sp + 368#64).toNat = (V.sp + 352#64).toNat + 16 := by rw [toNat_add_ofNat (by omega), e0]
  have hf8 : M.getMem (sl V.sp 0xf8) = 2684362760#64 := hTl.2.2.2.2.2
  simp only [sl] at hf0
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ (bF ++ bQ)), b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hbT : ∀ b ∈ bT, b ∈ lv := fun b hb => hin b (by simp [hb])
  obtain ⟨eb, hFm, hsub⟩ := GCommon.fm_form hTl false ht hj hk
  obtain ⟨hw, -, -, -, cm, bs, hBm, hbs⟩ := GCommon.tm_at hWt hB.heap.1 hFm (fun b hb => hbT b (hsub b hb)) hq
  obtain ⟨w8, l8, -⟩ := hw 8 (.inl rfl)
  have hBm' := hBm
  obtain ⟨mb, mebs, mle, mc, mpc, mbuf, -, -, rfl⟩ := hBm'
  rcases mbuf with ⟨h0, -⟩ | ⟨-, cb, rfl, hcba, hcbs⟩
  · exfalso; have : (te t j k q).1.length ≤ cm := mle; omega
  have hcbl : cb ∈ lv := hbT cb (hsub cb (hbs cb (by simp)))
  have hcbk := hB.heap.1.1.2.2.1.block cb hcbl
  have hmono : 8 * (te t j k q).1.length ≤ 0xc0000000 := by
    have : (te t j k q).1.length ≤ cm := mle
    have := le_alignSize (8 * cm); have := hB.heap.1.1.2.1; simp only [Hole.stop] at hcbk; omega
  have hsz : (BitVec.ofNat 64 (te t j k q).1.length <<< 3).toNat = 8 * (te t j k q).1.length := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]; omega
  have hcT : cT false t j k q = alignSize (8 * (te t j k q).1.length) := by
    unfold cT bufCost
    split
    · exact absurd ‹_› (Nat.pos_iff_ne_zero.1 hpos)
    · rfl
  rw [hcT] at hS kC
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h18 h21)
  rv_introT hR
  rv_symTH hp stop [722] with [hL, hAl] using [ha, hH, hmc]
  · exact w8
  · exact hB.static
  · intro fr st r' m' h10 hacc
    have hn := AffErr.of_eq hret1_16 e8 hc
    refine hS fr st r' m' ⟨h10, fun hr => galloc_none_not_room hB.heap.1.1 hB.heap.2.2.2 (by decide) hn ?_⟩ hacc
    rw [hsz]
    unfold Room at hr ⊢
    omega
  all_goals have e1 : MachineState.getMem m1 (V.sp + 248#64) = 2684362760#64 :=
    (Frame.site_keep hCx hret1_14 (o := 0x160) (o' := 0xf8) (by decide) (by decide) (by decide)).trans hf8
  all_goals try rw [e1]
  all_goals try decide
  all_goals try exact hWs.noCodeAt_of_code hret1_17 (by decide) (by decide)
  all_goals try (have hwf := hWs.winFacts; unfold WinFacts at hwf; rw [eA]; omega)
  all_goals
    obtain ⟨qa, g', hN⟩ := AffNew.of_ne hret1_16 e8 hc
    have hq := hN.ptr (V.sp + 352#64) rfl
    have hD := hN.done (V.sp + 368#64) e16
    simp only [hsz, show (8#64 : Word).toNat = 8 from rfl] at hD
    subst hq
    have hal := le_alignSize (8 * (te t j k q).1.length)
    have hhi := hD.hi
    have hlo := hD.lo
    have hq8 := hD.al8
    have hbot := hB.heap.1.1.1
    have htop := hB.heap.1.1.2.1
    simp only [Hole.stop] at hcbk
    have hs8 : (M.getMem (tmP M (fmP M (flP V.sp M false t j) k) q + 8#64)).toNat % 8 = 0 := by
      rw [← hcba]; exact Nat.mod_eq_zero_of_dvd hcbk.2.1
    have hle : (te t j k q).1.length ≤ cm := mle
    have hal' := le_alignSize (8 * cm)
  · rw [hsz]
    refine .inr ⟨hWs.heap (by rw [BitVec.toNat_ofNat]; omega) (by rw [BitVec.toNat_ofNat]; omega), .inl (by omega)⟩
  · rw [hsz]; refine .inr (.inr ⟨?_, ?_⟩) <;> omega
  · have hdj := (List.pairwise_cons.1 (List.pairwise_append.1 hD.mem.1.2.2.1.disj).2.1).1 cb hcbl
    simp only [Disj, Hole.stop] at hdj; rw [hsz]; omega
  -- the clone: `used` raised, the words copied, the base with the new block
  simp only [e1] at hret3_14 hret3_16 hret3_17 hret3_18
  simp only [hsz] at hret3_14 hret3_16
  have hwf := hWs.winFacts
  unfold WinFacts at hwf
  have hst := V.env.static_setMem hret1_15 (a := 2684362760#64)
    (v := MachineState.getMem m1 2684362760#64 + MachineState.getMem m1 (V.sp + 368#64)) (by rw [eA]; omega)
  have hKs := (Frame.allocS hCx (o := 0x160) (by decide) (by decide) hB hret1_14 hD hst hret1_17 h2 trivial).2
  have hf2 := GCommon.memcpy_w (env := V.env) (s := 8 * (te t j k q).1.length)
    (P := Frame.FW V.toEnt 0x160 0x160) hq8 hal hret3_14
  have hc3 : m3.code = M.code := by rw [hret3_18, MachineState.code_setMem, hret1_17]
  have hG := fun B (hB0 : Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv) =>
    Frame.allocG hCx (lo := 0x20) (hi := 0x1d8) (o := 0x160) (w0 := 0x160) (w1 := 0x160) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) hB0 hret1_14 hD hf2 hret3_15 hc3 h2 trivial
  have hK := (hG _ hB).2
  have hS0 : ∀ o, o < 0x160 → MachineState.getMem m3 (sl V.sp o) = M.getMem (sl V.sp o) :=
    fun o h => hK.1 o (by show o < 0x240; omega) (by omega)
  have hkk : ∀ b ∈ lv, ∀ a : Word, b.Mem a.toNat → MachineState.getMem m3 a = M.getMem a := hK.2
  obtain ⟨⟨bP, -, hbPl, hmP⟩, hA8, -, -⟩ := FUF.fl_at hWt hB.heap.1 hbT hTl false ht hj
  simp only [Bool.false_eq_true, ite_false] at hmP hA8
  obtain ⟨-, -, b8, -, hb8l, hm8⟩ := hA8 8 (.inl rfl)
  obtain ⟨hF8, -, -⟩ := FUC.fm_at hWt hB.heap.1 hbT hTl false ht hj hk
  obtain ⟨-, -, c8, -, hc8l, hmc8⟩ := hF8 8 (.inl rfl)
  have etP : tP V.sp m3 t = tP V.sp M t := by simp only [tP, hS0 0x108 (by decide)]
  have eP : MachineState.getMem m3 (tP V.sp M t + 32#64) = M.getMem (tP V.sp M t + 32#64) := hkk bP hbPl _ hmP
  have eflP : flP V.sp m3 false t j = flP V.sp M false t j := by
    simp only [flP, etP, Bool.false_eq_true, ite_false]; rw [eP]
  have efm : fmP m3 (flP V.sp m3 false t j) = fmP M (flP V.sp M false t j) := by
    funext i; simp only [fmP]; rw [eflP, hkk b8 hb8l _ hm8]
  have etm : tmP m3 (fmP m3 (flP V.sp m3 false t j) k) = tmP M (fmP M (flP V.sp M false t j) k) := by
    funext i; simp only [tmP]; rw [efm, hkk c8 hc8l _ hmc8]
  have hpn : (MachineState.getMem m1 (V.sp + 352#64)).toNat + 8 * (te t j k q).1.length < 2 ^ 64 := by omega
  apply kC _ _ g' _
  refine ⟨hj, hk, hq, bF, bQ, [⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat,
    alignSize (8 * (te t j k q).1.length)⟩], ?_, ?_, ?_, ⟨[⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat,
    alignSize (8 * (te t j k q).1.length)⟩], List.replicate (te t j k q).1.length [], le_rfl, by omega,
    hpn, .inr ⟨by omega, _, rfl, rfl, rfl⟩, by simp, fun i hi _ => ?_, by simp⟩, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine tlp_regs (tlp_move hT (N := [_]) (fun B hB0 => (hG B hB0).1) (fun p hp => hS0 p ?_) hkk)
      (Tactic.rf_get_x2 ..)
    simp only [FOT.tlpSlots, List.mem_cons, List.not_mem_nil, or_false] at hp; omega
  · rw [hS0 0xd8 (by decide)]
    exact bufW_keep FUC.fEl_keep hFb fun y ⟨b, hb, hm⟩ => hkk b (hin b (by simp [hb])) y hm
  · rw [hS0 0xe8 (by decide)]
    exact bufW_keep tEl_keep hQb fun y ⟨b, hb, hm⟩ => hkk b (hin b (by simp [hb])) y hm
  · obtain ⟨eb', ⟨hlt, hv, -⟩, -⟩ := bufW_get hBm hi
    refine ⟨hlt, ?_, by simp⟩
    have hcp := getMem_copy (k := i) hq8 hs8 hpn (by omega) (by omega) hret3_16
    have e8i : (M.getMem (tmP M (fmP M (flP V.sp M false t j) k) q + 8#64) + BitVec.ofNat 64 (8 * i)).toNat =
        (M.getMem (tmP M (fmP M (flP V.sp M false t j) k) q + 8#64)).toNat + 8 * i := toNat_add_ofNat (by omega)
    rw [Tactic.rf_get_x25, hcp, hKs.2 cb hcbl _ (by simp only [Hole.Mem, Hole.stop]; omega)]
    exact hv
  all_goals first
    | (rw [Tactic.rf_get_x24, h24, hS0 0xe8 (by decide)])
    | (rw [Tactic.rf_get_x18, etm])
    | (rw [Tactic.rf_get_x19, h19, efm])
    | exact (Tactic.rf_get_x9 ..).trans h9 | exact (Tactic.rf_get_x23 ..).trans h23
    | exact (Tactic.rf_get_x20 ..).trans h20 | exact (Tactic.rf_get_x22 ..).trans h22
    | exact (Tactic.rf_get_x8 ..).trans h8
    | (rw [efm, hS0 0xe0 (by decide)]; exact he0)
    | (rw [hS0 0xa0 (by decide), etP, eP]; exact ha0)
    | rw [hS0 _ (by decide)]
  all_goals first | exact ha8 | exact hb0 | exact hb8 | exact h140 | exact h158 | exact h98 | exact h78


/-- **`UT`'s facts at `q' ≤ nt`** (the term count bound dropped): what label 373 has at `q' < nt` and label 321 at
`q' = nt`. -/
def UB (V : Ent) (D t j k q : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  j < (fls false t).length ∧ k < (cds false t j).length ∧ ∃ bF bQ,
    TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t (vcap (·.flushes.push.length) (t + 1))
      (vcap (·.flushes.pull.length) t) (vcap (·.countColumns.length) t)
      ((blk V.rows t).1 ++ ((fls false t).take j).map (bb V.rows t)) (blk V.rows t).2.1 (blk V.rows t).2.2
      (bF ++ bQ) r M g lv ∧
    BufW GenF.Layouts.Form.byteSize FormAtH M (M.getMem (sl V.sp 0xd8)) (cds false t j).length
      ((cds false t j).take k) bF ∧
    BufW GenF.Layouts.VecUsizeE.byteSize TermAtH M (M.getMem (sl V.sp 0xe8)) (tms false t j k).length
      ((tms false t j k).take q) bQ ∧
    r .x24 = M.getMem (sl V.sp 0xe8) + BitVec.ofNat 64 (16 + 40 * q) ∧
    r .x18 = tmP M (fmP M (flP V.sp M false t j) k) q ∧ r .x9 = BitVec.ofNat 64 ((tms false t j k).length - q) ∧
    r .x23 = BitVec.ofNat 64 (40 * ((tms false t j k).length - q)) ∧
    r .x20 = BitVec.ofNat 64 (tms false t j k).length ∧ r .x19 = fmP M (flP V.sp M false t j) k ∧
    M.getMem (sl V.sp 0xe0) = fmP M (flP V.sp M false t j) (cds false t j).length ∧ r .x22 = BitVec.ofNat 64 k ∧
    r .x8 = BitVec.ofNat 64 ((cds false t j).length - k) ∧
    M.getMem (sl V.sp 0xa8) = BitVec.ofNat 64 (cds false t j).length ∧ M.getMem (sl V.sp 0xb0) = BitVec.ofNat 64 j ∧
    M.getMem (sl V.sp 0xb8) = BitVec.ofNat 64 ((blk V.rows t).1.length + j) ∧
    M.getMem (sl V.sp 0x140) = BitVec.ofNat 64 (blk V.rows t).2.1.length ∧
    M.getMem (sl V.sp 0x158) = BitVec.ofNat 64 (blk V.rows t).2.2.length ∧
    M.getMem (sl V.sp 0x98) = BitVec.ofNat 64 (fls false t).length ∧
    M.getMem (sl V.sp 0xa0) = M.getMem (tP V.sp M t + 0x20#64) ∧ M.getMem (sl V.sp 0x78) = BitVec.ofNat 64 t

theorem ut_of {D t j k q : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (hq : q < (tms false t j k).length) (h : UB V D t j k q r M g lv) : V.on UT D t j k q r M g lv :=
  let ⟨hj, hk, bF, bQ, rest⟩ := h
  ⟨hj, hk, hq, bF, bQ, rest⟩

/-- Two distinct elements of a duplicate-free append, one from each side. -/
theorem nd_ne {l1 l2 : List Hole} (h : (l1 ++ l2).Nodup) {a b : Hole} (ha : a ∈ l1) (hb : b ∈ l2) : a ≠ b :=
  (List.nodup_append.1 h).2.2 a ha b hb

/-- `s1` one down (the kernel's evaluation of the `toNat` form recurses too deep). -/
theorem dec1 {n q : Nat} (h : q < n) :
    BitVec.ofNat 64 (n - q) + 18446744073709551615#64 = BitVec.ofNat 64 (n - (q + 1)) := by
  rw [show n - q = n - (q + 1) + 1 by omega, ← BitVec.ofNat_add_ofNat, BitVec.add_assoc]
  rw [show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 from rfl, BitVec.add_zero]

/-- `s7` forty down. -/
theorem dec40 {n q : Nat} (h : q < n) :
    BitVec.ofNat 64 (40 * (n - q)) + 18446744073709551576#64 = BitVec.ofNat 64 (40 * (n - (q + 1))) := by
  rw [show 40 * (n - q) = 40 * (n - (q + 1)) + 40 by omega, ← BitVec.ofNat_add_ofNat, BitVec.add_assoc]
  rw [show BitVec.ofNat 64 40 + 18446744073709551576#64 = 0#64 from rfl, BitVec.add_zero]

/-- **Term `q` stored** (labels 368 to 372): `UT`'s facts at `q + 1` (without the term bound) from label 361's, for
the memory with the term's five words stored at `40 q` in the clone's terms' buffer. -/
theorem ub_post (hO : Ok V L need) {D t j k q : Nat} {r r' : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (h : S722 V D t j k q r M g lv) (h2 : r' .x2 = V.sp)
    (e24 : r' .x24 = M.getMem (sl V.sp 232) + BitVec.ofNat 64 (40 * q + 16) + 40#64)
    (e18 : r' .x18 = tmP M (fmP M (flP V.sp M false t j) k) q + 40#64)
    (e9 : r' .x9 = BitVec.ofNat 64 ((tms false t j k).length - q) + 18446744073709551615#64)
    (e23 : r' .x23 = BitVec.ofNat 64 (40 * ((tms false t j k).length - q)) + 18446744073709551576#64)
    (e20 : r' .x20 = r .x20) (e19 : r' .x19 = r .x19) (e22 : r' .x22 = r .x22) (e8 : r' .x8 = r .x8) :
    UB V D t j k (q + 1) r'
      (((((M.setMem (M.getMem (sl V.sp 232) + BitVec.ofNat 64 (40 * q + 0))
        (BitVec.ofNat 64 (te t j k q).1.length)).setMem
        (M.getMem (sl V.sp 232) + BitVec.ofNat 64 (40 * q + 8)) (r .x25)).setMem
        (M.getMem (sl V.sp 232) + BitVec.ofNat 64 (40 * q + 16)) (BitVec.ofNat 64 (te t j k q).1.length)).setMem
        (M.getMem (sl V.sp 232) + BitVec.ofNat 64 (40 * q + 24))
        (M.getMem (tmP M (fmP M (flP V.sp M false t j) k) q + 24#64))).setMem
        (M.getMem (sl V.sp 232) + BitVec.ofNat 64 (40 * q + 32))
        (M.getMem (tmP M (fmP M (flP V.sp M false t j) k) q + 32#64))) g lv := by
  obtain ⟨hj, hk, hq, bF, bQ, bm, hT, hFb, hQb, hBm, h21, h24, h18, h9, h23, h20, h19, he0, h22, h8, ha8, hb0,
    hb8, h140, h158, h98, ha0, h78⟩ := h
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := id hT
  have hA := hB.heap.1
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ (bF ++ bQ ++ bm)), b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hbT : ∀ b ∈ bT, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hbF : ∀ b ∈ bF, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hbQ : ∀ b ∈ bQ, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hbm : ∀ b ∈ bm, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hn64 := (FUC.fm_at hWs hA hbT hTl false ht hj hk).2.2
  have hnd0 := hB.heap.2.1.nodup_iff.1 (canon_nodup hB.heap.1.1.2.2.1)
  have hnd1 := (List.nodup_append.1 (List.nodup_append.1 hnd0).1).2.1
  have hBt := (List.nodup_append.1 hnd1).2.1
  obtain ⟨eb, hFm, hsub⟩ := GCommon.fm_form hTl false ht hj hk
  obtain ⟨-, -, hl0, hl1, -⟩ := GCommon.tm_at hWs hA hFm (fun b hb => hbT b (hsub b hb)) hq
  obtain ⟨buf, ebs, hle, hc, hw, hbuf, hl, he, rfl⟩ := id hQb
  rcases hbuf with ⟨h0, -⟩ | ⟨hpos, cB, rfl, hca, hcs⟩
  · simp only [GenF.Layouts.VecUsizeE.byteSize] at h0; omega
  have esz : GenF.Layouts.VecUsizeE.byteSize = 40 := rfl
  have hw' := hw
  have hcs' := hcs
  rw [esz] at hw' hcs'
  have hcl : cB ∈ lv := hbQ cB (by simp)
  have hTne : ∀ b ∈ bT, b ≠ cB := fun b hb => nd_ne hnd1 (by simp [hb]) (by simp)
  have hFne : ∀ b ∈ bF, b ≠ cB := fun b hb => nd_ne (List.nodup_append.1 hBt).1 hb (by simp)
  have hEne : ∀ b ∈ ebs.flatten, b ≠ cB := fun b hb =>
    (nd_ne (List.nodup_append.1 (List.nodup_append.1 hBt).1).2.1 (List.mem_singleton_self cB) hb).symm
  have hmne : ∀ b ∈ bm, b ≠ cB := fun b hb => (nd_ne hBt (a := cB) (by simp) hb).symm
  set M5 := (((((M.setMem (M.getMem (sl V.sp 232) + BitVec.ofNat 64 (40 * q + 0))
      (BitVec.ofNat 64 (te t j k q).1.length)).setMem
      (M.getMem (sl V.sp 232) + BitVec.ofNat 64 (40 * q + 8)) (r .x25)).setMem
      (M.getMem (sl V.sp 232) + BitVec.ofNat 64 (40 * q + 16)) (BitVec.ofNat 64 (te t j k q).1.length)).setMem
      (M.getMem (sl V.sp 232) + BitVec.ofNat 64 (40 * q + 24))
      (M.getMem (tmP M (fmP M (flP V.sp M false t j) k) q + 24#64))).setMem
      (M.getMem (sl V.sp 232) + BitVec.ofNat 64 (40 * q + 32))
      (M.getMem (tmP M (fmP M (flP V.sp M false t j) k) q + 32#64))) with eM5
  set P := M.getMem (sl V.sp 232) with eP
  have tA : ∀ o, o ≤ 32 → (P + BitVec.ofNat 64 (40 * q + o)).toNat = P.toNat + 40 * q + o := fun o ho => by
    rw [toNat_add_ofNat (by omega)]; omega
  have mA : ∀ o, o ≤ 32 → cB.Mem (P + BitVec.ofNat 64 (40 * q + o)).toNat := fun o ho => by
    have := le_alignSize (40 * (tms false t j k).length)
    simp only [Hole.Mem, Hole.stop, hca, hcs', tA o ho]; omega
  have hf : FrameW (fun a => cB.Mem a.toNat) M M5 := by
    rw [eM5]
    exact (((((FrameW.refl _ M).setMem (mA 0 (by omega))).setMem (mA 8 (by omega))).setMem (mA 16 (by omega))).setMem
      (mA 24 (by omega))).setMem (mA 32 (by omega))
  have hS : ∀ o, o < 0x240 → M5.getMem (sl V.sp o) = M.getMem (sl V.sp o) := fun o ho =>
    slot_keepB hO.fx.ctx hA hcl hf ho
  have hkb : ∀ b ∈ lv, b ≠ cB → ∀ y : Word, b.Mem y.toNat → M5.getMem y = M.getMem y := fun b hb hne y hm =>
    hf.getMem (fun hy => store_out hA hcl hb hne hy hm rfl)
  have nA : ∀ a b, a ≤ 32 → b ≤ 32 → a ≠ b →
      P + BitVec.ofNat 64 (40 * q + a) ≠ P + BitVec.ofNat 64 (40 * q + b) :=
    fun a b ha hb hab e => by have h1 := tA a ha; rw [e, tA b hb] at h1; omega
  have kw : ∀ y : Word, y.toNat < P.toNat + 40 * q → M5.getMem y = M.getMem y := fun y hy => by
    have ne : ∀ o, o ≤ 32 → y ≠ P + BitVec.ofNat 64 (40 * q + o) := fun o ho e => by
      have := tA o ho; rw [← e] at this; omega
    rw [eM5, MachineState.getMem_setMem_ne (ne 32 (by omega)), MachineState.getMem_setMem_ne (ne 24 (by omega)),
      MachineState.getMem_setMem_ne (ne 16 (by omega)), MachineState.getMem_setMem_ne (ne 8 (by omega)),
      MachineState.getMem_setMem_ne (ne 0 (by omega))]
  -- the forms' pointers kept
  obtain ⟨⟨bP, hbPT, hbPl, hmP⟩, hA8, -, -⟩ := FUF.fl_at hWs hA hbT hTl false ht hj
  simp only [Bool.false_eq_true, ite_false] at hmP hA8
  obtain ⟨-, -, b8, hb8T, hb8l, hm8⟩ := hA8 8 (.inl rfl)
  obtain ⟨hF8, -, -⟩ := FUC.fm_at hWs hA hbT hTl false ht hj hk
  obtain ⟨-, -, c8, hc8T, hc8l, hmc8⟩ := hF8 8 (.inl rfl)
  have etP : tP V.sp M5 t = tP V.sp M t := by simp only [tP, hS 0x108 (by decide)]
  have eP' : M5.getMem (tP V.sp M t + 32#64) = M.getMem (tP V.sp M t + 32#64) :=
    hkb bP hbPl (hTne bP hbPT) _ hmP
  have eflP : flP V.sp M5 false t j = flP V.sp M false t j := by
    simp only [flP, etP, Bool.false_eq_true, ite_false]; rw [eP']
  have efm : fmP M5 (flP V.sp M5 false t j) = fmP M (flP V.sp M false t j) := by
    funext i; simp only [fmP]; rw [eflP, hkb b8 hb8l (hTne b8 hb8T) _ hm8]
  have etm : tmP M5 (fmP M5 (flP V.sp M5 false t j) k) = tmP M (fmP M (flP V.sp M false t j) k) := by
    funext i; simp only [tmP]; rw [efm, hkb c8 hc8l (hTne c8 hc8T) _ hmc8]
  -- the new term
  have a3 : ∀ o1 o2 o, o1 + o2 = o → P + BitVec.ofNat 64 (40 * q) + BitVec.ofNat 64 o1 + BitVec.ofNat 64 o2 =
      P + BitVec.ofNat 64 (40 * q + o) := fun o1 o2 o h => by
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, ← h]
  have hnew : TermAtH M5 (P + BitVec.ofNat 64 (40 * q)) (te t j k q) bm := by
    obtain ⟨bufm, ebsm, hlem, hcm, hwm, hbufm, hlm, hem, rfl⟩ := id hBm
    refine ⟨⟨(te t j k q).1.length, r .x25, bufm, ebsm, ?_, ?_, ?_, le_rfl, hcm, hwm, hbufm, hlm,
      fun i hi hi' => ⟨⟨(hem i hi hi').1, ?_⟩, (hem i hi hi').2.2⟩, rfl⟩, ?_, ?_⟩
    · rw [a3 _ _ 0 rfl, eM5, MachineState.getMem_setMem_ne (nA 0 32 (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (nA 0 24 (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (nA 0 16 (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (nA 0 8 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
    · rw [a3 _ _ 8 rfl, eM5, MachineState.getMem_setMem_ne (nA 8 32 (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (nA 8 24 (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (nA 8 16 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
    · rw [a3 _ _ 16 rfl, eM5, MachineState.getMem_setMem_ne (nA 16 32 (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (nA 16 24 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
    · obtain ⟨-, -, -, -, b, hb, hbl, hmb⟩ := buf_acc hWs hBm hA hbm (t := 8 * i) (by omega)
      rw [show usizeBytes = 8 from rfl, hkb b hbl (hmne b hb) _ hmb]
      exact (hem i hi hi').2.1
    · rw [a3 _ _ 24 rfl, eM5, MachineState.getMem_setMem_ne (nA 24 32 (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_eq]
      exact hl0
    · rw [a3 _ _ 32 rfl, eM5, MachineState.getMem_setMem_eq]
      exact hl1
  have ete : (tms false t j k)[q] = te t j k q := (List.getD_eq_getElem _ _ hq).symm
  unfold UB
  rw [List.take_succ_eq_append_getElem hq, ete]
  refine ⟨hj, hk, bF, [cB] ++ ebs.flatten ++ bm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · simpa only [List.append_assoc] using GCommon.tlp_frameB hO hT (cb := cB) (by simp) hf
      (by simp only [eM5, MachineState.code_setMem]) h2
  · rw [hS 0xd8 (by decide)]
    exact bufW_keep FUC.fEl_keep hFb fun y ⟨b, hb, hm⟩ => hkb b (hbF b hb) (hFne b hb) y hm
  · rw [hS 0xe8 (by decide), ← eP]
    refine ⟨[cB], ebs ++ [bm], by simp; omega, hc, hw, .inr ⟨hpos, cB, rfl, hca, hcs⟩, by simp [hl],
      fun i hi hi' => ?_, by simp⟩
    by_cases hiq : i < q
    · have hiq' : i < (List.take q (tms false t j k)).length := by simp; omega
      rw [List.getElem_append_left hiq', List.getElem_append_left (by omega)]
      refine tEl_keep _ _ _ _ _ (he i hiq' (by omega)) (by
        simp only [GenF.Layouts.VecUsizeE.byteSize]; rw [toNat_add_ofNat (by omega)]; omega)
        (fun y h1 h2 => kw y (by
        simp only [GenF.Layouts.VecUsizeE.byteSize] at h2; rw [toNat_add_ofNat (by omega)] at h2; omega)) ?_
      rintro y ⟨b, hb, hm⟩
      have hbE : b ∈ ebs.flatten := List.mem_flatten.2 ⟨_, List.getElem_mem _, hb⟩
      exact hkb b (hbQ b (by simp [hbE])) (hEne b hbE) y hm
    · have e : i = q := by simp at hi; omega
      subst e
      rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp [hl])]
      simpa [hl, GenF.Layouts.VecUsizeE.byteSize, Nat.min_eq_left hq.le] using hnew
  · rw [e24, hS 0xe8 (by decide), ← eP]; exact addc _ _ _ _ (by omega)
  · rw [e18, etm]; exact addc _ _ _ _ (by omega)
  · rw [e9]; exact dec1 hq
  · rw [e23]; exact dec40 hq
  · rw [e20]; exact h20
  · rw [e19, h19, efm]
  · rw [hS 0xe0 (by decide), efm]; exact he0
  · rw [e22]; exact h22
  · rw [e8]; exact h8
  · rw [hS _ (by decide)]; exact ha8
  · rw [hS _ (by decide)]; exact hb0
  · rw [hS _ (by decide)]; exact hb8
  · rw [hS _ (by decide)]; exact h140
  · rw [hS _ (by decide)]; exact h158
  · rw [hS _ (by decide)]; exact h98
  · rw [hS 0xa0 (by decide), etP, eP']; exact ha0
  · rw [hS _ (by decide)]; exact h78

set_option rv_sym.heap true in
/-- **Labels 361 to 372**: the coefficient read, the term stored in the clone's terms' buffer, to `UT` at `q + 1`
or past the term loop (label 321). -/
theorem segT (hO : Ok V L need) {D t j k q : Nat}
    (kU : q + 1 < (tms false t j k).length → From V (V.on UT D t j k (q + 1)) 746)
    (kF : q + 1 = (tms false t j k).length → From V (UB V D t j k (q + 1)) 642) :
    ∀ r M g lv, S722 V D t j k q r M g lv → At V 722 r M := by
  intro r M g lv hS7
  obtain ⟨hj, hk, hq, bF, bQ, bm, hT, hFb, hQb, hBm, h21, h24, h18, h9, h23, h20, h19, he0, h22, h8, ha8, hb0,
    hb8, h140, h158, h98, ha0, h78⟩ := id hS7
  have hTc := hT
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := hTc
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ (bF ++ bQ ++ bm)), b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hbT : ∀ b ∈ bT, b ∈ lv := fun b hb => hin b (by simp [hb])
  obtain ⟨eb, hFm, hsub⟩ := GCommon.fm_form hTl false ht hj hk
  obtain ⟨hw, -, hl0, hl1, -⟩ := GCommon.tm_at hWs hB.heap.1 hFm (fun b hb => hbT b (hsub b hb)) hq
  obtain ⟨w24, l24, -⟩ := hw 24 (.inr (.inr (.inl rfl)))
  obtain ⟨w32, l32, -⟩ := hw 32 (.inr (.inr (.inr rfl)))
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h18 (And.intro h24 (And.intro h9 (And.intro h21 h23))))
  rv_introT hR
  rv_symTH hp stop [746, 642] with [hL]
  · exact w24
  · exact w32
  all_goals have hn64 : 40 * (tms false t j k).length < 2 ^ 64 :=
    (FUC.fm_at hWs hB.heap.1 hbT hTl false ht hj hk).2.2
  all_goals have hbQ : ∀ b ∈ bQ, b ∈ lv := fun b hb => hin b (by simp [hb])
  all_goals have eT0 : M.getMem (sl V.sp 232) + BitVec.ofNat 64 (40 * q + 16) + 18446744073709551600#64 =
      M.getMem (sl V.sp 232) + BitVec.ofNat 64 (40 * q + 0) := addc _ _ _ _ (by omega)
  all_goals have eT8 : M.getMem (sl V.sp 232) + BitVec.ofNat 64 (40 * q + 16) + 18446744073709551608#64 =
      M.getMem (sl V.sp 232) + BitVec.ofNat 64 (40 * q + 8) := addc _ _ _ _ (by omega)
  all_goals have eT24 : M.getMem (sl V.sp 232) + BitVec.ofNat 64 (40 * q + 16) + 8#64 =
      M.getMem (sl V.sp 232) + BitVec.ofNat 64 (40 * q + 24) := addc _ _ _ _ (by omega)
  all_goals have eT32 : M.getMem (sl V.sp 232) + BitVec.ofNat 64 (40 * q + 16) + 16#64 =
      M.getMem (sl V.sp 232) + BitVec.ofNat 64 (40 * q + 32) := addc _ _ _ _ (by omega)
  all_goals have eT16 : M.getMem (sl V.sp 232) + BitVec.ofNat 64 (16 + 40 * q) =
      M.getMem (sl V.sp 232) + BitVec.ofNat 64 (40 * q + 16) := by rw [Nat.add_comm]
  all_goals simp only [eT16]
  all_goals try simp only [eT0, eT8, eT24, eT32]
  all_goals have hacc := fun o (ho : o ≤ 32) => buf_acc hWs hQb hB.heap.1 hbQ (t := 40 * q + o) (by
    simp only [GenF.Layouts.VecUsizeE.byteSize]; omega)
  all_goals try first
    | (side_head inWindow => exact (hacc _ (by decide)).2.1)
    | (side_head hMod => exact (hacc _ (by decide)).2.2.1 (by omega))
    | (side_head noCodeAt =>
        exact (hWs.after (by simp only [MachineState.code_setMem])).noCodeAt (hacc _ (by decide)).2.1 (by decide))
  all_goals rw [dec1 hq] at hc
  · have hc' : (BitVec.ofNat 64 ((tms false t j k).length - (q + 1))).toNat = (tms false t j k).length - (q + 1) := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [hc, BitVec.toNat_ofNat, Nat.zero_mod] at hc'
    exact kF (by omega) _ _ g lv (ub_post hO hS7 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x18 ..)
      (Tactic.rf_get_x9 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x8 ..))
  · have hq' : q + 1 < (tms false t j k).length := by
      refine Nat.lt_of_not_le fun hle => hc ?_
      rw [show (tms false t j k).length - (q + 1) = 0 by omega]
    exact kU hq' _ _ g lv (ut_of hq' (ub_post hO hS7 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x24 ..)
      (Tactic.rf_get_x18 ..) (Tactic.rf_get_x9 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x19 ..) (Tactic.rf_get_x22 ..) (Tactic.rf_get_x8 ..)))

/-- **Label 263** after flush `j`'s last form: push's facts as at `UF` (its registers dropped), the clone's forms'
buffer complete (capacity and length `nf`) at `s8` and `sp + 0xd8`, owning `bF` (`TLp`'s extra blocks), `nf` at
`sp + 0xa8`, `j` at `sp + 0xb0`. -/
def S526 (V : Ent) (D t j : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  j < (fls false t).length ∧ ∃ bF,
    TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t (vcap (·.flushes.push.length) (t + 1))
      (vcap (·.flushes.pull.length) t) (vcap (·.countColumns.length) t)
      ((blk V.rows t).1 ++ ((fls false t).take j).map (bb V.rows t)) (blk V.rows t).2.1 (blk V.rows t).2.2 bF r M g
      lv ∧
    BufW GenF.Layouts.Form.byteSize FormAtH M (r .x24) (cds false t j).length (cds false t j) bF ∧
    M.getMem (sl V.sp 0xd8) = r .x24 ∧
    M.getMem (sl V.sp 0xa8) = BitVec.ofNat 64 (cds false t j).length ∧ M.getMem (sl V.sp 0xb0) = BitVec.ofNat 64 j ∧
    M.getMem (sl V.sp 0xb8) = BitVec.ofNat 64 ((blk V.rows t).1.length + j) ∧
    M.getMem (sl V.sp 0x140) = BitVec.ofNat 64 (blk V.rows t).2.1.length ∧
    M.getMem (sl V.sp 0x158) = BitVec.ofNat 64 (blk V.rows t).2.2.length ∧
    M.getMem (sl V.sp 0x98) = BitVec.ofNat 64 (fls false t).length ∧
    M.getMem (sl V.sp 0xa0) = M.getMem (tP V.sp M t + 0x20#64) ∧ M.getMem (sl V.sp 0x78) = BitVec.ofNat 64 t

/-- **Form `k`'s header stored** (labels 330 to 332): `UC`'s facts at `k + 1` (without the form bound), for the
memory with the header (`nt`, the terms' buffer, `nt`) stored at `24 k` in the clone's forms' buffer. -/
theorem uc_post (hO : Ok V L need) {D t j k : Nat} {r r' : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (h : UB V D t j k (tms false t j k).length r M g lv) (h2 : r' .x2 = V.sp)
    (e24 : r' .x24 = M.getMem (sl V.sp 216)) (e19 : r' .x19 = fmP M (flP V.sp M false t j) k + 24#64)
    (e22 : r' .x22 = BitVec.ofNat 64 k + 1#64)
    (e8 : r' .x8 = BitVec.ofNat 64 ((cds false t j).length - k) + 18446744073709551615#64) :
    ∃ bF, TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t (vcap (·.flushes.push.length) (t + 1))
      (vcap (·.flushes.pull.length) t) (vcap (·.countColumns.length) t)
      ((blk V.rows t).1 ++ ((fls false t).take j).map (bb V.rows t)) (blk V.rows t).2.1 (blk V.rows t).2.2 bF r'
      (((M.setMem (M.getMem (sl V.sp 216) + BitVec.ofNat 64 (24 * k)) (BitVec.ofNat 64 (tms false t j k).length)).setMem
        (M.getMem (sl V.sp 216) + BitVec.ofNat 64 (24 * k + 8)) (M.getMem (sl V.sp 232))).setMem
        (M.getMem (sl V.sp 216) + BitVec.ofNat 64 (24 * k + 16)) (BitVec.ofNat 64 (tms false t j k).length)) g lv ∧
    ∀ M3, M3 = (((M.setMem (M.getMem (sl V.sp 216) + BitVec.ofNat 64 (24 * k))
        (BitVec.ofNat 64 (tms false t j k).length)).setMem
        (M.getMem (sl V.sp 216) + BitVec.ofNat 64 (24 * k + 8)) (M.getMem (sl V.sp 232))).setMem
        (M.getMem (sl V.sp 216) + BitVec.ofNat 64 (24 * k + 16)) (BitVec.ofNat 64 (tms false t j k).length)) →
    BufW GenF.Layouts.Form.byteSize FormAtH M3 (r' .x24) (cds false t j).length ((cds false t j).take (k + 1)) bF ∧
    M3.getMem (sl V.sp 0xd8) = r' .x24 ∧ r' .x19 = fmP M3 (flP V.sp M3 false t j) (k + 1) ∧
    M3.getMem (sl V.sp 0xe0) = fmP M3 (flP V.sp M3 false t j) (cds false t j).length ∧
    r' .x22 = BitVec.ofNat 64 (k + 1) ∧ r' .x8 = BitVec.ofNat 64 ((cds false t j).length - (k + 1)) ∧
    M3.getMem (sl V.sp 0xa8) = BitVec.ofNat 64 (cds false t j).length ∧
    M3.getMem (sl V.sp 0xb0) = BitVec.ofNat 64 j ∧
    M3.getMem (sl V.sp 0xb8) = BitVec.ofNat 64 ((blk V.rows t).1.length + j) ∧
    M3.getMem (sl V.sp 0x140) = BitVec.ofNat 64 (blk V.rows t).2.1.length ∧
    M3.getMem (sl V.sp 0x158) = BitVec.ofNat 64 (blk V.rows t).2.2.length ∧
    M3.getMem (sl V.sp 0x98) = BitVec.ofNat 64 (fls false t).length ∧
    M3.getMem (sl V.sp 0xa0) = M3.getMem (tP V.sp M3 t + 0x20#64) ∧
    M3.getMem (sl V.sp 0x78) = BitVec.ofNat 64 t := by
  obtain ⟨hj, hk, bF, bQ, hT, hFb, hQb, h24, h18, h9, h23, h20, h19, he0, h22, h8, ha8, hb0, hb8, h140, h158, h98,
    ha0, h78⟩ := h
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := id hT
  have hA := hB.heap.1
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ (bF ++ bQ)), b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hbT : ∀ b ∈ bT, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hbF : ∀ b ∈ bF, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hbQ : ∀ b ∈ bQ, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hn24 := (FUF.fl_at hWs hA hbT hTl false ht hj).2.2.2
  have hnd0 := hB.heap.2.1.nodup_iff.1 (canon_nodup hB.heap.1.1.2.2.1)
  have hnd1 := (List.nodup_append.1 (List.nodup_append.1 hnd0).1).2.1
  have hBt := (List.nodup_append.1 hnd1).2.1
  obtain ⟨buf, ebs, hle, hc, hw, hbuf, hl, he, rfl⟩ := id hFb
  rcases hbuf with ⟨h0, -⟩ | ⟨hpos, cF, rfl, hca, hcs⟩
  · simp only [GenF.Layouts.Form.byteSize] at h0; omega
  have esz : GenF.Layouts.Form.byteSize = 24 := rfl
  have hw' := hw
  have hcs' := hcs
  rw [esz] at hw' hcs'
  have hcl : cF ∈ lv := hbF cF (by simp)
  have hTne : ∀ b ∈ bT, b ≠ cF := fun b hb => nd_ne hnd1 (by simp [hb]) (by simp)
  have hQne : ∀ b ∈ bQ, b ≠ cF := fun b hb => (nd_ne hBt (a := cF) (by simp) hb).symm
  have hEne : ∀ b ∈ ebs.flatten, b ≠ cF := fun b hb =>
    (nd_ne (List.nodup_append.1 hBt).1 (List.mem_singleton_self cF) hb).symm
  set M3 := (((M.setMem (M.getMem (sl V.sp 216) + BitVec.ofNat 64 (24 * k))
      (BitVec.ofNat 64 (tms false t j k).length)).setMem
      (M.getMem (sl V.sp 216) + BitVec.ofNat 64 (24 * k + 8)) (M.getMem (sl V.sp 232))).setMem
      (M.getMem (sl V.sp 216) + BitVec.ofNat 64 (24 * k + 16)) (BitVec.ofNat 64 (tms false t j k).length)) with eM3
  set F := M.getMem (sl V.sp 216) with eF
  have tA : ∀ o, o ≤ 16 → (F + BitVec.ofNat 64 (24 * k + o)).toNat = F.toNat + 24 * k + o := fun o ho => by
    rw [toNat_add_ofNat (by omega)]; omega
  have tA0 : (F + BitVec.ofNat 64 (24 * k)).toNat = F.toNat + 24 * k := tA 0 (by omega)
  have mA : ∀ o, o ≤ 16 → cF.Mem (F + BitVec.ofNat 64 (24 * k + o)).toNat := fun o ho => by
    have := le_alignSize (24 * (cds false t j).length)
    simp only [Hole.Mem, Hole.stop, hca, hcs', tA o ho]; omega
  have hf : FrameW (fun a => cF.Mem a.toNat) M M3 := by
    rw [eM3]
    exact (((FrameW.refl _ M).setMem (mA 0 (by omega))).setMem (mA 8 (by omega))).setMem (mA 16 (by omega))
  have hS : ∀ o, o < 0x240 → M3.getMem (sl V.sp o) = M.getMem (sl V.sp o) := fun o ho =>
    slot_keepB hO.fx.ctx hA hcl hf ho
  have hkb : ∀ b ∈ lv, b ≠ cF → ∀ y : Word, b.Mem y.toNat → M3.getMem y = M.getMem y := fun b hb hne y hm =>
    hf.getMem (fun hy => store_out hA hcl hb hne hy hm rfl)
  have nA : ∀ a b, a ≤ 16 → b ≤ 16 → a ≠ b →
      F + BitVec.ofNat 64 (24 * k + a) ≠ F + BitVec.ofNat 64 (24 * k + b) :=
    fun a b ha hb hab e => by have h1 := tA a ha; rw [e, tA b hb] at h1; omega
  have kw : ∀ y : Word, y.toNat < F.toNat + 24 * k → M3.getMem y = M.getMem y := fun y hy => by
    have ne : ∀ o, o ≤ 16 → y ≠ F + BitVec.ofNat 64 (24 * k + o) := fun o ho e => by
      have := tA o ho; rw [← e] at this; omega
    have ne0 : y ≠ F + BitVec.ofNat 64 (24 * k) := fun e => by have := tA0; rw [← e] at this; omega
    rw [eM3, MachineState.getMem_setMem_ne (ne 16 (by omega)), MachineState.getMem_setMem_ne (ne 8 (by omega)),
      MachineState.getMem_setMem_ne ne0]
  -- the forms' pointers kept
  obtain ⟨⟨bP, hbPT, hbPl, hmP⟩, hA8, -, -⟩ := FUF.fl_at hWs hA hbT hTl false ht hj
  simp only [Bool.false_eq_true, ite_false] at hmP hA8
  obtain ⟨-, -, b8, hb8T, hb8l, hm8⟩ := hA8 8 (.inl rfl)
  have etP : tP V.sp M3 t = tP V.sp M t := by simp only [tP, hS 0x108 (by decide)]
  have eP' : M3.getMem (tP V.sp M t + 32#64) = M.getMem (tP V.sp M t + 32#64) :=
    hkb bP hbPl (hTne bP hbPT) _ hmP
  have eflP : flP V.sp M3 false t j = flP V.sp M false t j := by
    simp only [flP, etP, Bool.false_eq_true, ite_false]; rw [eP']
  have efm : fmP M3 (flP V.sp M3 false t j) = fmP M (flP V.sp M false t j) := by
    funext i; simp only [fmP]; rw [eflP, hkb b8 hb8l (hTne b8 hb8T) _ hm8]
  -- the new form
  have a3 : ∀ o1 o2 o, o1 + o2 = o → F + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 o1 + BitVec.ofNat 64 o2 =
      F + BitVec.ofNat 64 (24 * k + o) := fun o1 o2 o h => by
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat, ← h]
  have hQ3 := bufW_keep tEl_keep hQb fun y ⟨b, hb, hm⟩ => hkb b (hbQ b hb) (hQne b hb) y hm
  rw [List.take_length] at hQ3
  have ecd : (cds false t j)[k] = (cds false t j).getD k {} := (List.getD_eq_getElem _ _ hk).symm
  have hnew : FormAtH M3 (F + BitVec.ofNat 64 (24 * k)) ((cds false t j)[k]) bQ := by
    obtain ⟨bufq, ebsq, hleq, hcq, hwq, hbufq, hlq, heq, rfl⟩ := hQ3
    rw [ecd]
    refine ⟨(tms false t j k).length, M.getMem (sl V.sp 232), bufq, ebsq, ?_, ?_, ?_, hleq, hcq, hwq, hbufq, hlq,
      heq, rfl⟩
    · rw [a3 _ _ 0 rfl, eM3, MachineState.getMem_setMem_ne (nA 0 16 (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (nA 0 8 (by omega) (by omega) (by omega))]
      exact MachineState.getMem_setMem_eq
    · rw [a3 _ _ 8 rfl, eM3, MachineState.getMem_setMem_ne (nA 8 16 (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_eq]
    · rw [a3 _ _ 16 rfl, eM3, MachineState.getMem_setMem_eq]
  refine ⟨[cF] ++ ebs.flatten ++ bQ, GCommon.tlp_frameB hO hT (cb := cF) (by simp) hf
      (by simp only [eM3, MachineState.code_setMem]) h2, fun M3' eM3' => ?_⟩
  subst eM3'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e24, List.take_succ_eq_append_getElem hk]
    refine ⟨[cF], ebs ++ [bQ], by simp, hc, hw, .inr ⟨hpos, cF, rfl, hca, hcs⟩,
      by simp only [List.length_append, List.length_singleton, List.length_take, hl],
      fun i hi hi' => ?_, by simp⟩
    by_cases hik : i < k
    · have hik' : i < (List.take k (cds false t j)).length := by rw [List.length_take]; omega
      rw [List.getElem_append_left hik', List.getElem_append_left (by rw [hl]; exact hik')]
      refine FUC.fEl_keep _ _ _ _ _ (he i hik' (by omega)) (by
        simp only [GenF.Layouts.Form.byteSize]; rw [toNat_add_ofNat (by omega)]; omega)
        (fun y h1 h2 => kw y (by
          simp only [GenF.Layouts.Form.byteSize] at h2; rw [toNat_add_ofNat (by omega)] at h2; omega)) ?_
      rintro y ⟨b, hb, hm⟩
      have hbE : b ∈ ebs.flatten := List.mem_flatten.2 ⟨_, List.getElem_mem _, hb⟩
      exact hkb b (hbF b (by simp [hbE])) (hEne b hbE) y hm
    · have e : i = k := by simp at hi; omega
      subst e
      rw [List.getElem_append_right (by simp), List.getElem_append_right (by simp [hl])]
      simpa [hl, GenF.Layouts.Form.byteSize, Nat.min_eq_left hk.le] using hnew
  · rw [hS 0xd8 (by decide), e24]
  · rw [e19, efm]; exact addc _ _ _ _ (by omega)
  · rw [hS 0xe0 (by decide), efm]; exact he0
  · rw [e22, BitVec.ofNat_add_ofNat]
  · rw [e8]; exact dec1 hk
  · rw [hS _ (by decide)]; exact ha8
  · rw [hS _ (by decide)]; exact hb0
  · rw [hS _ (by decide)]; exact hb8
  · rw [hS _ (by decide)]; exact h140
  · rw [hS _ (by decide)]; exact h158
  · rw [hS _ (by decide)]; exact h98
  · rw [hS 0xa0 (by decide), etP, eP']; exact ha0
  · rw [hS _ (by decide)]; exact h78

/-- `uc_post` past the form loop: label 263's facts. -/
theorem uc_526 (hO : Ok V L need) {D t j k : Nat} {r r' : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (h : UB V D t j k (tms false t j k).length r M g lv) (hkn : k + 1 = (cds false t j).length)
    (h2 : r' .x2 = V.sp) (e24 : r' .x24 = M.getMem (sl V.sp 216))
    (e19 : r' .x19 = fmP M (flP V.sp M false t j) k + 24#64) (e22 : r' .x22 = BitVec.ofNat 64 k + 1#64)
    (e8 : r' .x8 = BitVec.ofNat 64 ((cds false t j).length - k) + 18446744073709551615#64) :
    S526 V D t j r'
      (((M.setMem (M.getMem (sl V.sp 216) + BitVec.ofNat 64 (24 * k)) (BitVec.ofNat 64 (tms false t j k).length)).setMem
        (M.getMem (sl V.sp 216) + BitVec.ofNat 64 (24 * k + 8)) (M.getMem (sl V.sp 232))).setMem
        (M.getMem (sl V.sp 216) + BitVec.ofNat 64 (24 * k + 16)) (BitVec.ofNat 64 (tms false t j k).length)) g lv := by
  obtain ⟨bF, hT, hR⟩ := uc_post hO h h2 e24 e19 e22 e8
  obtain ⟨hB, hd8, -, -, -, -, ha8, hb0, hb8, h140, h158, h98, ha0, h78⟩ := hR _ rfl
  rw [hkn, List.take_length] at hB
  exact ⟨h.1, bF, hT, hB, hd8, ha8, hb0, hb8, h140, h158, h98, ha0, h78⟩

/-- `uc_post` at the next form: `UC` at `k + 1`. -/
theorem uc_668 (hO : Ok V L need) {D t j k : Nat} {r r' : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (h : UB V D t j k (tms false t j k).length r M g lv) (hkn : k + 1 < (cds false t j).length)
    (h2 : r' .x2 = V.sp) (e24 : r' .x24 = M.getMem (sl V.sp 216))
    (e19 : r' .x19 = fmP M (flP V.sp M false t j) k + 24#64) (e22 : r' .x22 = BitVec.ofNat 64 k + 1#64)
    (e8 : r' .x8 = BitVec.ofNat 64 ((cds false t j).length - k) + 18446744073709551615#64) :
    V.on UC D t j (k + 1) r'
      (((M.setMem (M.getMem (sl V.sp 216) + BitVec.ofNat 64 (24 * k)) (BitVec.ofNat 64 (tms false t j k).length)).setMem
        (M.getMem (sl V.sp 216) + BitVec.ofNat 64 (24 * k + 8)) (M.getMem (sl V.sp 232))).setMem
        (M.getMem (sl V.sp 216) + BitVec.ofNat 64 (24 * k + 16)) (BitVec.ofNat 64 (tms false t j k).length)) g lv := by
  obtain ⟨bF, hT, hR⟩ := uc_post hO h h2 e24 e19 e22 e8
  obtain ⟨hB, hd8, h19, he0, h22, h8, ha8, hb0, hb8, h140, h158, h98, ha0, h78⟩ := hR _ rfl
  exact ⟨h.1, hkn, bF, hT, hB, hd8, h19, he0, h22, h8, ha8, hb0, hb8, h140, h158, h98, ha0, h78⟩

set_option maxHeartbeats 260000 in
set_option rv_sym.heap true in
/-- **Labels 321 to 333**: form `k`'s header (`nt`, the terms' buffer, `nt`) stored in the clone's forms' buffer,
to `UC` at `k + 1` or past the form loop (label 263). -/
theorem segF (hO : Ok V L need) {D t j k : Nat}
    (kC : k + 1 < (cds false t j).length → From V (V.on UC D t j (k + 1)) 668)
    (kK : k + 1 = (cds false t j).length → ∀ r M g lv, S526 V D t j r M g lv → At V 526 r M) :
    From V (UB V D t j k (tms false t j k).length) 642 := by
  intro r M g lv hU
  obtain ⟨hj, hk, bF, bQ, hT, hFb, hQb, h24, h18, h9, h23, h20, h19, he0, h22, h8, ha8, hb0, hb8, h140, h158, h98,
    ha0, h78⟩ := id hU
  have hTc := hT
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := hTc
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ (bF ++ bQ)), b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hbF : ∀ b ∈ bF, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hn24 := (FUF.fl_at hWs hB.heap.1 (fun b hb => hin b (by simp [hb])) hTl false ht hj).2.2.2
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h22 (And.intro h8 (And.intro h19 h20)))
  rv_introT hR
  have enf : nfm false t j = (cds false t j).length := rfl
  rw [enf] at hn24
  rv_symTH hp stop [668, 526] with [hL]
  rv_symTH hp stop [668, 526] with [hL]
  all_goals have e24k : BitVec.ofNat 64 k <<< 4 + BitVec.ofNat 64 k <<< 3 = BitVec.ofNat 64 (24 * k) := x24 (by omega)
  all_goals simp only [e24k]
  all_goals have eF8 : M.getMem (V.sp + 216#64) + BitVec.ofNat 64 (24 * k) + 8#64 =
      M.getMem (V.sp + 216#64) + BitVec.ofNat 64 (24 * k + 8) := addc _ _ _ _ (by omega)
  all_goals have eF16 : M.getMem (V.sp + 216#64) + BitVec.ofNat 64 (24 * k) + 16#64 =
      M.getMem (V.sp + 216#64) + BitVec.ofNat 64 (24 * k + 16) := addc _ _ _ _ (by omega)
  all_goals try simp only [eF8, eF16]
  all_goals have hacc := fun o (ho : o ≤ 16) => buf_acc hWs hFb hB.heap.1 hbF (t := 24 * k + o) (by
    simp only [GenF.Layouts.Form.byteSize]; omega)
  all_goals try first
    | (side_head inWindow => exact (hacc 0 (by decide)).2.1)
    | (side_head inWindow => exact (hacc _ (by decide)).2.1)
    | (side_head hMod => exact (hacc 0 (by decide)).2.2.1 (by omega))
    | (side_head hMod => exact (hacc _ (by decide)).2.2.1 (by omega))
    | (side_head noCodeAt =>
        exact (hWs.after rfl).noCodeAt (hacc 0 (by decide)).2.1 (by decide))
    | (side_head noCodeAt =>
        exact (hWs.after (by simp only [MachineState.code_setMem])).noCodeAt (hacc _ (by decide)).2.1 (by decide))
  all_goals rw [dec1 hk] at hc
  · have hc' : (BitVec.ofNat 64 ((cds false t j).length - (k + 1))).toNat = (cds false t j).length - (k + 1) := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [hc, BitVec.toNat_ofNat, Nat.zero_mod] at hc'
    have hkn : k + 1 = (cds false t j).length := by omega
    exact kK hkn _ _ g lv (uc_526 hO hU hkn (Tactic.rf_get_x2 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x8 ..))
  · have hkn : k + 1 < (cds false t j).length := by
      refine Nat.lt_of_not_le fun hle => hc ?_
      rw [show (cds false t j).length - (k + 1) = 0 by omega]
    exact kC hkn _ _ g lv (uc_668 hO hU hkn (Tactic.rf_get_x2 ..) (Tactic.rf_get_x24 ..) (Tactic.rf_get_x19 ..)
      (Tactic.rf_get_x22 ..) (Tactic.rf_get_x8 ..))

end GUT

end Rv64mc.ProofF.Layout.BuildLayout

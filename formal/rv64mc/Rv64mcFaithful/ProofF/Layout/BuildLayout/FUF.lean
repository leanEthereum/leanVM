/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.FUF

  **UF of `build_layout`** (`GUF`, labels 288 to 320): push's flush `j` read (its form count `nf`, never `0` by
  `counts_pos`), the clone's forms' buffer (`24 nf` bytes, `allocate_first_fit` into `sp + 0x160`, `halt` on `Err`,
  the part's stop), `used` raised, to push's form loop head `UC` at form `0`.

  ## Main results

  * in `FUF`: `x24`, `fv_at`, `fl_at` (flush `j`'s header in the tables' value), `tlp_move` (`TLp` through a part
    that adds blocks), `S600`, `segA`, `segB`
  * `gUF`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.FOT
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)
open Rv64mc.ProofF.Layout.Tables (sl getMem_sl_ne)
open Rv64mc.ProofF.Layout.Frame (KpO)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)

namespace FUF

variable {V : Ent} {L : Link} {need : Nat}

/-- `(n << 4) + (n << 3)`, the code's `24 n`. -/
theorem x24 {n : Nat} (h : 24 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 4 + BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (24 * n) := by
  rw [shl4 n (by omega), shl3 n (by omega), BitVec.ofNat_add_ofNat]
  congr 1; omega

/-- **Element `j` of a `Vec<Vec<Form>>`**: its pointer and length words in a block of the vector, its length. -/
theorem fv_at {env : EnvH} {top : Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hW : WindowsH env top M)
    (hA : AllocAt env.alloc M g lv) {a : Word} {fss : List (List Form)} {bs : List Hole}
    (h : FormVecsAtH M a fss bs) (hbl : ∀ b ∈ bs, b ∈ lv) {j : Nat} (hj : j < fss.length) :
    (∀ o, o = 8 ∨ o = 16 → inWindow (M.getMem (a + 8#64) + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o) 8 = true ∧
      (M.getMem (a + 8#64) + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o).toNat % 8 = 0 ∧
      ∃ b ∈ bs, b ∈ lv ∧ b.Mem (M.getMem (a + 8#64) + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o).toNat) ∧
    M.getMem (M.getMem (a + 8#64) + BitVec.ofNat 64 (24 * j) + 16#64) = BitVec.ofNat 64 fss[j].length ∧
    24 * fss[j].length < 2 ^ 64 := by
  obtain ⟨cap, ptr, buf, ebs, -, hptr, -, hle, hc, hpc, hbuf, hel, hE, hbs⟩ := h
  have hW2 : BufW 24 FormsAtH M ptr cap fss bs := ⟨buf, ebs, hle, hc, hpc, hbuf, hel, hE, hbs⟩
  simp only [GenF.Layouts.Vec.ptr] at hptr
  rw [hptr]
  obtain ⟨cap3, ptr3, -, -, -, -, hlen3, hle3, -, hpc3, -⟩ := hE j hj (by omega)
  simp only [GenF.Layouts.Form.byteSize] at hpc3
  refine ⟨fun o ho => ?_, by simpa only [GenF.Layouts.Vec.len] using hlen3, by omega⟩
  obtain ⟨-, w, l, -, b, hb, hbl', hm⟩ := buf_acc hW hW2 hA hbl (t := 24 * j + o)
    (by rcases ho with rfl | rfl <;> omega)
  rw [FOT.aofs]
  exact ⟨w, l (by rcases ho with rfl | rfl <;> omega), b, hb, hbl', hm⟩

/-- **Flush `j` of table `t`** (`sd`: pull) in the tables' value: the flushes' pointer word in a block of `bT`, the
flush header's pointer and length words in blocks of `bT`, its form count. -/
theorem fl_at {env : EnvH} {top sp : Word} {M : MachineState} {g : LHeap} {lv bT : List Hole}
    (hW : WindowsH env top M) (hA : AllocAt env.alloc M g lv) (hbT : ∀ b ∈ bT, b ∈ lv) (hTl : Tl sp M bT)
    (sd : Bool) {t j : Nat} (ht : t < 6) (hj : j < nfl sd t) :
    (∃ b ∈ bT, b ∈ lv ∧ b.Mem (tP sp M t + BitVec.ofNat 64 (if sd then 0x38 else 0x20)).toNat) ∧
    (∀ o, o = 8 ∨ o = 16 → inWindow (flP sp M sd t j + BitVec.ofNat 64 o) 8 = true ∧
      (flP sp M sd t j + BitVec.ofNat 64 o).toNat % 8 = 0 ∧
      ∃ b ∈ bT, b ∈ lv ∧ b.Mem (flP sp M sd t j + BitVec.ofNat 64 o).toNat) ∧
    M.getMem (flP sp M sd t j + 16#64) = BitVec.ofNat 64 (nfm sd t j) ∧ 24 * nfm sd t j < 2 ^ 64 := by
  obtain ⟨⟨cap, ptr, buf, ebs, -, hptr, hlen, hle, hc64, hpc, hbuf, hel, hE, hbs⟩, -, -, -, -, -⟩ := hTl
  have hp108 : M.getMem (sl sp 0x108) = ptr := by
    rw [← hptr]; simp only [sl, GenF.Layouts.Vec.ptr, FOT.aofs]
  have h6 : tablesRust.length = 6 := by decide +kernel
  have hW1 : BufW 80 TableAtH M ptr cap tablesRust bT := ⟨buf, ebs, hle, hc64, hpc, hbuf, hel, hE, hbs⟩
  rw [h6] at hle
  obtain ⟨-, -, b1, b2, -, ⟨c1, c2, hpu, hpl, hc12⟩, hb12⟩ := hE t (by rw [h6]; omega) (by rw [hel, h6]; omega)
  have hsub : ∀ b ∈ b2, b ∈ bT := fun b hb => by
    rw [hbs]; refine List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.getElem_mem (by rw [hel, h6]; omega), ?_⟩)
    rw [hb12]; exact List.mem_append_right _ hb
  have htab : Tables.tab t = tablesRust[t] := List.getD_eq_getElem _ _ (by omega)
  have hT : ∀ (o : Nat), o + 8 ≤ 48 → ∃ b ∈ bT, b ∈ lv ∧ b.Mem (ptr + BitVec.ofNat 64 (80 * t + 24 + o)).toNat :=
    fun o ho => by
      obtain ⟨-, -, -, -, b, hb, hbl, hm⟩ := buf_acc hW hW1 hA hbT (t := 80 * t + 24 + o) (by omega)
      exact ⟨b, hb, hbl, hm⟩
  have go : ∀ (o : Nat) (fss : List (List Form)) (c : List Hole), o + 16 ≤ 48 → (∀ b ∈ c, b ∈ b2) →
      FormVecsAtH M (ptr + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * t) +
        BitVec.ofNat 64 GenF.Layouts.Table.flushes + BitVec.ofNat 64 o) fss c → fls sd t = fss →
      tP sp M t + BitVec.ofNat 64 (if sd then 0x38 else 0x20) = ptr + BitVec.ofNat 64 (80 * t + 24 + o + 8) →
      (∃ b ∈ bT, b ∈ lv ∧ b.Mem (tP sp M t + BitVec.ofNat 64 (if sd then 0x38 else 0x20)).toNat) ∧
      (∀ o, o = 8 ∨ o = 16 → inWindow (flP sp M sd t j + BitVec.ofNat 64 o) 8 = true ∧
        (flP sp M sd t j + BitVec.ofNat 64 o).toNat % 8 = 0 ∧
        ∃ b ∈ bT, b ∈ lv ∧ b.Mem (flP sp M sd t j + BitVec.ofNat 64 o).toNat) ∧
      M.getMem (flP sp M sd t j + 16#64) = BitVec.ofNat 64 (nfm sd t j) ∧ 24 * nfm sd t j < 2 ^ 64 := by
    intro o fss c ho hc h hf ea
    have ea' : tP sp M t + BitVec.ofNat 64 (if sd then 0x38 else 0x20) = ptr +
        BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * t) + BitVec.ofNat 64 GenF.Layouts.Table.flushes +
        BitVec.ofNat 64 o + 8#64 := by
      rw [ea]; simp only [FOT.aofs, GenF.Layouts.Table.byteSize, GenF.Layouts.Table.flushes, Nat.add_assoc]
    have hj' : j < fss.length := by rw [← hf]; exact hj
    obtain ⟨hA8, hlen, hb⟩ := fv_at hW hA h (fun b hb => hbT _ (hsub _ (hc _ hb))) hj'
    have hn : nfm sd t j = fss[j].length := by
      simp only [nfm, cds, hf, List.getD_eq_getElem _ _ hj']
    refine ⟨by rw [ea]; exact hT (o + 8) (by omega), ?_⟩
    simp only [flP]
    rw [ea', hn]
    refine ⟨fun o ho => ?_, hlen, hb⟩
    · obtain ⟨w, l, b, hb', hbl, hm⟩ := hA8 o ho
      exact ⟨w, l, b, hsub _ (hc _ hb'), hbl, hm⟩
  cases sd
  · exact go 0 _ c1 (by decide) (fun b hb => by rw [hc12]; simp [hb]) hpu (by rw [fls, htab]; rfl)
      (by simp only [tP, hp108, FOT.aofs, Bool.false_eq_true, ite_false])
  · exact go 24 _ c2 (by decide) (fun b hb => by rw [hc12]; simp [hb]) hpl (by rw [fls, htab]; rfl)
      (by simp only [tP, hp108, FOT.aofs, ite_true])

/-- Every flush has fewer than `1000` forms. -/
theorem nfm_lt : ∀ sd t, t < 6 → ∀ j, j < nfl sd t → nfm sd t j < 1000 := by
  decide +kernel

/-- **`TLp` through a part that adds the blocks `N`**: the slots `TLp` reads and the blocks in use kept. -/
theorem tlp_move {D D' t cu cl cc : Nat} {u l c : List BusBlock} {Bt N : List Hole} {r r' : Reg → Word}
    {M M' : MachineState} {g g' : LHeap} {lv lv' : List Hole}
    (h : TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t cu cl cc u l c Bt r M g lv)
    (hB : ∀ B, Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv →
      Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D' (B ++ N) r' M' g' lv')
    (hs : ∀ p ∈ FOT.tlpSlots, M'.getMem (sl V.sp p) = M.getMem (sl V.sp p))
    (hk : ∀ b ∈ lv, ∀ a : Word, b.Mem a.toNat → M'.getMem a = M.getMem a) :
    TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D' t cu cl cc u l c (Bt ++ N) r' M' g' lv' := by
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB0, hF, hT⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := h
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ Bt), b ∈ lv := fun b hb =>
    hB0.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have bk : ∀ X : List Hole, (∀ b ∈ X, b ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ Bt)) →
      Multilinear.ExtendClaims.BK M M' X := fun X hX y ⟨b, hb, hm⟩ => hk b (hin b (hX b hb)) y hm
  have hk' : ∀ p ∈ FOT.tlpSlots, M'.getMem (sl V.sp p) = M.getMem (sl V.sp p) := hs
  simp only [FOT.tlpSlots, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hs
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hF
  obtain ⟨bH, hbH, hbHm⟩ := FCH.hts_words hT
  have sub : ∀ q ∈ [0x100, 0x108, 0x110, 0x28, 0x40, 0x50, 0x60, 0xf8], q ∈ FOT.tlpSlots := by decide
  have sub' : ∀ q ∈ [0x118, 0x58, 0x88, 0x120, 0x130, 0x138, 0x148, 0x150], q ∈ FOT.tlpSlots := by decide
  refine ⟨ht, bh, bT, bu, bl, bc, ⟨by simpa only [List.append_assoc] using hB _ hB0,
    ⟨g1, g2, hs.1.trans g3, hs.2.1.trans g4, hs.2.2.1.trans g5, hs.2.2.2.1.trans g6, hs.2.2.2.2.1.trans g7⟩, ?_⟩,
    tl_keep hTl (fun q hq => hk' q (sub q hq)) (bk bT fun b hb => by simp [hb]),
    vecs_keep hVs (fun q hq => hk' q (sub' q hq)) (bk _ fun b hb => by
        simp only [List.mem_append] at hb ⊢; rcases hb with (h | h) | h <;> simp [h]),
    (hk' 0xf0 (by decide)).trans hf0, (hk' 0xc0 (by decide)).trans hc0, (hk' 0xc8 (by decide)).trans hc8, ?_⟩
  · unfold Hts
    rw [hk' 0x68 (by decide)]
    exact FCH.bufU_keep hT fun i hi => bk bh (fun b hb => by simp [hb]) _
      ⟨bH, hbH, hbHm i (by simp [hts, g2, tableLogFloorsRust] at hi; omega)⟩
  · rw [hk' 0xd0 (by decide), tP, hk' 0x108 (by decide)]
    exact hd0

/-- **Label 300** at flush `j`: `UF`'s `TLp` and slots, `j` at `sp + 0xb0`, the form count `nf` in `s1`, the forms'
pointer in `s3`, `24 nf` in `s2`; the flushes' pointer word and the forms' pointer word in blocks in use. -/
def S600 (V : Ent) (D t j : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  j < nfl false t ∧ 0 < nfm false t j ∧ 24 * nfm false t j < 2 ^ 64 ∧
    TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t (vcap (·.flushes.push.length) (t + 1))
      (vcap (·.flushes.pull.length) t) (vcap (·.countColumns.length) t)
      ((blk V.rows t).1 ++ ((fls false t).take j).map (bb V.rows t)) (blk V.rows t).2.1 (blk V.rows t).2.2 [] r M g lv ∧
    M.getMem (sl V.sp 0xb8) = BitVec.ofNat 64 ((blk V.rows t).1.length + j) ∧
    M.getMem (sl V.sp 0x140) = BitVec.ofNat 64 (blk V.rows t).2.1.length ∧
    M.getMem (sl V.sp 0x158) = BitVec.ofNat 64 (blk V.rows t).2.2.length ∧
    M.getMem (sl V.sp 0x98) = BitVec.ofNat 64 (nfl false t) ∧
    M.getMem (sl V.sp 0xa0) = M.getMem (tP V.sp M t + 0x20#64) ∧ M.getMem (sl V.sp 0x78) = BitVec.ofNat 64 t ∧
    M.getMem (sl V.sp 0xb0) = BitVec.ofNat 64 j ∧ r .x9 = BitVec.ofNat 64 (nfm false t j) ∧
    r .x19 = M.getMem (flP V.sp M false t j + 8#64) ∧ r .x18 = BitVec.ofNat 64 (24 * nfm false t j) ∧
    r .x21 = 0xa0002010#64 ∧ (∃ b ∈ lv, b.Mem (tP V.sp M t + 0x20#64).toNat) ∧
    ∃ b ∈ lv, b.Mem (flP V.sp M false t j + 8#64).toNat

set_option rv_sym.heap true in
/-- **Labels 288 to 299**: flush `j`'s header read, its form count (never `0`: `counts_pos`, so 400 is not taken),
`j` into its slot. -/
theorem segA (hO : Ok V L need) {D t j : Nat} (k : ∀ r M g lv, S600 V D t j r M g lv → At V 600 r M) :
    From V (V.on UF D t j) 576 := by
  intro r M g lv ⟨hj, hT, hb8, h140, h158, h14, h8, h98, ha0, h78, h20, h21⟩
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
  have hpos := (counts_pos.1 t ht).2.2.2.1 j hj
  have hj64 : 24 * j < 2 ^ 64 := by
    have : (fls false t).length < 100 := by interval_cases t <;> decide +kernel
    omega
  obtain ⟨⟨bP, hbP, hbPl, hmP⟩, hA8, hnf, hn64⟩ := fl_at hWs hB.heap.1 hbT hTl false ht hj
  simp only [Bool.false_eq_true, ite_false] at hbP hmP hA8 hnf
  obtain ⟨w8, l8, b8, -, hb8l, hm8⟩ := hA8 8 (.inl rfl)
  obtain ⟨w16, l16, -⟩ := hA8 16 (.inr rfl)
  have hhp : ∀ {b : Hole} {a : Word}, b ∈ lv → b.Mem a.toNat → a.toNat < 0x78000000 := fun hb hm => by
    have := Frame.blk_heap hO.fx.ctx hB.heap.1 hb; simp only [Hole.Mem, Hole.stop] at hm; omega
  have n8 := hhp hb8l hm8
  have eJ := x24 hj64
  have ha0' : M.getMem (V.sp + 160#64) = M.getMem (tP V.sp M t + 0x20#64) := ha0
  simp only [sl] at hb8 h140 h158 h98 h78
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h14 h21)
  rv_introT hR
  rv_symTH hp stop [600, 800] with [hL]
  · rw [ha0', eJ]; exact w16
  · rw [ha0', eJ]; exact l16
  · rw [ha0', eJ] at hc
    exact absurd (ofNat_eq_zero (by omega) (hnf.symm.trans hc)) (by omega)
  · rw [ha0', eJ]; exact w8
  · rw [ha0', eJ]; exact l8
  have nP : (tP V.sp M t + 32#64).toNat < 0x78000000 := hhp hbPl hmP
  have e108 : (M.setMem (V.sp + 176#64) (BitVec.ofNat 64 j)).getMem (sl V.sp 0x108) = M.getMem (sl V.sp 0x108) :=
    getMem_sl_ne (by decide)
  have rd : ∀ a : Word, a.toNat < 0x78000000 →
      (M.setMem (V.sp + 176#64) (BitVec.ofNat 64 j)).getMem a = M.getMem a :=
    fun a ha => MachineState.getMem_setMem_ne (FOT.heap_ne hO (.inl ha) (o := 0xb0) (by decide))
  have etP : tP V.sp (M.setMem (V.sp + 176#64) (BitVec.ofNat 64 j)) t = tP V.sp M t := by
    simp only [tP, e108]
  have eP : (M.setMem (V.sp + 176#64) (BitVec.ofNat 64 j)).getMem (tP V.sp M t + 32#64) =
      M.getMem (tP V.sp M t + 32#64) := rd _ nP
  have eflP : flP V.sp (M.setMem (V.sp + 176#64) (BitVec.ofNat 64 j)) false t j = flP V.sp M false t j := by
    simp only [flP, etP, Bool.false_eq_true, ite_false]; rw [eP]
  have e9 : M.getMem (M.getMem (V.sp + 160#64) + (BitVec.ofNat 64 j <<< 4 + BitVec.ofNat 64 j <<< 3) + 16#64) =
      BitVec.ofNat 64 (nfm false t j) := by rw [ha0', eJ]; exact hnf
  have e19 : (M.setMem (V.sp + 176#64) (BitVec.ofNat 64 j)).getMem
      (M.getMem (V.sp + 160#64) + (BitVec.ofNat 64 j <<< 4 + BitVec.ofNat 64 j <<< 3) + 8#64) =
      M.getMem (flP V.sp M false t j + 8#64) := by rw [ha0', eJ]; exact rd _ n8
  rw [ha0'] at e9 e19
  refine k _ _ g lv ⟨hj, hpos.1, hn64, FOT.tlp_store hO hT (o := 0xb0) (by decide) (by decide) (by decide) _
    (Tactic.rf_get_x2 ..), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Tactic.rf_get_x21 .., ⟨bP, hbPl, ?_⟩,
    ⟨b8, hb8l, ?_⟩⟩
  all_goals simp (disch := decide) only [sl, getMem_sl_ne, MachineState.getMem_setMem_eq, Tactic.rf_get_x9,
    Tactic.rf_get_x19, Tactic.rf_get_x18, e9, e19, eflP, etP, eP, x24 hn64, rd _ n8, hb8, h140, h158, h98, h78, ha0']
  all_goals first | exact hmP | exact hm8

set_option rv_sym.heap true in
/-- **Labels 300 to 320**: the clone's forms' buffer (`24 nf` bytes, `allocate_first_fit` into `sp + 0x160`, `halt`
on `Err`, the part's stop), `used` raised, the form loop's slots, to `UC` at form `0`. -/
theorem segB (hO : Ok V L need) {D t j : Nat} (hS : Stops V (D + cF false t j))
    (k : From V (V.on UC (D + cF false t j) t j 0) 668) : ∀ r M g lv, S600 V D t j r M g lv → At V 600 r M := by
  intro r M g lv ⟨hj, hpos, hn64, hT, hb8, h140, h158, h98, ha0, h78, hb0, h9, h19, h18, h21, ⟨bP, hbP, hmP⟩,
    ⟨b8, hb8l, hm8⟩⟩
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
  have hsz : (BitVec.ofNat 64 (24 * nfm false t j)).toNat = 24 * nfm false t j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hcF : cF false t j = alignSize (24 * nfm false t j) := by
    simp only [cF, bufCost, GenF.Layouts.Form.byteSize, Nat.pos_iff_ne_zero.1 hpos, ite_false]
  rw [hcF] at hS k
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h9 (And.intro h18 (And.intro h19 h21)))
  rv_introT hR
  rv_symTH hp stop [668] with [hL, hAl] using [ha, hH]
  · exact hB.static
  · rw [hsz]; have := nfm_lt false t ht j hj; simp only [show (8#64 : Word).toNat = 8 from rfl]; omega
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
  generalize hMf : ((Ma.setMem (V.sp + 224#64) (M.getMem (flP V.sp M false t j + 8#64) +
    BitVec.ofNat 64 (24 * nfm false t j))).setMem (V.sp + 168#64) (BitVec.ofNat 64 (nfm false t j))).setMem
    (V.sp + 216#64) (MachineState.getMem m1 (V.sp + 352#64)) = Mf
  have hfw : FrameW (Frame.FW V.toEnt 0xa8 0xe8) Ma Mf := by
    rw [← hMf]
    refine FrameW.setMem (FrameW.setMem (FrameW.setMem (FrameW.refl _ _) ?_) ?_) ?_
    all_goals exact Frame.fw_sl hO.fx.ctx (by decide) (by decide) (by decide)
  have hcd : Mf.code = Ma.code := by rw [← hMf]; simp only [MachineState.code_setMem]
  have sk : ∀ o, o < 0x240 → o ≠ 0xe0 → o ≠ 0xa8 → o ≠ 0xd8 →
      Mf.getMem (V.sp + BitVec.ofNat 64 o) = Ma.getMem (V.sp + BitVec.ofNat 64 o) := fun o ho h1 h2 h3 => by
    rw [← hMf, getMem_sl_ne (FOT.ofNat_ne (by omega) (by decide) h3),
      getMem_sl_ne (FOT.ofNat_ne (by omega) (by decide) h2), getMem_sl_ne (FOT.ofNat_ne (by omega) (by decide) h1)]
  have se0 : Mf.getMem (V.sp + 224#64) =
      M.getMem (flP V.sp M false t j + 8#64) + BitVec.ofNat 64 (24 * nfm false t j) := by
    rw [← hMf]; simp (disch := decide) only [getMem_sl_ne, MachineState.getMem_setMem_eq]
  have sa8 : Mf.getMem (V.sp + 168#64) = BitVec.ofNat 64 (nfm false t j) := by
    rw [← hMf]; simp (disch := decide) only [getMem_sl_ne, MachineState.getMem_setMem_eq]
  have sd8 : Mf.getMem (V.sp + 216#64) = MachineState.getMem m1 (V.sp + 352#64) := by
    rw [← hMf]; simp only [MachineState.getMem_setMem_eq]
  have hWr : ∀ x, Frame.FW V.toEnt 0xa8 0xe8 x → V.sp.toNat + lay.lo ≤ x.toNat ∧ x.toNat < V.sp.toNat + lay.hi :=
    fun x hx => by
      unfold Frame.FW at hx; change V.sp.toNat + _ ≤ _ ∧ _ < V.sp.toNat + _ at hx
      exact ⟨by show V.sp.toNat + 0x20 ≤ _; omega, by show _ < V.sp.toNat + 0x1d8; omega⟩
  have hWl : ∀ x, Frame.FW V.toEnt 0xa8 0xe8 x → V.sp.toNat ≤ x.toNat := fun x hx => (hWr x hx).1.trans' (by omega)
  have hS0 : ∀ o, o < 0x160 → o ≠ 0xe0 → o ≠ 0xa8 → o ≠ 0xd8 → Mf.getMem (sl V.sp o) = M.getMem (sl V.sp o) :=
    fun o h1 h2 h3 h4 => (sk o (by omega) h2 h3 h4).trans (hK.1 o (by show o < 0x240; omega) (.inl h1))
  have hkk : ∀ b ∈ lv, ∀ a : Word, b.Mem a.toNat → Mf.getMem a = M.getMem a := fun b hb a hm =>
    (FOT.frame_bk hO hB1.heap.1 hfw hWl (X := [b]) (by simp [hb]) a ⟨b, by simp, hm⟩).trans (hK.2 b hb a hm)
  have e108 : Mf.getMem (sl V.sp 0x108) = M.getMem (sl V.sp 0x108) :=
    hS0 0x108 (by decide) (by decide) (by decide) (by decide)
  have etP : tP V.sp Mf t = tP V.sp M t := by simp only [tP, e108]
  have eP : Mf.getMem (tP V.sp M t + 32#64) = M.getMem (tP V.sp M t + 32#64) := hkk bP hbP _ hmP
  have eflP : flP V.sp Mf false t j = flP V.sp M false t j := by
    simp only [flP, etP, Bool.false_eq_true, ite_false]; rw [eP]
  have eF8 : Mf.getMem (flP V.sp M false t j + 8#64) = M.getMem (flP V.sp M false t j + 8#64) := hkk b8 hb8l _ hm8
  have hal := le_alignSize (24 * nfm false t j)
  have hhi := hD.hi
  refine k _ _ g' (⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize (24 * nfm false t j)⟩ :: lv) ⟨hj,
    hpos, [⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize (24 * nfm false t j)⟩], ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hs : ∀ p ∈ FOT.tlpSlots, Mf.getMem (sl V.sp p) = M.getMem (sl V.sp p) := by
      intro p hp
      simp only [FOT.tlpSlots, List.mem_cons, List.not_mem_nil, or_false] at hp
      exact hS0 p (by omega) (by omega) (by omega) (by omega)
    simpa only [List.nil_append] using FUF.tlp_move hT
      (fun B hB0 => Frame.base_keepW hCx (hBm B hB0) hfw hWr hcd (Tactic.rf_get_x2 ..) trivial) hs hkk
  · rw [Tactic.rf_get_x24, List.take_zero]
    have h1 := hhi; have h2 := hal; have h3 := hn64; have h4 := hpos
    simp only [nfm] at h1 h2 h3 h4
    simp only [BufW, GenF.Layouts.Form.byteSize]
    exact ⟨[⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize (24 * nfm false t j)⟩], [], by simp,
      by omega, by omega, .inr ⟨by omega, _, rfl, rfl, rfl⟩, rfl, fun k hk => absurd hk (by simp), by simp⟩
  · simp only [sl]; rw [sd8, Tactic.rf_get_x24]
  · rw [Tactic.rf_get_x19, eflP]; simp [fmP, eF8]
  · simp only [sl]; rw [se0, eflP]; simp only [fmP, eF8]
  · rw [Tactic.rf_get_x22]
  · rw [Tactic.rf_get_x8]; rfl
  · simp only [sl]; rw [sa8]
  all_goals try rw [etP, eP]
  all_goals rw [hS0 _ (by decide) (by decide) (by decide) (by decide)]
  all_goals first | exact hb0 | exact hb8 | exact h140 | exact h158 | exact h98 | exact ha0 | exact h78

end FUF

/-- **UF** (labels 288 to 320). -/
theorem gUF : GUF := fun _ _ _ hO _ _ _ hS k => FUF.segA hO (FUF.segB hO hS k)

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gUF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gUF

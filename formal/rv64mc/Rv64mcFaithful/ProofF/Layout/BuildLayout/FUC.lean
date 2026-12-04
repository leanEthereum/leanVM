/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.FUC

  **UC of `build_layout`** (`GUC`, labels 334 to 359): push's form `k < nf` read (its term count `nt`, never `0` by
  `counts_pos`), the clone's terms' buffer (`40 nt` bytes, `allocate_first_fit` into `sp + 0x160`, `halt` on `Err`,
  the part's stop), `used` raised, to push's term loop head `UT` at term `0`.

  ## Main results

  * in `FUC`: `x40`, `fEl_keep`, `fl_vec` (flush vector of table `t` in the tables' value), `fv_fm`, `fm_at` (form
    `k`'s header), `S684`, `segA`, `segB`
  * `gUC`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.FUF

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)
open Rv64mc.ProofF.Layout.Tables (sl getMem_sl_ne)
open Rv64mc.ProofF.Layout.Frame (KpO)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)
open FUF (x24 tlp_move)

namespace FUC

variable {V : Ent} {L : Link} {need : Nat}

/-- `(n << 5) + (n << 3)`, the code's `40 n`. -/
theorem x40 {n : Nat} (h : 40 * n < 2 ^ 64) :
    BitVec.ofNat 64 n <<< 5 + BitVec.ofNat 64 n <<< 3 = BitVec.ofNat 64 (40 * n) := by
  have e5 : BitVec.ofNat 64 n <<< 5 = BitVec.ofNat 64 (32 * n) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [e5, shl3 n (by omega), BitVec.ofNat_add_ofNat]
  congr 1; omega

/-- A `Form` element kept by its words and its blocks. -/
theorem fEl_keep : ∀ (M M' : MachineState) (p : Word) (x : Form) (eb : List Hole), FormAtH M p x eb →
    p.toNat + 24 < 2 ^ 64 → (∀ y : Word, p.toNat ≤ y.toNat → y.toNat < p.toNat + 24 → M'.getMem y = M.getMem y) →
    (∀ y, InBlocks eb y → M'.getMem y = M.getMem y) → FormAtH M' p x eb :=
  fun _ _ _ _ _ h hp hk hb => Multilinear.ExtendClaims.form_move h (Multilinear.ExtendClaims.WK.of_rk hk hp) hb

/-- **Table `t`'s flush vector** (`sd`: pull) in the tables' value: its header, its blocks in `bT`, its pointer word. -/
theorem fl_vec {sp : Word} {M : MachineState} {bT : List Hole} (hTl : Tl sp M bT) (sd : Bool) {t : Nat}
    (ht : t < 6) : ∃ a c, FormVecsAtH M a (fls sd t) c ∧ (∀ b ∈ c, b ∈ bT) ∧
      tP sp M t + BitVec.ofNat 64 (if sd then 0x38 else 0x20) = a + 8#64 := by
  obtain ⟨⟨cap, ptr, buf, ebs, -, hptr, -, hle, -, -, -, hel, hE, hbs⟩, -, -, -, -, -⟩ := hTl
  have hp108 : M.getMem (sl sp 0x108) = ptr := by
    rw [← hptr]; simp only [sl, GenF.Layouts.Vec.ptr, FOT.aofs]
  have h6 : tablesRust.length = 6 := by decide +kernel
  obtain ⟨-, -, b1, b2, -, ⟨c1, c2, hpu, hpl, hc12⟩, hb12⟩ := hE t (by rw [h6]; omega) (by rw [hel, h6]; omega)
  have hsub : ∀ b ∈ b2, b ∈ bT := fun b hb => by
    rw [hbs]; refine List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.getElem_mem (by rw [hel, h6]; omega), ?_⟩)
    rw [hb12]; exact List.mem_append_right _ hb
  have htab : Tables.tab t = tablesRust[t] := List.getD_eq_getElem _ _ (by rw [h6]; omega)
  cases sd
  · refine ⟨_, c1, by rw [fls, htab]; exact hpu, fun b hb => hsub b (by rw [hc12]; simp [hb]), ?_⟩
    simp only [tP, hp108, FOT.aofs, Bool.false_eq_true, ite_false, GenF.Layouts.Table.byteSize,
      GenF.Layouts.Table.flushes, GenF.Layouts.Flushes.push]
  · refine ⟨_, c2, by rw [fls, htab]; exact hpl, fun b hb => hsub b (by rw [hc12]; simp [hb]), ?_⟩
    simp only [tP, hp108, FOT.aofs, ite_true, GenF.Layouts.Table.byteSize, GenF.Layouts.Table.flushes,
      GenF.Layouts.Flushes.pull]

/-- **Form `k` of element `j` of a `Vec<Vec<Form>>`**: its terms' pointer and length words in a block of the vector,
its term count. -/
theorem fv_fm {env : EnvH} {top : Word} {M : MachineState} {g : LHeap} {lv : List Hole} (hW : WindowsH env top M)
    (hA : AllocAt env.alloc M g lv) {a : Word} {fss : List (List Form)} {bs : List Hole}
    (h : FormVecsAtH M a fss bs) (hbl : ∀ b ∈ bs, b ∈ lv) {j k : Nat} (hj : j < fss.length)
    (hk : k < fss[j].length) :
    (∀ o, o = 8 ∨ o = 16 → inWindow (M.getMem (M.getMem (a + 8#64) + BitVec.ofNat 64 (24 * j) + 8#64) +
        BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 o) 8 = true ∧
      (M.getMem (M.getMem (a + 8#64) + BitVec.ofNat 64 (24 * j) + 8#64) + BitVec.ofNat 64 (24 * k) +
        BitVec.ofNat 64 o).toNat % 8 = 0 ∧
      ∃ b ∈ bs, b ∈ lv ∧ b.Mem (M.getMem (M.getMem (a + 8#64) + BitVec.ofNat 64 (24 * j) + 8#64) +
        BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 o).toNat) ∧
    M.getMem (M.getMem (M.getMem (a + 8#64) + BitVec.ofNat 64 (24 * j) + 8#64) + BitVec.ofNat 64 (24 * k) + 16#64) =
      BitVec.ofNat 64 fss[j][k].terms.length ∧ 40 * fss[j][k].terms.length < 2 ^ 64 := by
  obtain ⟨cap, ptr, buf, ebs, -, hptr, -, -, -, -, -, hel, hE, hbs⟩ := h
  simp only [GenF.Layouts.Vec.ptr] at hptr
  rw [hptr]
  obtain ⟨cap3, ptr3, buf3, ebs3, -, hptr3, -, hle3, hc3, hpc3, hbuf3, hel3, hE3, hbs3⟩ := hE j hj (by omega)
  simp only [GenF.Layouts.Vec.ptr] at hptr3
  rw [hptr3]
  have hW3 : BufW 24 FormAtH M ptr3 cap3 fss[j] (buf3 ++ ebs3.flatten) :=
    ⟨buf3, ebs3, hle3, hc3, hpc3, hbuf3, hel3, hE3, rfl⟩
  have hsub : ∀ b ∈ buf3 ++ ebs3.flatten, b ∈ bs := fun b hb => by
    have hj2 : j < ebs.length := by omega
    rw [hbs]; refine List.mem_append_right _ (List.mem_flatten.2 ⟨ebs[j], List.getElem_mem hj2, ?_⟩)
    rw [hbs3]; exact hb
  obtain ⟨cap4, ptr4, -, -, -, -, hlen4, hle4, -, hpc4, -⟩ := hE3 k hk (by omega)
  simp only [GenF.Layouts.VecUsizeE.byteSize] at hpc4
  refine ⟨fun o ho => ?_, by simpa only [GenF.Layouts.Vec.len, GenF.Layouts.Form.terms, FOT.aofs, Nat.add_zero]
    using hlen4, by omega⟩
  obtain ⟨-, w, l, -, b, hb, hbl', hm⟩ := buf_acc hW hW3 hA (fun b hb => hbl b (hsub b hb)) (t := 24 * k + o)
    (by rcases ho with rfl | rfl <;> omega)
  rw [FOT.aofs]
  exact ⟨w, l (by rcases ho with rfl | rfl <;> omega), b, hsub b hb, hbl', hm⟩

/-- **Form `k` of table `t`'s flush `j`** (`sd`: pull) in the tables' value: its terms' pointer and length words in
blocks of `bT`, its term count. -/
theorem fm_at {env : EnvH} {top sp : Word} {M : MachineState} {g : LHeap} {lv bT : List Hole}
    (hW : WindowsH env top M) (hA : AllocAt env.alloc M g lv) (hbT : ∀ b ∈ bT, b ∈ lv) (hTl : Tl sp M bT)
    (sd : Bool) {t j k : Nat} (ht : t < 6) (hj : j < nfl sd t) (hk : k < nfm sd t j) :
    (∀ o, o = 8 ∨ o = 16 → inWindow (fmP M (flP sp M sd t j) k + BitVec.ofNat 64 o) 8 = true ∧
      (fmP M (flP sp M sd t j) k + BitVec.ofNat 64 o).toNat % 8 = 0 ∧
      ∃ b ∈ bT, b ∈ lv ∧ b.Mem (fmP M (flP sp M sd t j) k + BitVec.ofNat 64 o).toNat) ∧
    M.getMem (fmP M (flP sp M sd t j) k + 16#64) = BitVec.ofNat 64 (ntm sd t j k) ∧ 40 * ntm sd t j k < 2 ^ 64 := by
  obtain ⟨a, c, hv, hc, ea⟩ := fl_vec hTl sd ht
  have hj' : j < (fls sd t).length := hj
  have hk' : k < (fls sd t)[j].length := by
    have : nfm sd t j = (fls sd t)[j].length := by simp only [nfm, cds, List.getD_eq_getElem _ _ hj']
    omega
  obtain ⟨hA8, hlen, hb⟩ := fv_fm hW hA hv (fun b hb => hbT b (hc b hb)) hj' hk'
  have hn : ntm sd t j k = (fls sd t)[j][k].terms.length := by
    simp only [ntm, tms, cds, List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hk']
  simp only [fmP, flP]
  rw [ea, hn]
  exact ⟨fun o ho => by
    obtain ⟨w, l, b, hb', hbl, hm⟩ := hA8 o ho
    exact ⟨w, l, b, hc b hb', hbl, hm⟩, hlen, hb⟩

/-- Every form has fewer than `1000` terms. -/
theorem ntm_lt : ∀ sd t, t < 6 → ∀ j, j < nfl sd t → ∀ k, k < nfm sd t j → ntm sd t j k < 1000 := by
  decide +kernel

/-- **`TLp` with other registers** but the same `sp`. -/
theorem tlp_regs {D t cu cl cc : Nat} {u l c : List BusBlock} {Bt : List Hole} {r r' : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t cu cl cc u l c Bt r M g lv) (h2 : r' .x2 = V.sp) :
    TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t cu cl cc u l c Bt r' M g lv := by
  simpa only [List.append_nil] using tlp_move (N := []) h
    (fun B hB => by rw [List.append_nil]; exact { hB with hsp := h2 }) (fun _ _ => rfl) (fun _ _ _ _ => rfl)

/-- **Label 342** at form `k` of flush `j`: `UC`'s facts (the forms' buffer at `sp + 0xd8`), the term count `nt` in
`s4`, the terms' pointer in `s2`, `40 nt` in `s7`; the words read from the tables' value in blocks in use. -/
def S684 (V : Ent) (D t j k : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  j < nfl false t ∧ k < nfm false t j ∧ 0 < ntm false t j k ∧ 40 * ntm false t j k < 2 ^ 64 ∧ ∃ bF,
    TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t (vcap (·.flushes.push.length) (t + 1))
      (vcap (·.flushes.pull.length) t) (vcap (·.countColumns.length) t)
      ((blk V.rows t).1 ++ ((fls false t).take j).map (bb V.rows t)) (blk V.rows t).2.1 (blk V.rows t).2.2 bF r M g lv ∧
    BufW GenF.Layouts.Form.byteSize FormAtH M (M.getMem (sl V.sp 0xd8)) (nfm false t j) ((cds false t j).take k) bF ∧
    r .x19 = fmP M (flP V.sp M false t j) k ∧
    M.getMem (sl V.sp 0xe0) = fmP M (flP V.sp M false t j) (nfm false t j) ∧ r .x22 = BitVec.ofNat 64 k ∧
    r .x8 = BitVec.ofNat 64 (nfm false t j - k) ∧ M.getMem (sl V.sp 0xa8) = BitVec.ofNat 64 (nfm false t j) ∧
    M.getMem (sl V.sp 0xb0) = BitVec.ofNat 64 j ∧
    M.getMem (sl V.sp 0xb8) = BitVec.ofNat 64 ((blk V.rows t).1.length + j) ∧
    M.getMem (sl V.sp 0x140) = BitVec.ofNat 64 (blk V.rows t).2.1.length ∧
    M.getMem (sl V.sp 0x158) = BitVec.ofNat 64 (blk V.rows t).2.2.length ∧
    M.getMem (sl V.sp 0x98) = BitVec.ofNat 64 (nfl false t) ∧
    M.getMem (sl V.sp 0xa0) = M.getMem (tP V.sp M t + 0x20#64) ∧ M.getMem (sl V.sp 0x78) = BitVec.ofNat 64 t ∧
    r .x20 = BitVec.ofNat 64 (ntm false t j k) ∧ r .x18 = M.getMem (fmP M (flP V.sp M false t j) k + 8#64) ∧
    r .x23 = BitVec.ofNat 64 (40 * ntm false t j k) ∧ (∃ b ∈ lv, b.Mem (tP V.sp M t + 0x20#64).toNat) ∧
    (∃ b ∈ lv, b.Mem (flP V.sp M false t j + 8#64).toNat) ∧
    ∃ b ∈ lv, b.Mem (fmP M (flP V.sp M false t j) k + 8#64).toNat

set_option rv_sym.heap true in
/-- **Labels 334 to 341**: form `k`'s header read (`k < nf`, so 263 is not taken; its term count never `0`:
`counts_pos`, so 398 is not taken). -/
theorem segA (hO : Ok V L need) {D t j k : Nat} (kS : ∀ r M g lv, S684 V D t j k r M g lv → At V 684 r M) :
    From V (V.on UC D t j k) 668 := by
  intro r M g lv ⟨hj, hk, bF, hT, hFb, hd8, h19, he0, h22, h8, ha8, hb0, hb8, h140, h158, h98, ha0, h78⟩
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
  have hpos := ((counts_pos.1 t ht).2.2.2.1 j hj).2 k hk
  have hnf : (cds false t j).length < 1000 := FUF.nfm_lt false t ht j hj
  obtain ⟨⟨bP, -, hbPl, hmP⟩, hA8, -, -⟩ := FUF.fl_at hWs hB.heap.1 hbT hTl false ht hj
  simp only [Bool.false_eq_true, ite_false] at hmP hA8
  obtain ⟨-, -, b8, -, hb8l, hm8⟩ := hA8 8 (.inl rfl)
  obtain ⟨hF8, hnt, hn64⟩ := fm_at hWs hB.heap.1 hbT hTl false ht hj hk
  obtain ⟨w8, l8, c8, -, hc8l, hmc8⟩ := hF8 8 (.inl rfl)
  obtain ⟨w16, l16, -⟩ := hF8 16 (.inr rfl)
  simp only [sl] at he0
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h19 (And.intro h22 h8))
  rv_introT hR
  rv_symTH hp stop [684, 526, 796] with [hL]
  · rw [he0] at hc
    exact absurd (add_ofNat_inj (by omega) (by omega) hc) (by omega)
  · exact w16
  · exact absurd (ofNat_eq_zero (by omega) (hnt.symm.trans hc)) (by omega)
  · exact w8
  refine kS _ _ g lv ⟨hj, hk, hpos, hn64, bF, tlp_regs hT (Tactic.rf_get_x2 ..),
    (by rw [hd8]; exact hFb), Tactic.rf_get_x19 .., he0, Tactic.rf_get_x22 .., Tactic.rf_get_x8 .., ha8, hb0, hb8,
    h140, h158, h98, ha0, h78, ?_, ?_, ?_, ⟨bP, hbPl, hmP⟩, ⟨b8, hb8l, hm8⟩, ⟨c8, hc8l, hmc8⟩⟩
  · rw [Tactic.rf_get_x20, hnt]
  · rw [Tactic.rf_get_x18]
  · rw [Tactic.rf_get_x23, hnt, x40 hn64]

set_option rv_sym.heap true in
/-- **Labels 342 to 359**: the clone's terms' buffer (`40 nt` bytes, `allocate_first_fit` into `sp + 0x160`, `halt`
on `Err`, the part's stop), `used` raised, its pointer at `sp + 0xe8`, to `UT` at term `0`. -/
theorem segB (hO : Ok V L need) {D t j k : Nat} (hS : Stops V (D + cC false t j k))
    (kU : From V (V.on UT (D + cC false t j k) t j k 0) 746) :
    ∀ r M g lv, S684 V D t j k r M g lv → At V 684 r M := by
  intro r M g lv ⟨hj, hk, hpos, hn64, bF, hT, hFb, h19, he0, h22, h8, ha8, hb0, hb8, h140, h158, h98, ha0, h78, h20,
    h18, h23, ⟨bP, hbP, hmP⟩, ⟨b8, hb8l, hm8⟩, ⟨c8, hc8l, hmc8⟩⟩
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
  have hsz : (BitVec.ofNat 64 (40 * ntm false t j k)).toNat = 40 * ntm false t j k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hcC : cC false t j k = alignSize (40 * ntm false t j k) := by
    simp only [cC, bufCost, GenF.Layouts.VecUsizeE.byteSize, Nat.pos_iff_ne_zero.1 hpos, ite_false]
  rw [hcC] at hS kU
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h19 (And.intro h20 (And.intro h18 (And.intro h22 (And.intro h8 h23)))))
  rv_introT hR
  rv_symTH hp stop [746] with [hL, hAl] using [ha, hH]
  · exact hB.static
  · rw [hsz]; have := ntm_lt false t ht j hj k hk; simp only [show (8#64 : Word).toNat = 8 from rfl]; omega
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
  have eP : Mf.getMem (tP V.sp M t + 32#64) = M.getMem (tP V.sp M t + 32#64) := hkk bP hbP _ hmP
  have eflP : flP V.sp Mf false t j = flP V.sp M false t j := by
    simp only [flP, etP, Bool.false_eq_true, ite_false]; rw [eP]
  have eF8 : Mf.getMem (flP V.sp M false t j + 8#64) = M.getMem (flP V.sp M false t j + 8#64) := hkk b8 hb8l _ hm8
  have efm : fmP Mf (flP V.sp Mf false t j) = fmP M (flP V.sp M false t j) := by
    funext i; simp only [fmP]; rw [eflP, eF8]
  have eT8 : Mf.getMem (fmP M (flP V.sp M false t j) k + 8#64) = M.getMem (fmP M (flP V.sp M false t j) k + 8#64) :=
    hkk c8 hc8l _ hmc8
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ bF), b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hal := le_alignSize (40 * ntm false t j k)
  have hhi := hD.hi
  refine kU _ _ g' (⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize (40 * ntm false t j k)⟩ :: lv)
    ⟨hj, hk, hpos, bF, [⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize (40 * ntm false t j k)⟩], ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    exact ⟨[⟨(MachineState.getMem m1 (V.sp + 352#64)).toNat, alignSize (40 * ntm false t j k)⟩], [], by simp,
      by omega, by omega, .inr ⟨by omega, _, rfl, rfl, rfl⟩, rfl, fun k hk => absurd hk (by simp), by simp⟩
  · rw [Tactic.rf_get_x24]; simp only [sl]; rw [se8]
  · rw [Tactic.rf_get_x18, efm]; simp [tmP, eT8]
  · rw [Tactic.rf_get_x9]; rfl
  · rw [Tactic.rf_get_x23]; rfl
  · rw [Tactic.rf_get_x20]
  · rw [Tactic.rf_get_x19, efm]
  · rw [efm, hS0 0xe0 (by decide) (by decide)]; exact he0
  · rw [Tactic.rf_get_x22]
  · rw [Tactic.rf_get_x8]
  all_goals try rw [etP, eP]
  all_goals rw [hS0 _ (by decide) (by decide)]
  all_goals first | exact ha8 | exact hb0 | exact hb8 | exact h140 | exact h158 | exact h98 | exact ha0 | exact h78

end FUC

/-- **UC** (labels 334 to 359). -/
theorem gUC : GUC := fun _ _ _ hO _ _ _ _ _ hS k => FUC.segA hO (FUC.segB hO hS k)

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gUC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gUC

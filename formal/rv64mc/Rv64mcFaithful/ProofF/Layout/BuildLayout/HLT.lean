/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.HLT

  **LT of `build_layout`, its end** (`GLT`, labels 418 to 441, 557 to 582, 742 to 749): after the last form flush
  `j`'s block stored in pull; then pull's next flush, or the count columns' fields and count's `reserve`, to the
  count loop head `CC` at column `0`; and `gLT`, the segments of `GLT` composed.

  ## Main results

  * in `HLT`: `tlp_pushL` (`TLp` with one more pull block), `capL`, `lk_post`, `S1114`, `lk_regs`, `lk_LF`,
    `lk_1114`, `segK` (labels 418 to 441), `cc_facts`, `S1146`, `segL` (573 to 582), `segC` (557 to 572, 742 to
    749), `tail` (the segments from label 516 at any lower charge)
  * `gLT`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.HLT0
import Rv64mcFaithful.ProofF.Layout.BuildLayout.HUT

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)
open Rv64mc.ProofF.Layout.Tables (sl getMem_sl_ne tab)
open Rv64mc.ProofF.Auto (AllocAtS AffNew AffErr)
open FUF (x24 tlp_move)
open FUC (x40 tlp_regs)
open GUT (addc dec1)
open HLT0 (S836)
open HUT (x48 op_at bufW_pushX take_bb heap_slot tlp_up from_up)

namespace HLT

variable {V : Ent} {L : Link} {need : Nat}

/-- **`TLp` with one more pull block**: words written only in pull's buffer past its blocks, the new block at its
length owning `TLp`'s extra blocks `Bt`, which move into pull's; the frame's slots and the tables' value's blocks
kept. -/
theorem tlp_pushL (hO : Ok V L need) {D t cu cl cc : Nat} {u l c : List BusBlock} {Bt : List Hole}
    {r r' : Reg → Word} {M M' : MachineState} {g : LHeap} {lv : List Hole}
    (h : TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t cu cl cc u l c Bt r M g lv) (hlt : l.length < cl)
    (hf : FrameW (fun a => (M.getMem (sl V.sp 0x138)).toNat + 48 * l.length ≤ a.toNat ∧
      a.toNat < (M.getMem (sl V.sp 0x138)).toNat + 48 * l.length + 48) M M')
    (hc : M'.code = M.code) (h2 : r' .x2 = V.sp) {x : BusBlock}
    (hnew : Multilinear.ExtendClaims.BK M M' Bt →
      BusBlockAtH M' (M.getMem (sl V.sp 0x138) + BitVec.ofNat 64 (48 * l.length)) x Bt) :
    TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t cu cl cc u (l ++ [x]) c [] r' M' g lv ∧
      (∀ o, o < 0x240 → M'.getMem (sl V.sp o) = M.getMem (sl V.sp o)) ∧
      ∀ o, o + 8 ≤ 48 → M'.getMem (tP V.sp M' t + BitVec.ofNat 64 (24 + o)) =
        M.getMem (tP V.sp M t + BitVec.ofNat 64 (24 + o)) := by
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB0, hF, hT⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := h
  obtain ⟨u118, u58, u88, hU, v130, hU6, v148, hU8⟩ := hVs
  obtain ⟨buf, ebs, hle, hc64, hw, hbuf, hl, he, hbl⟩ := id hU6
  have hbo := FReserve.bufH_old hbuf (by decide : 0 < 48)
  have hc0' : cl ≠ 0 := by omega
  simp only [Alloc.Hyps.oldBlocks, hc0', ite_false] at hbo
  subst hbo
  set P := M.getMem (sl V.sp 0x138) with eP
  set cb : Hole := ⟨P.toNat, alignSize (GenF.Layouts.BusBlock.byteSize * cl)⟩ with ecb
  set E := ebs.flatten with eE
  have hbl' : bl = cb :: E := by rw [hbl]; rfl
  subst hbl'
  have hA := hB0.heap.1
  have hnd0 := hB0.heap.2.1.nodup_iff.1 (canon_nodup hB0.heap.1.1.2.2.1)
  have hnd : (bh ++ (bT ++ bu ++ cb :: E ++ bc ++ Bt)).Nodup := (List.nodup_append.1 hnd0).1
  have hpm : (bh ++ (bT ++ bu ++ cb :: E ++ bc ++ Bt)).Perm (cb :: (bh ++ bT ++ bu ++ E ++ bc ++ Bt)) :=
    List.perm_iff_count.2 fun a => by simp only [List.count_append, List.count_cons]; omega
  have hcn := (List.nodup_cons.1 (hpm.nodup_iff.1 hnd)).1
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ cb :: E ++ bc ++ Bt), b ∈ lv := fun b hb =>
    hB0.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hcl : cb ∈ lv := hin cb (by simp)
  have hal := le_alignSize (GenF.Layouts.BusBlock.byteSize * cl)
  have hfc : FrameW (fun a => cb.Mem a.toNat) M M' := hf.mono fun a ha => by
    simp only [ecb, Hole.Mem, Hole.stop, GenF.Layouts.BusBlock.byteSize] at ha hal ⊢
    have := Nat.mul_le_mul_left 48 (show l.length + 1 ≤ cl by omega)
    omega
  have bk : ∀ X : List Hole, (∀ b ∈ X, b ∈ bh ++ bT ++ bu ++ E ++ bc ++ Bt) →
      Multilinear.ExtendClaims.BK M M' X := fun X hX y ⟨b, hb, hm⟩ => by
    have hbl : b ∈ lv := hin b (by have := hX b hb; simp only [List.mem_append, List.mem_cons] at this ⊢; tauto)
    have hne : b ≠ cb := fun e => hcn (e ▸ hX b hb)
    exact hfc.getMem (fun hy => store_out hA hcl hbl hne hy hm rfl)
  have hk' : ∀ p, p < 0x240 → M'.getMem (sl V.sp p) = M.getMem (sl V.sp p) := fun p hp =>
    slot_keepB hO.fx.ctx hA hcl hfc hp
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hF
  obtain ⟨bH, hbH, hbHm⟩ := FCH.hts_words hT
  have hP : M'.getMem (sl V.sp 0x138) = P := hk' _ (by decide)
  have tk : ∀ k, k ≤ cl → (P + BitVec.ofNat 64 (48 * k)).toNat = P.toNat + 48 * k := fun k hk => by
    rw [toNat_add_ofNat]; simp only [GenF.Layouts.BusBlock.byteSize] at hw
    have := Nat.mul_le_mul_left 48 hk; omega
  have hU' : BufW GenF.Layouts.BusBlock.byteSize BusBlockAtH M' P cl (l ++ [x]) (cb :: E ++ Bt) := by
    refine bufW_pushX hU6 (by decide) hlt (fun k hk eb' hsub hel => bbEl_keep _ _ _ _ _ hel ?_ ?_ ?_)
      (hnew (bk Bt fun b hb => by simp [hb]))
    · rw [tk k (by omega)]; simp only [GenF.Layouts.BusBlock.byteSize] at hw ⊢
      have := Nat.mul_le_mul_left 48 (show k + 1 ≤ cl by omega); omega
    · intro y h1 h2
      rw [tk k (by omega)] at h1 h2
      refine hf y fun h3 => ?_
      have := Nat.mul_le_mul_left 48 (show k + 1 ≤ l.length by omega)
      omega
    · exact bk eb' fun b hb => by simp [hsub b hb]
  have hpm2 : (bh ++ (bT ++ bu ++ cb :: E ++ bc ++ Bt)).Perm (bh ++ (bT ++ bu ++ (cb :: E ++ Bt) ++ bc ++ [])) :=
    List.perm_iff_count.2 fun a => by simp only [List.count_append, List.count_cons, List.count_nil]; omega
  refine ⟨⟨ht, bh, bT, bu, cb :: E ++ Bt, bc, ⟨Frame.base_perm (Frame.base_storeB hO.fx.ctx hB0 (by simp) hfc hc
      h2 trivial) hpm2,
    ⟨g1, g2, (hk' _ (by decide)).trans g3, (hk' _ (by decide)).trans g4, (hk' _ (by decide)).trans g5,
      (hk' _ (by decide)).trans g6, (hk' _ (by decide)).trans g7⟩, ?_⟩,
    tl_keep hTl (fun q hq => hk' q (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega))
      (bk bT fun b hb => by simp [hb]),
    ⟨(hk' _ (by decide)).trans u118, (hk' _ (by decide)).trans u58,
      (by rw [hk' _ (by decide), hk' _ (by decide)]; exact u88),
      by rw [hk' _ (by decide)]; exact bufW_keep bbEl_keep hU (bk bu fun b hb => by simp [hb]),
      (hk' _ (by decide)).trans v130, by rw [hP]; exact hU', (hk' _ (by decide)).trans v148,
      by rw [hk' _ (by decide)]; exact bufW_keep bbEl_keep hU8 (bk bc fun b hb => by simp [hb])⟩,
    (hk' _ (by decide)).trans hf0, (hk' _ (by decide)).trans hc0, (hk' _ (by decide)).trans hc8, ?_⟩, hk', ?_⟩
  · unfold Hts
    rw [hk' 0x68 (by decide)]
    exact FCH.bufU_keep hT fun i hi => bk bh (fun b hb => by simp [hb]) _
      ⟨bH, hbH, hbHm i (by simp [hts, g2, tableLogFloorsRust] at hi; omega)⟩
  · rw [hk' 0xd0 (by decide), tP, hk' 0x108 (by decide)]
    exact hd0
  · intro o ho
    have hWs : WindowsH V.env V.top M := hO.pre.2.after hB0.code
    obtain ⟨⟨cap, ptr, buf, ebs, -, hptr, hlen, hle, hc64, hpc, hbuf, hel, hE, hbs⟩, -, -, -, -, -⟩ := hTl
    have hp108 : M.getMem (sl V.sp 0x108) = ptr := by
      rw [← hptr]; simp only [sl, GenF.Layouts.Vec.ptr, FOT.aofs]
    have h6 : tablesRust.length = 6 := by decide +kernel
    have hW1 : BufW 80 TableAtH M ptr cap tablesRust bT := ⟨buf, ebs, hle, hc64, hpc, hbuf, hel, hE, hbs⟩
    rw [h6] at hle
    obtain ⟨-, -, -, -, b, hb, -, hm⟩ := buf_acc hWs hW1 hA (fun b hb => hin b (by simp [hb]))
      (t := 80 * t + (24 + o)) (by omega)
    have e : tP V.sp M t + BitVec.ofNat 64 (24 + o) = ptr + BitVec.ofNat 64 (80 * t + (24 + o)) := by
      simp only [tP, hp108, FOT.aofs]
    rw [show tP V.sp M' t = tP V.sp M t by simp only [tP, hk' 0x108 (by decide)], e]
    exact bk bT (fun b hb => by simp [hb]) _ ⟨b, hb, hm⟩

/-- Pull's capacity for table `t` holds its flush `j`'s block. -/
theorem capL {rows : List Word} (hr : rows.length = 6) {t j : Nat} (ht : t < 6) (hj : j < nfl true t) :
    (blk rows t).2.1.length + j < vcap (·.flushes.pull.length) (t + 1) := by
  have h1 := (blk_length rows hr t).2.1
  have h2 := vcap_ge (·.flushes.pull.length) (t + 1)
  rw [take_succ_tab ht, List.map_append, List.sum_append] at h2
  simp only [nfl, fls, ite_true] at hj
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h2
  unfold lenL at h1
  omega

/-- **Flush `j`'s block stored** (labels 424 to 439): from label 418's facts, pull holding flush `j`'s block (the
clone's forms' buffer moved into pull's blocks), the slots and the tables' value's pull flushes' pointer kept. -/
theorem lk_post (hO : Ok V L need) {D t j : Nat} {r r' : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (h : S836 V D t j r M g lv) (h2 : r' .x2 = V.sp) :
    ∀ A, A = M.getMem (sl V.sp 0x90) + (M.getMem (sl V.sp 0xb0) <<< 5 + M.getMem (sl V.sp 0xb0) <<< 4) →
    ∀ M3, M3 = ((M.setMem A (M.getMem (sl V.sp 0xa0))).setMem (A + 8#64) (r .x15)).setMem (A + 16#64)
      (M.getMem (sl V.sp 0xa0)) →
    ∀ M4, M4 = M3.setMem (A + 24#64) (M3.getMem (sl V.sp 0xc8)) →
    ∀ M6, M6 = (M4.setMem (A + 32#64) (M4.getMem (sl V.sp 0xc0))).setMem (A + 40#64)
      (M.getMem (M.getMem (sl V.sp 0xd0) + 72#64)) →
    TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t (vcap (·.flushes.push.length) (t + 1))
      (vcap (·.flushes.pull.length) (t + 1)) (vcap (·.countColumns.length) t) (blk V.rows (t + 1)).1
      ((blk V.rows t).2.1 ++ ((fls true t).take (j + 1)).map (bb V.rows t)) (blk V.rows t).2.2 [] r' M6 g lv ∧
    (∀ o, o < 0x240 → M6.getMem (sl V.sp o) = M.getMem (sl V.sp o)) ∧
    M6.getMem (sl V.sp 0x98) = M6.getMem (tP V.sp M6 t + 0x38#64) := by
  intro A eA M3 e3 M4 e4 M6 e6
  obtain ⟨hj, bF, hT, hFb, hd8, ha8, hb0, hb8, h128, hB8, h90, h158, h98, ha0, h78⟩ := h
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := id hT
  obtain ⟨-, -, -, -, -, hU, -⟩ := hVs
  have hA := hB.heap.1
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ bF), b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hbl : ∀ b ∈ bl, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hbT : ∀ b ∈ bT, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hl6 : V.rows.length = 6 := hF.2.1
  have hcap := capL hl6 ht hj
  set len := (blk V.rows t).2.1.length + j with elen
  have hlu : ((blk V.rows t).2.1 ++ ((fls true t).take j).map (bb V.rows t)).length = len := by
    simp only [List.length_append, List.length_map, List.length_take, elen]; rw [Nat.min_eq_left hj.le]
  set P := M.getMem (sl V.sp 0x138) with eP
  obtain ⟨-, -, -, -, hw, -⟩ := id hU
  simp only [GenF.Layouts.BusBlock.byteSize] at hw
  have h48 : 48 * len < 2 ^ 64 := by have := Nat.mul_le_mul_left 48 hcap.le; omega
  have eA' : A = P + BitVec.ofNat 64 (48 * len) := by rw [eA, h90, hb8, x48 h48]
  have tA : ∀ o, o ≤ 40 → (A + BitVec.ofNat 64 o).toNat = P.toNat + 48 * len + o := fun o ho => by
    have := Nat.mul_le_mul_left 48 (show len + 1 ≤ vcap (·.flushes.pull.length) (t + 1) by omega)
    rw [eA', addc _ _ _ (48 * len + o) rfl, toNat_add_ofNat (by omega)]; omega
  have tA0 : A.toNat = P.toNat + 48 * len := by have := tA 0 (by omega); rwa [BitVec.add_zero] at this
  have mA : ∀ o, o ≤ 40 → P.toNat + 48 * len ≤ (A + BitVec.ofNat 64 o).toNat ∧
      (A + BitVec.ofNat 64 o).toNat < P.toNat + 48 * len + 48 := fun o ho => by rw [tA o ho]; omega
  have nA : ∀ a b, a ≤ 40 → b ≤ 40 → a ≠ b → A + BitVec.ofNat 64 a ≠ A + BitVec.ofNat 64 b :=
    fun a b ha hb hab e => by have h1 := tA a ha; rw [e, tA b hb] at h1; omega
  have nA0 : ∀ b, b ≤ 40 → b ≠ 0 → A + BitVec.ofNat 64 b ≠ A := fun b hb hb0 e => by
    have h1 := tA b hb; rw [e, tA0] at h1; omega
  -- every written word is in pull's buffer's block, so no slot
  obtain ⟨buf, ebs, -, -, -, hbuf, -, -, hbs⟩ := id hU
  have hbo := FReserve.bufH_old hbuf (by decide : 0 < 48)
  have hcu0 : vcap (·.flushes.pull.length) (t + 1) ≠ 0 := by omega
  simp only [Alloc.Hyps.oldBlocks, hcu0, ite_false] at hbo
  subst hbo
  have hcbl := hbl (⟨P.toNat, alignSize (GenF.Layouts.BusBlock.byteSize * vcap (·.flushes.pull.length) (t + 1))⟩ :
    Hole) (by rw [hbs]; simp)
  have hal := le_alignSize (GenF.Layouts.BusBlock.byteSize * vcap (·.flushes.pull.length) (t + 1))
  have sA : ∀ o, o ≤ 40 → ∀ s, s < 0x240 → A + BitVec.ofNat 64 o ≠ sl V.sp s := fun o ho s hs =>
    heap_slot hO hA hcbl (by
      have := Nat.mul_le_mul_left 48 (show len + 1 ≤ vcap (·.flushes.pull.length) (t + 1) by omega)
      simp only [Hole.Mem, Hole.stop, GenF.Layouts.BusBlock.byteSize] at hal ⊢; rw [tA o ho]; omega) hs
  have sA0 : ∀ s, s < 0x240 → A ≠ sl V.sp s := fun s hs => by
    have := sA 0 (by omega) s hs; rwa [BitVec.add_zero] at this
  have hf6 : FrameW (fun a => P.toNat + 48 * len ≤ a.toNat ∧ a.toNat < P.toNat + 48 * len + 48) M M6 := by
    subst e6 e4 e3
    exact ((((((FrameW.refl _ M).setMem (by rw [tA0]; omega)).setMem (mA 8 (by omega))).setMem
      (mA 16 (by omega))).setMem (mA 24 (by omega))).setMem (mA 32 (by omega))).setMem (mA 40 (by omega))
  have hc6 : M6.code = M.code := by subst e6 e4 e3; simp only [MachineState.code_setMem]
  -- the new block
  have hnew : Multilinear.ExtendClaims.BK M M6 bF → BusBlockAtH M6 A (bb V.rows t (cds true t j)) bF := by
    intro hbk
    have hts6 : (hts V.rows).length = 6 := by simp [hts, hl6, tableLogFloorsRust]
    obtain ⟨ebh, hUh, -⟩ := bufW_get hH (k := t) (by rw [List.length_take, hts6]; omega)
    have hlog : (hts V.rows).getD t 0 < 2 ^ 64 := by
      have := hUh.1; rwa [List.getElem_take, ← List.getD_eq_getElem _ 0] at this
    obtain ⟨-, -, hop, wop⟩ := op_at hWs hA hbT hTl ht
    have hF6 := bufW_keep FUC.fEl_keep hFb hbk
    obtain ⟨fb, febs, fle, fc, fw, fbuf, fl, fe, fbs⟩ := hF6
    refine ⟨hlog, BitVec.isLt _, hop, ?_, ?_, ?_, (cds true t j).length, r .x15, fb, febs, ?_, ?_, ?_, fle, fc, fw,
      fbuf, fl, fe, fbs⟩
    · show M6.getMem (A + 24#64) = _
      rw [e6, MachineState.getMem_setMem_ne (nA 24 40 (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (nA 24 32 (by omega) (by omega) (by omega)), e4,
        MachineState.getMem_setMem_eq, e3, MachineState.getMem_setMem_ne (sA 16 (by omega) _ (by decide)).symm,
        MachineState.getMem_setMem_ne (sA 8 (by omega) _ (by decide)).symm,
        MachineState.getMem_setMem_ne (sA0 _ (by decide)).symm, hc8]
      rfl
    · show M6.getMem (A + 32#64) = _
      rw [e6, MachineState.getMem_setMem_ne (nA 32 40 (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_eq, e4, MachineState.getMem_setMem_ne (sA 24 (by omega) _ (by decide)).symm,
        e3, MachineState.getMem_setMem_ne (sA 16 (by omega) _ (by decide)).symm,
        MachineState.getMem_setMem_ne (sA 8 (by omega) _ (by decide)).symm,
        MachineState.getMem_setMem_ne (sA0 _ (by decide)).symm, hc0]
      exact BitVec.eq_of_toNat_eq (by simp [bb])
    · show M6.getMem (A + 40#64) = _
      rw [e6, MachineState.getMem_setMem_eq, hd0]
      exact wop
    · show M6.getMem (A + 0#64 + 0#64) = _
      rw [BitVec.add_zero, BitVec.add_zero, e6,
        MachineState.getMem_setMem_ne (nA0 40 (by omega) (by omega)).symm,
        MachineState.getMem_setMem_ne (nA0 32 (by omega) (by omega)).symm, e4,
        MachineState.getMem_setMem_ne (nA0 24 (by omega) (by omega)).symm, e3,
        MachineState.getMem_setMem_ne (nA0 16 (by omega) (by omega)).symm,
        MachineState.getMem_setMem_ne (nA0 8 (by omega) (by omega)).symm, MachineState.getMem_setMem_eq, ha8]
    · show M6.getMem (A + 0#64 + 8#64) = _
      rw [BitVec.add_zero, e6, MachineState.getMem_setMem_ne (nA 8 40 (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (nA 8 32 (by omega) (by omega) (by omega)), e4,
        MachineState.getMem_setMem_ne (nA 8 24 (by omega) (by omega) (by omega)), e3,
        MachineState.getMem_setMem_ne (nA 8 16 (by omega) (by omega) (by omega)), MachineState.getMem_setMem_eq]
    · show M6.getMem (A + 0#64 + 16#64) = _
      rw [BitVec.add_zero, e6, MachineState.getMem_setMem_ne (nA 16 40 (by omega) (by omega) (by omega)),
        MachineState.getMem_setMem_ne (nA 16 32 (by omega) (by omega) (by omega)), e4,
        MachineState.getMem_setMem_ne (nA 16 24 (by omega) (by omega) (by omega)), e3,
        MachineState.getMem_setMem_eq, ha8]
      rfl
  obtain ⟨hT6, hk6, htp6⟩ := tlp_pushL hO hT (by rw [hlu]; omega) (by rw [hlu]; exact hf6) hc6 h2
    (x := bb V.rows t (cds true t j)) (fun hbk => by rw [hlu, ← eA']; exact hnew hbk)
  rw [List.append_assoc, take_bb V.rows hj] at hT6
  refine ⟨hT6, hk6, ?_⟩
  have h32 := htp6 32 (by decide)
  rw [hk6 0x98 (by decide), ha0]
  exact h32.symm

/-- **Label 557** after pull's last flush of table `t`: push and pull complete for the first `t + 1` tables (push's
length at `sp + 0x128` and `0xb8`, pull's in `a4`), count as at `LF`, `t` at `sp + 0x78`, `s4`, `s5` as at `OT`. -/
def S1114 (V : Ent) (D t : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t (vcap (·.flushes.push.length) (t + 1))
      (vcap (·.flushes.pull.length) (t + 1)) (vcap (·.countColumns.length) t) (blk V.rows (t + 1)).1
      (blk V.rows (t + 1)).2.1 (blk V.rows t).2.2 [] r M g lv ∧
    M.getMem (sl V.sp 0x128) = BitVec.ofNat 64 (blk V.rows (t + 1)).1.length ∧
    M.getMem (sl V.sp 0xb8) = BitVec.ofNat 64 (blk V.rows (t + 1)).1.length ∧
    r .x14 = BitVec.ofNat 64 (blk V.rows (t + 1)).2.1.length ∧
    M.getMem (sl V.sp 0x158) = BitVec.ofNat 64 (blk V.rows t).2.2.length ∧
    M.getMem (sl V.sp 0x78) = BitVec.ofNat 64 t ∧ r .x20 = 0xa0002008#64 ∧ r .x21 = 0xa0002010#64

/-- The registers' and the flush count's facts at labels 418 and 441. -/
theorem lk_regs {D t j : Nat} {r : Reg → Word} {M : MachineState} {g : LHeap} {lv : List Hole}
    (h : S836 V D t j r M g lv) :
    M.getMem (sl V.sp 0xa8) + 1#64 = BitVec.ofNat 64 (j + 1) ∧
    M.getMem (sl V.sp 0xb0) + 1#64 = BitVec.ofNat 64 ((blk V.rows t).2.1.length + (j + 1)) ∧
    M.getMem (sl V.sp 0x80) = BitVec.ofNat 64 (fls true t).length ∧
    M.getMem (sl V.sp 0xf8) = 0xa0002008#64 ∧ M.getMem (sl V.sp 0xf0) = 0xa0002010#64 ∧
    (fls true t).length < 2 ^ 64 := by
  obtain ⟨hj, bF, ⟨ht, bh, bT, bu, bl, bc, -, hTl, -, hf0, -⟩, -, -, -, hb0, hb8, -, -, -, -, h98, -⟩ := h
  refine ⟨by rw [hb0, BitVec.ofNat_add_ofNat], by rw [hb8, BitVec.ofNat_add_ofNat, Nat.add_assoc], h98,
    hTl.2.2.2.2.2, hf0, ?_⟩
  have := FUF.nfm_lt
  have hn : (fls true t).length < 1000 := by interval_cases t <;> decide +kernel
  omega

/-- `lk_post` at the next flush: `LF` at `j + 1`. -/
theorem lk_LF (hO : Ok V L need) {D t j : Nat} {r r' : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (h : S836 V D t j r M g lv) (hj1 : j + 1 < (fls true t).length) (h2 : r' .x2 = V.sp)
    (e14 : r' .x14 = M.getMem (sl V.sp 0xb0) + 1#64) (e13 : r' .x13 = M.getMem (sl V.sp 0xa8) + 1#64)
    (e8 : r' .x8 = M.getMem (sl V.sp 0x80))
    (e20 : r' .x20 = M.getMem (sl V.sp 0xf8)) (e21 : r' .x21 = M.getMem (sl V.sp 0xf0)) :
    ∀ A, A = M.getMem (sl V.sp 0x90) + (M.getMem (sl V.sp 0xb0) <<< 5 + M.getMem (sl V.sp 0xb0) <<< 4) →
    ∀ M3, M3 = ((M.setMem A (M.getMem (sl V.sp 0xa0))).setMem (A + 8#64) (r .x15)).setMem (A + 16#64)
      (M.getMem (sl V.sp 0xa0)) →
    ∀ M4, M4 = M3.setMem (A + 24#64) (M3.getMem (sl V.sp 0xc8)) →
    ∀ M6, M6 = (M4.setMem (A + 32#64) (M4.getMem (sl V.sp 0xc0))).setMem (A + 40#64)
      (M.getMem (M.getMem (sl V.sp 0xd0) + 72#64)) →
    V.on LF D t (j + 1) r' M6 g lv := by
  intro A eA M3 e3 M4 e4 M6 e6
  obtain ⟨hT, hk6, h98⟩ := lk_post hO h h2 A eA M3 e3 M4 e4 M6 e6
  obtain ⟨r13, r14, r80, rf8, rf0, -⟩ := lk_regs h
  obtain ⟨-, -, -, -, -, -, -, -, h128, hB8, h90, h158, h80, -, h78⟩ := h
  exact ⟨hj1, hT, (hk6 _ (by decide)).trans h128, (hk6 _ (by decide)).trans hB8,
    by rw [hk6 _ (by decide), hk6 _ (by decide)]; exact h90, e14.trans r14, (hk6 _ (by decide)).trans h158,
    e13.trans r13, e8.trans r80, (hk6 _ (by decide)).trans h80, h98, (hk6 _ (by decide)).trans h78,
    e20.trans rf8, e21.trans rf0⟩

/-- `lk_post` past pull's flushes: label 557's facts. -/
theorem lk_1114 (hO : Ok V L need) {D t j : Nat} {r r' : Reg → Word} {M : MachineState} {g : LHeap}
    {lv : List Hole} (h : S836 V D t j r M g lv) (hj1 : j + 1 = (fls true t).length) (h2 : r' .x2 = V.sp)
    (e14 : r' .x14 = M.getMem (sl V.sp 0xb0) + 1#64)
    (e20 : r' .x20 = M.getMem (sl V.sp 0xf8)) (e21 : r' .x21 = M.getMem (sl V.sp 0xf0)) :
    ∀ A, A = M.getMem (sl V.sp 0x90) + (M.getMem (sl V.sp 0xb0) <<< 5 + M.getMem (sl V.sp 0xb0) <<< 4) →
    ∀ M3, M3 = ((M.setMem A (M.getMem (sl V.sp 0xa0))).setMem (A + 8#64) (r .x15)).setMem (A + 16#64)
      (M.getMem (sl V.sp 0xa0)) →
    ∀ M4, M4 = M3.setMem (A + 24#64) (M3.getMem (sl V.sp 0xc8)) →
    ∀ M6, M6 = (M4.setMem (A + 32#64) (M4.getMem (sl V.sp 0xc0))).setMem (A + 40#64)
      (M.getMem (M.getMem (sl V.sp 0xd0) + 72#64)) →
    S1114 V D t r' M6 g lv := by
  intro A eA M3 e3 M4 e4 M6 e6
  obtain ⟨hT, hk6, -⟩ := lk_post hO h h2 A eA M3 e3 M4 e4 M6 e6
  obtain ⟨-, r14, -, rf8, rf0, -⟩ := lk_regs h
  obtain ⟨-, -, -, -, -, -, -, -, h128, hB8, -, h158, -, -, h78⟩ := h
  have ht := hT.1
  have hl6 : V.rows.length = 6 := hT.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1.2.1.2.1
  have eb : (blk V.rows t).2.1 ++ ((fls true t).take (j + 1)).map (bb V.rows t) = (blk V.rows (t + 1)).2.1 := by
    rw [hj1, List.take_length, (GCommon.blk_succ V.rows hl6 ht).2.1]
  have el : (blk V.rows t).2.1.length + (j + 1) = (blk V.rows (t + 1)).2.1.length := by
    rw [← eb, List.length_append, List.length_map, List.length_take, hj1, Nat.min_self]
  rw [eb] at hT
  rw [el] at r14
  exact ⟨hT, (hk6 _ (by decide)).trans h128, (hk6 _ (by decide)).trans hB8, e14.trans r14,
    (hk6 _ (by decide)).trans h158, (hk6 _ (by decide)).trans h78, e20.trans rf8, e21.trans rf0⟩

set_option maxHeartbeats 350000 in
set_option rv_sym.heap true in
/-- **Labels 418 to 441**: flush `j`'s block (`nf`, the forms' buffer, `nf`, the height, the rows, the opcode)
stored at pull's length, to `LF` at `j + 1` or past pull's flushes (label 557). -/
theorem segK (hO : Ok V L need) {D t j : Nat}
    (kU : j + 1 < (fls true t).length → From V (V.on LF D t (j + 1)) 884)
    (kR : j + 1 = (fls true t).length → ∀ r M g lv, S1114 V D t r M g lv → At V 1114 r M) :
    ∀ r M g lv, S836 V D t j r M g lv → At V 836 r M := by
  intro r M g lv hK
  obtain ⟨hj, bF, hT, hFb, hd8, ha8, hb0, hb8, h128, hB8, h90, h158, h98, ha0, h78⟩ := id hK
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := id hT
  obtain ⟨-, -, -, -, -, hU, -⟩ := hVs
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hA := hB.heap.1
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hin : ∀ b ∈ bh ++ (bT ++ bu ++ bl ++ bc ++ bF), b ∈ lv := fun b hb =>
    hB.heap.2.1.symm.subset (List.mem_append_left _ hb)
  have hbl : ∀ b ∈ bl, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hbT : ∀ b ∈ bT, b ∈ lv := fun b hb => hin b (by simp [hb])
  have hl6 : V.rows.length = 6 := hF.2.1
  have hcap := capL hl6 ht hj
  obtain ⟨-, -, -, -, hw, -⟩ := id hU
  simp only [GenF.Layouts.BusBlock.byteSize] at hw
  have h48 : 48 * ((blk V.rows t).2.1.length + j) < 2 ^ 64 := by have := Nat.mul_le_mul_left 48 hcap.le; omega
  have eA : M.getMem (V.sp + 144#64) + (M.getMem (V.sp + 176#64) <<< 5 + M.getMem (V.sp + 176#64) <<< 4) =
      M.getMem (sl V.sp 0x138) + BitVec.ofNat 64 (48 * ((blk V.rows t).2.1.length + j)) := by
    simp only [sl] at h90 hb8; rw [h90, hb8, x48 h48]
  have hacc : ∀ o, o ≤ 40 → o % 8 = 0 →
      inWindow (M.getMem (sl V.sp 0x138) + BitVec.ofNat 64 (48 * ((blk V.rows t).2.1.length + j))
        + BitVec.ofNat 64 o) 8 = true ∧
      (M.getMem (sl V.sp 0x138) + BitVec.ofNat 64 (48 * ((blk V.rows t).2.1.length + j))
        + BitVec.ofNat 64 o).toNat % 8 = 0 := fun o ho ho8 => by
    have := Nat.mul_le_mul_left 48 (show (blk V.rows t).2.1.length + j + 1 ≤ vcap (·.flushes.pull.length) (t + 1) by
      omega)
    obtain ⟨-, w, l, -, -⟩ := buf_acc hWs hU hA hbl (t := 48 * ((blk V.rows t).2.1.length + j) + o) (by
      simp only [GenF.Layouts.BusBlock.byteSize]; omega)
    rw [addc _ _ _ _ rfl]
    exact ⟨w, l (by omega)⟩
  have hacc0 := hacc 0 (by omega) rfl
  rw [BitVec.add_zero] at hacc0
  obtain ⟨wo, lo, -, -⟩ := op_at hWs hA hbT hTl ht
  simp only [sl] at hd0
  unfold At Frame.At
  have hR := And.intro h2 hd8
  rv_introT hR
  rv_symTH hp stop [884, 1114] with [hL]
  rv_symTH hp stop [884, 1114] with [hL]
  all_goals try first
    | (side_head inWindow => rw [hd0]; exact wo)
    | (side_head inWindow => rw [eA]; exact hacc0.1)
    | (side_head noCodeAt => rw [eA]; exact hWs.noCodeAt hacc0.1 (by decide))
    | (side_head inWindow => rw [eA]; exact (hacc _ (by decide) (by decide)).1)
    | (side_head noCodeAt =>
        rw [eA]; exact (hWs.after (by simp only [MachineState.code_setMem])).noCodeAt (hacc _ (by decide) (by decide)).1
          (by decide))
  all_goals try (rw [hd0]; done)
  all_goals obtain ⟨r13, -, r80, -, -, hn⟩ := lk_regs hK
  all_goals simp only [sl] at r13 r80
  all_goals rw [r13, r80] at hc
  · have hc' := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn] at hc'
    exact kR hc' _ _ g lv (lk_1114 hO hK hc' (Tactic.rf_get_x2 ..) (Tactic.rf_get_x14 ..) (Tactic.rf_get_x20 ..)
      (Tactic.rf_get_x21 ..) _ rfl _ rfl _ rfl _ rfl)
  · have hj1 : j + 1 < (fls true t).length := by
      refine Nat.lt_of_le_of_ne hj fun e => hc ?_
      rw [e]
    exact kU hj1 _ _ g lv (lk_LF hO hK hj1 (Tactic.rf_get_x2 ..) (Tactic.rf_get_x14 ..) (Tactic.rf_get_x13 ..)
      (Tactic.rf_get_x8 ..) (Tactic.rf_get_x20 ..) (Tactic.rf_get_x21 ..) _ rfl _ rfl _ rfl _ rfl)

/-- The count columns the code reads: `COUNT_COLUMNS` at each table's opcode is its count columns, never empty. -/
theorem cc_facts : ∀ t, t < 6 → countColumnsRust.getD (tab t).opcode [] = (tab t).countColumns ∧
    0 < (tab t).countColumns.length ∧ (tab t).countColumns.length < 1000 := by
  decide +kernel

/-- **Label 573** after count's room is made: push and pull complete for table `t` (pull's length also at
`sp + 0x140` and in `s7`), count's capacity reserved for the table, its length in `s9`; the count columns' words
at `s1` (`s8` of them), `t` at `sp + 0x78`, `s4`, `s5` as at `OT`. -/
def S1146 (V : Ent) (D t : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows D t (vcap (·.flushes.push.length) (t + 1))
      (vcap (·.flushes.pull.length) (t + 1)) (vcap (·.countColumns.length) (t + 1)) (blk V.rows (t + 1)).1
      (blk V.rows (t + 1)).2.1 (blk V.rows t).2.2 [] r M g lv ∧
    M.getMem (sl V.sp 0x128) = BitVec.ofNat 64 (blk V.rows (t + 1)).1.length ∧
    M.getMem (sl V.sp 0xb8) = BitVec.ofNat 64 (blk V.rows (t + 1)).1.length ∧
    M.getMem (sl V.sp 0x140) = BitVec.ofNat 64 (blk V.rows (t + 1)).2.1.length ∧
    r .x23 = BitVec.ofNat 64 (blk V.rows (t + 1)).2.1.length ∧ r .x25 = BitVec.ofNat 64 (blk V.rows t).2.2.length ∧
    r .x24 = BitVec.ofNat 64 (ncc t) ∧
    (∃ ws, (0xa00010c0#64 + BitVec.ofNat 64 (16 * (tab t).opcode), r .x9) ∈ V.env.data ∧
      DataWords V.env (r .x9) ws ∧ ws.map BitVec.toNat = (tab t).countColumns) ∧
    M.getMem (sl V.sp 0x78) = BitVec.ofNat 64 t ∧ r .x20 = 0xa0002008#64 ∧ r .x21 = 0xa0002010#64

set_option rv_sym.heap true in
/-- **Labels 573 to 582**: count's next block's `coordinates` field, `t + 1` into its slot, to `CC` at column
`0`. -/
theorem segL (hO : Ok V L need) {D t : Nat} (k : From V (V.on CC D t 0) 1212) :
    ∀ r M g lv, S1146 V D t r M g lv → At V 1146 r M := by
  intro r M g lv ⟨hT, h128, hb8, h140, h23, h25, h24, ⟨ws, hE, hDW, hws⟩, h78, h20, h21⟩
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have ht := hT.1
  obtain ⟨-, bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hTl, ⟨-, -, -, -, -, -, -, hU8⟩, -⟩ := id hT
  have h2 := hB.hsp
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  obtain ⟨-, -, hle, -, hw, -⟩ := id hU8
  simp only [GenF.Layouts.BusBlock.byteSize] at hw
  have h48 : 48 * (blk V.rows t).2.2.length < 2 ^ 64 := by
    have := Nat.mul_le_mul_left 48 hle; omega
  obtain ⟨-, hpos, -⟩ := cc_facts t ht
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h23 (And.intro h25 (And.intro h24 (And.intro h20 h21))))
  rv_introT hR
  rv_symTH hp stop [1212] with [hL]
  refine k _ _ g lv ⟨hpos, ?_, ?_, ?_, ?_, Tactic.rf_get_x23 .., ?_, ?_, ?_,
    ⟨r .x9, hE, by rw [Tactic.rf_get_x9, Nat.mul_zero, BitVec.add_zero], fun i hi => ?_⟩, ?_,
    Tactic.rf_get_x20 .., Tactic.rf_get_x21 ..⟩
  · simpa only [List.take_zero, List.map_nil, List.append_nil] using FOT.tlp_store hO hT (o := 0x78) (by decide)
      (by decide) (by decide) (M.getMem (V.sp + 120#64) + 1#64) (Tactic.rf_get_x2 ..)
  · simp (disch := decide) only [sl, getMem_sl_ne]; simpa only [sl] using h128
  · simp (disch := decide) only [sl, getMem_sl_ne]; simpa only [sl] using hb8
  · simp (disch := decide) only [sl, getMem_sl_ne]; simpa only [sl] using h140
  · rw [Tactic.rf_get_x25]; rfl
  · simp (disch := decide) only [sl, getMem_sl_ne, Tactic.rf_get_x8]
    rw [x48 h48, Nat.add_zero]
    exact addc _ _ _ _ rfl
  · rw [Tactic.rf_get_x24, Nat.sub_zero]
  · rw [Nat.zero_add] at hi ⊢
    have hi' : i < ws.length := by have := congrArg List.length hws; simp only [List.length_map] at this; omega
    rw [Tactic.rf_get_x9]
    have hm : i < (ws.map BitVec.toNat).length := by simpa using hi'
    have e : (ws.map BitVec.toNat)[i] = (tab t).countColumns[i] := by simp only [hws]
    have hw : BitVec.ofNat 64 ((tab t).countColumns.getD i 0) = ws[i] := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, List.getD_eq_getElem _ _ hi, ← e, List.getElem_map]
      exact Nat.mod_eq_of_lt ws[i].isLt
    rw [hw]; exact hDW i hi'
  · rw [MachineState.getMem_setMem_eq]; simp only [sl] at h78; rw [h78, BitVec.ofNat_add_ofNat]

set_option maxHeartbeats 240000 in
set_option rv_sym.heap true in
/-- **Labels 557 to 572, 742 to 749**: the count columns' fields read (the opcode below `6`, so 1410 is not taken),
count's room for the table's columns checked, `reserve` where it is short, to label 573. -/
theorem segC (hO : Ok V L need) {D t : Nat}
    (hS : Stops V (D + rsvC 48 (vcap (·.countColumns.length) t) (lenC t) (ncc t)))
    (k : ∀ r M g lv, S1146 V (D + rsvC 48 (vcap (·.countColumns.length) t) (lenC t) (ncc t)) t r M g lv →
      At V 1146 r M) :
    ∀ r M g lv, S1114 V D t r M g lv → At V 1114 r M := by
  intro r M g lv hK
  obtain ⟨hT, h128, hb8, h14, h158, h78, h20, h21⟩ := id hK
  obtain ⟨ht, bh, bT, bu, bl, bc, ⟨hB, hF, hH⟩, hTl, hVs, hf0, hc0, hc8, hd0⟩ := id hT
  obtain ⟨u118, u58, u88, hU, v130, hU6, v148, hU8⟩ := id hVs
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfr := hO.fr
  have h2 := hB.hsp
  have hA := hB.heap.1
  have hWs : WindowsH V.env V.top M := hO.pre.2.after hB.code
  have hbT : ∀ b ∈ bT, b ∈ lv := fun b hb => hB.heap.2.1.symm.subset (List.mem_append_left _ (by simp [hb]))
  have hl6 : V.rows.length = 6 := hF.2.1
  obtain ⟨-, -, hlC⟩ := blk_length V.rows hl6 t
  obtain ⟨wo, lo, -, hop⟩ := op_at hWs hA hbT hTl ht
  have ho6 := ((tab_facts.1 t ht).1)
  obtain ⟨p, ws, hd0', hd8', hDW, hws⟩ := countCols_data hO.fx ho6
  obtain ⟨ecc, hpos, hlt⟩ := cc_facts t ht
  have hn64 : ncc t < 1000 := hlt
  have hwl : ws.length = ncc t := by
    have := congrArg List.length hws; simp only [List.length_map] at this; rw [this, ecc]
  have hcl : lenC t ≤ vcap (·.countColumns.length) t := vcap_ge _ t
  obtain ⟨-, -, -, hc64, -⟩ := id hU8
  simp only [sl] at hd0 h158 v148 h14
  have eD : L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + M.getMem (M.getMem (V.sp + 208#64) + 72#64) <<< 4 =
      L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + BitVec.ofNat 64 (16 * (tab t).opcode) := by
    rw [hd0, hop, shl4 _ (by omega)]
  have eD8 : L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + M.getMem (M.getMem (V.sp + 208#64) + 72#64) <<< 4 + 8#64 =
      L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + BitVec.ofNat 64 (16 * (tab t).opcode + 8) := by
    rw [eD]; exact addc _ _ _ _ rfl
  have hst1 := (FOT.tlp_store (r' := fun _ => V.sp) hO hT (o := 0x140) (by decide) (by decide) (by decide)
    (BitVec.ofNat 64 (blk V.rows (t + 1)).2.1.length) rfl).2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    |>.1.1.static
  have dl0 : (M.setMem (V.sp + 320#64) (BitVec.ofNat 64 (blk V.rows (t + 1)).2.1.length)).getMem
      (L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + M.getMem (M.getMem (V.sp + 208#64) + 72#64) <<< 4) = p := by
    rw [eD]; exact V.env.static_data _ hst1 _ hd0'
  have dl8 : (M.setMem (V.sp + 320#64) (BitVec.ofNat 64 (blk V.rows (t + 1)).2.1.length)).getMem
      (L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + M.getMem (M.getMem (V.sp + 208#64) + 72#64) <<< 4 + 8#64) =
      BitVec.ofNat 64 (ncc t) := by
    rw [eD8, ← hwl]; exact V.env.static_data _ hst1 _ hd8'
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h14 (And.intro h20 h21))
  rv_introT hR
  rv_symTH hp stop [1146, 1495, 2820] with [hL]
  all_goals try first
    | (rw [hd0]; exact wo)
    | (rw [eD8]; exact (hWs.data_ok _ hd8').1) | (rw [eD8]; exact (hWs.data_ok _ hd8').2)
    | (rw [eD]; exact (hWs.data_ok _ hd0').1) | (rw [eD]; exact (hWs.data_ok _ hd0').2)
  · rw [hd0, hop] at hc; simp only [BitVec.le_def, BitVec.toNat_ofNat] at hc; omega
  · -- the reserve
    rw [dl8, v148, h158] at hc
    have hroom : ¬ ncc t ≤ vcap (·.countColumns.length) t - (blk V.rows t).2.2.length := by
      rw [hlC] at hc ⊢; have := (FOT.room_lt hcl hc64 (by omega)).1 hc; omega
    have hTc := FOT.tlp_store hO hT (o := 0x140) (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (blk V.rows (t + 1)).2.1.length) h2
    obtain ⟨-, bh', bT', bu', bl', bc', ⟨hBc, hFc, hHc⟩, hTlc, hVsc, hf0c, hc0c, hc8c, hd0c⟩ := hTc
    obtain ⟨u118c, u58c, u88c, hUc, v130c, hU6c, v148c, hU8c⟩ := hVsc
    obtain ⟨buf, ebs, -, -, -, hbuf, -, -, hbc⟩ := id hU8c
    have hold := FReserve.bufH_old hbuf (by decide : 0 < 48)
    have hnd0 := hBc.heap.2.1.nodup_iff.1 (canon_nodup hBc.heap.1.1.2.2.1)
    have hpb : (bh' ++ (bT' ++ bu' ++ bl' ++ bc' ++ [])).Perm (bc' ++ (bh' ++ bT' ++ bu' ++ bl')) :=
      List.perm_iff_count.2 fun a => by simp only [List.count_append, List.count_nil]; omega
    have hbcN : bc'.Nodup := (List.nodup_append.1 (hpb.nodup_iff.1 (List.nodup_append.1 hnd0).1)).1
    obtain ⟨nR, hRC, hnR⟩ := hO.callees.reserve
    rw [← hlC] at hS k
    refine FReserve.reserve_call (El := BusBlockAtH) (sz := 48) (Bo := bh' ++ (bT' ++ bu' ++ bl' ++ ebs.flatten))
      hO.fx.ctx hRC (by show 0x240 + nR ≤ need; omega)
      (fun _ _ _ _ _ _ h hw hb => Multilinear.ExtendClaims.busBlock_move h hw hb)
      (by decide) (by decide) hroom (by omega) (by decide) hS
      (Frame.base_perm { hBc with hsp := Tactic.rf_get_x2 .. } (List.perm_iff_count.2 fun a => by
        rw [hbc, hold]; simp only [List.count_append, List.count_nil, GenF.Layouts.BusBlock.byteSize]; omega)) hU8c
      (fun b hb => by
        rw [hbc, hold] at hb
        rcases List.mem_append.1 hb with h | h
        · exact .inr h
        · exact .inl (by simp [h]))
      hbcN (pc := 1495) (by body_at) (callee_site hL.doReserveAndHandleGlobal hL.s20 (Tactic.rf_get_x1 ..))
      (o := 0x148) (by decide) (by decide) (by decide) v148c rfl (Tactic.rf_get_x10 ..)
      ((Tactic.rf_get_x11 ..).trans h158) ((Tactic.rf_get_x12 ..).trans dl8) (Tactic.rf_get_x13 ..) ?_
    intro r' M' g' lv' q hB' hc' hq' ⟨E', hE', hbsE, hV'⟩ habi hK
    clear hWs
    unfold Frame.At
    have hR' := And.intro habi.1 (And.intro (habi.2.2.1.trans (Tactic.rf_get_x9 ..)) (And.intro
      (habi.2.2.2.2.2.1.trans (Tactic.rf_get_x20 ..)) (And.intro (habi.2.2.2.2.2.2.1.trans (Tactic.rf_get_x21 ..))
      (And.intro (habi.2.2.2.2.2.2.2.2.1.trans (Tactic.rf_get_x23 ..))
        (habi.2.2.2.2.2.2.2.2.2.1.trans (Tactic.rf_get_x24 ..))))))
    have eE : E' = ebs.flatten := List.append_cancel_left (hbsE.symm.trans (hbc.trans (by rw [hold])))
    subst eE
    rv_introT hR'
    rv_symTH hp stop [1146] with [hL]
    have hK1 : ∀ o', o' < 0x148 ∨ 0x158 ≤ o' ∧ o' < 0x240 →
        M'.getMem (V.sp + BitVec.ofNat 64 o') = _ := fun o' h => hK.1 o' (by show o' < 0x240; omega) (by omega)
    have bkM : ∀ X : List Hole, (∀ b ∈ X, b ∈ bh' ++ (bT' ++ bu' ++ bl' ++ ebs.flatten)) →
        Multilinear.ExtendClaims.BK _ M' X := fun X hX y ⟨b, hb, hm⟩ => hK.2 b (hX b hb) y hm
    obtain ⟨bH, hbH, hbHm⟩ := FCH.hts_words hHc
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hFc
    simp only [sl, tP] at u88c hd0c
    have e1 : vcap (·.countColumns.length) (t + 1) =
        rsvCap (vcap (·.countColumns.length) t) (blk V.rows t).2.2.length (ncc t) := by
      rw [vcap_succ _ ht, hlC]; rfl
    have hT' : TLp V.env V.sp V.R0 V.m0 V.live V.τ V.rows
        (D + rsvC 48 (vcap (·.countColumns.length) t) (blk V.rows t).2.2.length (ncc t)) t
        (vcap (·.flushes.push.length) (t + 1)) (vcap (·.flushes.pull.length) (t + 1))
        (vcap (·.countColumns.length) (t + 1)) (blk V.rows (t + 1)).1 (blk V.rows (t + 1)).2.1 (blk V.rows t).2.2 []
        r' M' g' lv' := by
      refine ⟨ht, bh', bT', bu', bl', ⟨q.toNat, alignSize (48 * rsvCap (vcap (·.countColumns.length) t)
        (blk V.rows t).2.2.length (ncc t))⟩ :: ebs.flatten, ⟨Frame.base_perm hB'
        (List.perm_iff_count.2 fun a => by
          simp only [List.count_append, List.count_cons, List.count_nil]; omega), ⟨g1, g2, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩,
        tl_keep hTlc ?_ (bkM bT' fun b hb => by simp [hb]), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
      all_goals try simp (disch := decide) only [sl, tP, hK1, g3, g4, g5, g6, g7, hf0c, hc0c, hc8c, u118c, u58c,
        v130c, hc', hq', e1]
      · unfold Hts
        rw [show M'.getMem (sl V.sp 0x68) = _ from hK1 0x68 (by decide)]
        exact FCH.bufU_keep hHc fun i hi => bkM bh' (fun b hb => by simp [hb]) _
          ⟨bH, hbH, hbHm i (by simp [hts, g2, tableLogFloorsRust] at hi; omega)⟩
      · intro o ho
        exact hK1 o (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; omega)
      · exact u88c
      · exact bufW_keep bbEl_keep hUc (bkM bu' fun b hb => by simp [hb])
      · exact bufW_keep bbEl_keep hU6c (bkM bl' fun b hb => by simp [hb])
      · exact hV'
      · exact hd0c
    apply k _ _ g' lv'
    refine ⟨tlp_regs hT' (Tactic.rf_get_x2 ..), ?_, ?_, ?_, Tactic.rf_get_x23 .., ?_, (Tactic.rf_get_x24 ..).trans dl8,
      ⟨ws, by rw [Tactic.rf_get_x9, dl0, ← hO.fx.hCCa]; exact hd0', by rw [Tactic.rf_get_x9, dl0]; exact hDW,
        hws.trans ecc⟩, ?_, Tactic.rf_get_x20 .., Tactic.rf_get_x21 ..⟩
    · rw [sl, hK1 _ (by decide)]; simp (disch := decide) only [sl, getMem_sl_ne]; simpa only [sl] using h128
    · rw [sl, hK1 _ (by decide)]; simp (disch := decide) only [sl, getMem_sl_ne]; simpa only [sl] using hb8
    · rw [sl, hK1 _ (by decide)]; exact MachineState.getMem_setMem_eq ..
    · rw [Tactic.rf_get_x25, hK1 _ (by decide)]; simp (disch := decide) only [sl, getMem_sl_ne]; exact h158
    · rw [sl, hK1 _ (by decide)]; simp (disch := decide) only [sl, getMem_sl_ne]; simpa only [sl] using h78
  · -- the room
    rw [dl8, v148, h158, hlC] at hc
    have hroom : ncc t ≤ vcap (·.countColumns.length) t - lenC t :=
      Nat.not_lt.1 fun h => absurd hc (by rw [← BitVec.not_lt, not_not]; exact (FOT.room_lt hcl hc64 (by omega)).2 h)
    obtain ⟨e1, e2⟩ := FOT.rsv_room hroom
    have hcc : vcap (·.countColumns.length) (t + 1) = vcap (·.countColumns.length) t := by
      rw [vcap_succ _ ht]; exact e1
    apply k _ _ g lv
    rw [e2 48, Nat.add_zero]
    unfold S1146
    rw [hcc]
    refine ⟨FOT.tlp_store hO hT (o := 0x140) (by decide) (by decide) (by decide) _ (Tactic.rf_get_x2 ..), ?_, ?_,
      ?_, Tactic.rf_get_x23 .., (Tactic.rf_get_x25 ..).trans h158, (Tactic.rf_get_x24 ..).trans dl8,
      ⟨ws, by rw [Tactic.rf_get_x9, dl0, ← hO.fx.hCCa]; exact hd0', by rw [Tactic.rf_get_x9, dl0]; exact hDW,
        hws.trans ecc⟩, ?_, Tactic.rf_get_x20 .., Tactic.rf_get_x21 ..⟩
    all_goals simp (disch := decide) only [sl, getMem_sl_ne, MachineState.getMem_setMem_eq]
    all_goals simp only [sl] at h128 hb8 h78
    all_goals first | exact h128 | exact hb8 | exact h78

/-- **The term loop's tail** at a charge `D ≤ D'` (labels 516 to 527, 476 to 488, 418 to 441, 557 to 582, 742 to
749): from label 516 to the continuations at `D'`. -/
theorem tail (hO : Ok V L need) {D D' t j k q : Nat} (hD : D ≤ D') (hS : Stops V (D' + cB true t j))
    (kU : q + 1 < ntm true t j k → From V (V.on LT D' t j k (q + 1)) 1056)
    (kC : q + 1 = ntm true t j k → k + 1 < nfm true t j → From V (V.on LC D' t j (k + 1)) 978)
    (kN : q + 1 = ntm true t j k → k + 1 = nfm true t j → NextL V (D' + cB true t j) t j) :
    ∀ r M g lv, HLT0.S1032 V D t j k q r M g lv → At V 1032 r M := by
  refine HLT0.segT hO (fun h => from_up (fun r M g lv ⟨a, b, c, bF, bQ, hT, e⟩ =>
    ⟨a, b, c, bF, bQ, tlp_up hT hD, e⟩) (kU h)) (fun h => ?_)
  rw [h]
  refine HLT0.segF hO (fun h' => from_up (fun r M g lv ⟨a, b, bF, hT, e⟩ => ⟨a, b, bF, tlp_up hT hD, e⟩)
    (kC h h')) (fun h' => segK hO (fun h'' => from_up (fun r M g lv ⟨a, hT, e⟩ => ⟨a, tlp_up hT (by omega), e⟩)
    ((kN h h').1 h'')) (fun h'' => ?_))
  have ecB : cB true t j = rsvC 48 (vcap (·.countColumns.length) t) (lenC t) (ncc t) := by
    simp only [cB, h'', ite_true]
  rw [ecB] at hS kN
  exact segC hO (Frame.stops_mono hS (by omega)) (segL hO (from_up (fun r M g lv ⟨a, hT, e⟩ =>
    ⟨a, tlp_up hT (by omega), e⟩) ((kN h h').2 h'')))

end HLT

/-- **LT** (labels 528 to 552, 515 to 527, 476 to 488, 418 to 441, 557 to 582, 742 to 749). -/
theorem gLT : GLT := fun _ _ _ hO _ _ _ _ _ _ hS kU kC kN =>
  HLT0.segA hO (HLT0.segM hO (Frame.stops_mono hS (by omega)) (HLT.tail hO le_rfl hS kU kC kN))
    (HLT.tail hO (Nat.le_add_right _ _) hS kU kC kN)

end Rv64mc.ProofF.Layout.BuildLayout

/-- info: 'Rv64mc.ProofF.Layout.BuildLayout.gLT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Layout.BuildLayout.gLT

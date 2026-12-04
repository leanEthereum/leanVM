/-
  Rv64mcFaithful.ProofF.Layout.BuildLayout.BIx

  **The index list's push** (labels 934 to 942 and 928, shared by `GFP` and `GFS`): column `c` with a block of its
  own appended to the index list at `sp + 0x1c0` within its capacity, to `FP` at column `c + 1` (`segPush`); and
  `Post1` carried through the list's `reserve` (`post1_rsv`).

  ## Main results

  * `sb_succ`, `sb_succ_not`, `sb_len_le`, `uel_blocks`, `uel_move`, `live_keep`, `post1_rsv`, `post1_regs`
  * in `BIx`: `S934`, `segPush`
-/

import Rv64mcFaithful.ProofF.Layout.BuildLayout.BMem
import Rv64mcFaithful.ProofF.Layout.BuildLayout.BFree
import Rv64mcFaithful.ProofF.Layout.BuildLayout.FReserve
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Layout.BuildLayout

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Protocol.Verifier Rv64mc.Model
open Rv64mc.ProofF.Layout.Tables (HeapAt sl getMem_sl_ne)
open Rv64mc.GenF.Verifier.Layout.BuildLayout (Link tmpl)

/-- A column with a block of its own is appended to the stacked blocks. -/
theorem sb_succ {c : Nat} (h : ownCol c = true) : stackedBlocksRust (c + 1) = stackedBlocksRust c ++ [c] := by
  unfold stackedBlocksRust
  rw [List.range_succ, List.filter_append]
  simp only [ownCol] at h
  simp [h]

/-- A column without a block of its own is skipped. -/
theorem sb_succ_not {c : Nat} (h : ¬ ownCol c = true) : stackedBlocksRust (c + 1) = stackedBlocksRust c := by
  unfold stackedBlocksRust
  rw [List.range_succ, List.filter_append]
  simp only [ownCol] at h
  simp [h]

theorem sb_len_le (c : Nat) : (stackedBlocksRust c).length ≤ c :=
  (List.length_filter_le _ _).trans (List.length_range ▸ le_refl _)

/-- **A buffer of `usize`s owns its block only.** -/
theorem uel_blocks {M : MachineState} {ptr : Word} {c : Nat} {xs : List Nat} {bs : List Hole}
    (h : BufW 8 UEl M ptr c xs bs) : bs = Alloc.Hyps.oldBlocks c ptr.toNat 8 := by
  obtain ⟨buf, ebs, -, -, -, hbuf, hl, he, rfl⟩ := h
  have : ebs.flatten = [] := List.flatten_eq_nil_iff.2 fun l hl' => by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
    exact (he k (hl ▸ hk) hk).2.2
  rw [this, List.append_nil]
  exact FReserve.bufH_old hbuf (by decide)

/-- A `usize` moved by a word copy. -/
theorem uel_move : ∀ (M M' : MachineState) (p p' : Word) (x : Nat) (eb : List Hole), UEl M p x eb →
    Multilinear.ExtendClaims.WK M M' p p' 8 → (∀ y, Rv64mc.ProofF.Layout.InBlocks eb y → M'.getMem y = M.getMem y) →
    UEl M' p' x eb := fun _ _ _ _ _ _ h hw _ => ⟨h.1, by
  have := hw 0 (by decide) (by decide)
  simp only [BitVec.add_zero] at this
  exact this.trans h.2.1, h.2.2⟩

/-- **The caller's blocks are kept** between two frame states. -/
theorem live_keep {V : Frame.Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg} (hC : Frame.Ctx lay V need fd)
    {D D' : Nat} {B B' : List Hole} {r r' : Reg → Word} {M M' : MachineState} {g g' : LHeap} {lv lv' : List Hole}
    (hB : Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D B r M g lv)
    (hB' : Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D' B' r' M' g' lv') {c : Hole} (hc : c ∈ V.live)
    {y : Word} (hy : c.Mem y.toNat) : M'.getMem y = M.getMem y := by
  have hfr := hC.fr
  have hcl : c ∈ lv := hB.heap.2.1.symm.subset (List.mem_append_right _ hc)
  have hb := Frame.blk_heap hC hB.heap.1 hcl
  have hy' := hy
  simp only [Hole.Mem, Hole.stop] at hy'
  have hn : ¬ StepW V.env V.live (V.sp + BitVec.ofNat 64 lay.fs) y := fun hw => by
    rcases Frame.stepW_img hC hw with h | h | ⟨-, -, h⟩
    · omega
    · omega
    · exact h c hc hy
  rw [hB'.frame y hn, hB.frame y hn]

/-- **`Post1` through a call that swaps its extra blocks `Bt` for `Bt'`**: the base after the call over the same
other blocks `Bo`, `Post0`'s slots outside the call's `[o, o + n)` and the words of `Bo` kept. -/
theorem post1_rsv {V : Frame.Ent} {need : Nat} {fd : Lfundef (Op Reg) Reg} (hC : Frame.Ctx lay V need fd)
    {rows : List Word} {D D' : Nat} {Bt Bt' Bo : List Hole} {r r' : Reg → Word} {M M' : MachineState}
    {g g' : LHeap} {lv lv' : List Hole} (hP : Post1 V.env V.sp V.R0 V.m0 V.live V.τ rows D Bt r M g lv)
    (hB : Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D (Bo ++ Bt) r M g lv)
    (hB' : Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D' (Bo ++ Bt') r' M' g' lv')
    {o n : Nat} (hK : Frame.KpO lay V Bo o n M M') (ho : ∀ o' ∈ p0slots, o' < o ∨ o + n ≤ o')
    (h20 : r' .x20 = r .x20) (h21 : r' .x21 = r .x21) (h22 : r' .x22 = r .x22) :
    ∃ g'', Post1 V.env V.sp V.R0 V.m0 V.live V.τ rows D' Bt' r' M' g'' lv' := by
  obtain ⟨bK, hP0, hKb, e22, e20⟩ := hP
  obtain ⟨hdj, hin⟩ := post0_blocks hP0
  have hkeep : ∀ c ∈ lv, c ∉ Bt → ∀ y : Word, c.Mem y.toNat → M'.getMem y = M.getMem y := fun c hc hn y hy => by
    have := hB.heap.2.1.subset hc
    simp only [List.mem_append] at this
    rcases this with (h | h) | h
    · exact hK.2 c h y hy
    · exact absurd h hn
    · exact live_keep hC hB hB' h hy
  have hbK : ∀ c ∈ bK, c ∉ Bt := fun c hc =>
    not_mem_of_disj hdj (fun c hc => (hin c (List.mem_append_left _ hc)).2) hc
  obtain ⟨g'', hP1⟩ := post0_gen (Bt' := bK ++ Bt') (r' := r') (M' := M') (D' := D') (lv' := lv') hP0
    (fun X _ hX => ⟨g', by
      have hp : (X ++ bK).Perm Bo := by
        have := hX.heap.2.1.symm.trans hB.heap.2.1
        rw [← List.append_assoc, List.append_assoc (X ++ bK)] at this
        exact (List.perm_append_right_iff _).1 ((List.perm_append_right_iff _).1 (by simpa using this))
      simpa using Frame.base_perm hB' (hp.symm.append_right Bt')⟩)
    (fun o' ho' => hK.1 o' (by
      simp only [p0slots, List.mem_cons, List.not_mem_nil, or_false] at ho'; show o' < 0x240; omega) (ho o' ho'))
    (fun c hc hn y hy => hkeep c hc (fun h => hn (List.mem_append_right _ h)) y hy)
  refine ⟨g'', bK, hP1, ?_, h22.trans e22, h20.trans e20⟩
  rw [h21]
  exact bufW_keep uEl_keep hKb fun y ⟨c, hc, hm⟩ =>
    hkeep c (hin c (List.mem_append_left _ hc)).1 (hbK c hc) y hm

/-- **`Post1` at new registers** keeping `sp` and the kappas'. -/
theorem post1_regs {V : Frame.Ent} {rows : List Word} {D : Nat} {Bt : List Hole} {r r' : Reg → Word}
    {M : MachineState} {g : LHeap} {lv : List Hole} (hP : Post1 V.env V.sp V.R0 V.m0 V.live V.τ rows D Bt r M g lv)
    (h2 : r' .x2 = V.sp) (h20 : r' .x20 = r .x20) (h21 : r' .x21 = r .x21) (h22 : r' .x22 = r .x22) :
    Post1 V.env V.sp V.R0 V.m0 V.live V.τ rows D Bt r' M g lv := by
  simpa using post1_trans (Bn := []) (r' := r') (M' := M) (D' := D) (g' := g) (lv' := lv) hP
    (fun B _ hB => by simpa using ({ hB with hsp := h2 } : Frame.BaseG lay V.env V.sp V.R0 V.m0 V.live V.τ D B r'
      M g lv)) (fun _ _ => rfl) (fun _ _ _ _ _ => rfl) h20 h21 h22

namespace BIx

variable {V : Ent} {L : Link} {need : Nat}

/-- **The push** (label 934) of column `c`, which has a block of its own: the index list within its capacity
(`pcap` of the length after the push), `s9 = c`, `s2 = c + 1`. -/
def S934 (V : Ent) (D c : Nat) (r : Reg → Word) (M : MachineState) (g : LHeap) (lv : List Hole) : Prop :=
  ownCol c = true ∧ c < 158 ∧ ∃ bI, Post1 V.env V.sp V.R0 V.m0 V.live V.τ V.rows D bI r M g lv ∧
    M.getMem (sl V.sp 0x1c0) = BitVec.ofNat 64 (pcap (stackedBlocksRust (c + 1)).length) ∧
    M.getMem (sl V.sp 0x1c8) = r .x10 ∧
    BufW 8 UEl M (r .x10) (pcap (stackedBlocksRust (c + 1)).length) (stackedBlocksRust c) bI ∧
    (stackedBlocksRust c).length < pcap (stackedBlocksRust (c + 1)).length ∧
    r .x25 = BitVec.ofNat 64 (stackedBlocksRust c).length ∧ r .x9 = BitVec.ofNat 64 c ∧
    r .x18 = BitVec.ofNat 64 (c + 1) ∧ r .x8 = 66#64 ∧
    r .x19 = BitVec.ofNat 64 (capAfter 5 5 (tablesRust.map (·.width))) ∧ r .x26 = 0xa0002010#64

set_option rv_sym.heap true in
/-- **Labels 934 to 942 and 928**: column `c` stored at the list's end, its length raised, to `FP` at `c + 1`. -/
theorem segPush (hO : Ok V L need) {D c : Nat} (k : From V (V.on FP D (c + 1)) 1858) :
    ∀ r M g lv, S934 V D c r M g lv → At V 1868 r M := by
  intro r M g lv ⟨hown, hc, bI, hP1, h1c0, h1c8, hI, hlt, h25, h9, h18, h8, h19, h26⟩
  have hCx := hO.fx.ctx
  have hp := hCx.hp
  have hL := hO.fx.hL
  have hfr := hCx.fr
  obtain ⟨bK, hP0, hK, h22, h20⟩ := id hP1
  obtain ⟨bh, bT, bu, bl, bc, ⟨hB, hF, -⟩, hTl, -⟩ := id hP0
  have h2 := hB.hsp
  have hKl : (kapE V.R0 V.m0 V.rows 6).length = 158 := kap_length_six _ _ _
  have h22' : r .x22 = 158#64 := by rw [h22, hKl]
  have hWs : WindowsH V.env V.sp M := (hO.pre.2.after hB.code).callee (by omega)
  have hl := sb_len_le c
  have hin := (post0_blocks hP0).2
  have hacc := fun t (ht : t + 8 ≤ 8 * pcap (stackedBlocksRust (c + 1)).length) => buf_acc hWs hI hB.heap.1
    (fun b hb => (hin b (List.mem_append_right _ hb)).1) (t := t) ht
  obtain ⟨ea, wa, aa, -, hblk⟩ := hacc (8 * (stackedBlocksRust c).length) (by omega)
  have hs3 : BitVec.ofNat 64 (stackedBlocksRust c).length <<< 3 =
      BitVec.ofNat 64 (8 * (stackedBlocksRust c).length) := shl3 _ (by omega)
  unfold At Frame.At
  have hR := And.intro h2 (And.intro h22' (And.intro h25 (And.intro h9 (And.intro h18 h8))))
  rv_introT hR
  rv_symTH hp stop [1858] with [hL]
  all_goals rw [hs3]
  all_goals try exact wa
  all_goals try exact aa (by omega)
  all_goals try exact hWs.noCodeAt_of_code rfl wa (by decide)
  rv_symTH hp stop [1858] with [hL]
  all_goals
    generalize hR : Tactic.rf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = R
    have f2 : R .x2 = V.sp := by rw [← hR]; exact Tactic.rf_get_x2 ..
    have f8 : R .x8 = 66#64 := by rw [← hR]; exact Tactic.rf_get_x8 ..
    have f9 : R .x9 = BitVec.ofNat 64 (c + 1) := by rw [← hR]; exact Tactic.rf_get_x9 ..
    have f10 : R .x10 = r .x10 := by rw [← hR]; exact Tactic.rf_get_x10 ..
    have f11 : R .x11 = 158#64 := by
      rw [← hR]
      first
        | exact Tactic.rf_get_x11 ..
        | exact (Tactic.rf_get_x11 ..).trans (by
            have e : c + 1 = 158 := by simp only [BitVec.le_def, BitVec.toNat_ofNat] at hc; omega
            rw [e])
    have f19 : R .x19 = r .x19 := by rw [← hR]; exact Tactic.rf_get_x19 ..
    have f20 : R .x20 = r .x20 := by rw [← hR]; exact Tactic.rf_get_x20 ..
    have f21 : R .x21 = r .x21 := by rw [← hR]; exact Tactic.rf_get_x21 ..
    have f22 : R .x22 = 158#64 := by rw [← hR]; exact Tactic.rf_get_x22 ..
    have f25 : R .x25 = BitVec.ofNat 64 (stackedBlocksRust c).length + 1#64 := by
      rw [← hR]; exact Tactic.rf_get_x25 ..
    have f26 : R .x26 = r .x26 := by rw [← hR]; exact Tactic.rf_get_x26 ..
    clear hR
    obtain ⟨b, hbI, -, hbm⟩ := hblk
    have hP2 := post1_store hCx hP1 hbI hbm (BitVec.ofNat 64 c) h2 rfl rfl rfl
    have hP3 := post1_slot hCx hP2 (o := 0x1d0) (by decide) (by decide) (by decide)
      (BitVec.ofNat 64 (stackedBlocksRust c).length + 1#64) f2 f20 f21 (f22.trans h22'.symm)
    have hns : ∀ a : Word, a.toNat < 0x78000000 → ∀ o, o < 0x240 → a ≠ sl V.sp o := fun a ha o ho h => by
      have := Frame.sl_toNat hCx (Λ := lay) (o := o) ho
      rw [← h] at this; omega
    have hbuf : ∀ t, t + 8 ≤ 8 * pcap (stackedBlocksRust (c + 1)).length →
        (r .x10 + BitVec.ofNat 64 t).toNat < 0x78000000 := fun t ht => by
      obtain ⟨-, -, -, -, b', -, hl', hm'⟩ := hacc t ht
      have := Frame.blk_heap hCx hB.heap.1 hl'
      simp only [Hole.Mem, Hole.stop] at hm'; omega
    have hslot : ∀ o, o < 0x240 → o ≠ 0x1d0 → sl V.sp o ≠ sl V.sp 0x1d0 := fun o ho hn h => by
      have e1 := Frame.sl_toNat hCx (Λ := lay) (o := o) ho
      have e2 := Frame.sl_toNat hCx (Λ := lay) (o := 0x1d0) (by decide)
      rw [h] at e1; omega
    have rd : ∀ o, o < 0x240 → o ≠ 0x1d0 → ∀ w : Word, M.getMem (sl V.sp o) = w →
        ((M.setMem (r .x10 + BitVec.ofNat 64 (8 * (stackedBlocksRust c).length)) (BitVec.ofNat 64 c)).setMem
          (sl V.sp 0x1d0) (BitVec.ofNat 64 (stackedBlocksRust c).length + 1#64)).getMem (sl V.sp o) = w :=
      fun o ho hn w h => by
        rw [MachineState.getMem_setMem_ne (hslot o ho hn), MachineState.getMem_setMem_ne
          (hns _ (hbuf _ (by omega)) o ho).symm, h]
    have hpush := bufW_push hI hlt (x := c) (M' := (M.setMem (r .x10 + BitVec.ofNat 64
        (8 * (stackedBlocksRust c).length)) (BitVec.ofNat 64 c)).setMem (sl V.sp 0x1d0)
        (BitVec.ofNat 64 (stackedBlocksRust c).length + 1#64)) (fun j hj eb he => by
        obtain ⟨u1, u2, u3⟩ := he
        refine ⟨u1, ?_, u3⟩
        have ej := (hacc (8 * j) (by omega)).1
        rw [MachineState.getMem_setMem_ne (hns _ (hbuf _ (by omega)) _ (by decide)), MachineState.getMem_setMem_ne
          (fun h => by have := congrArg BitVec.toNat h; rw [ej, ea] at this; omega), u2])
      ⟨by omega, by rw [MachineState.getMem_setMem_ne (hns _ (hbuf _ (by omega)) _ (by decide)),
        MachineState.getMem_setMem_eq], rfl⟩
    rw [← sb_succ hown] at hpush
    refine k R _ g lv ⟨by omega, by omega, bI, hP3, rd _ (by decide) (by decide) _ h1c0,
      rd _ (by decide) (by decide) _ (by rw [f10]; exact h1c8), by rw [f10]; exact hpush, ?_, f9, f8, f11,
      f19.trans h19, f26.trans h26⟩
    rw [f25, sb_succ hown, List.length_append, List.length_singleton]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

end BIx

end Rv64mc.ProofF.Layout.BuildLayout

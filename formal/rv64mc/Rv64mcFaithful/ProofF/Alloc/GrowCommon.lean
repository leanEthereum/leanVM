/-
  Rv64mcFaithful.ProofF.Alloc.GrowCommon

  **What `grow_one` and `do_reserve_and_handle` share**: both compute a new capacity, save three registers, call
  `finish_grow(sp, cap, ptr, new, align, size)` (`FinishGrowSpecT`), and on `Ok` store the new capacity and the
  pointer into the header, on `Err` call `handle_error` (`HandleErrH`). This module proves the steps around the call
  on the model's terms, for any header `HdrOk` allows:

  * `hdr_win`: the header's two words are in windows, apart from the static data;
  * `fg_pre`: `finish_grow`'s precondition at the call, from the grow's;
  * `fg_err`: an `Err` result is the capacity overflow, its error word `0`;
  * `grow_post`: an `Ok` result and the two header stores give `GrowPost` and the grow's frame.

  ## Main results

  * `hdr_win`, `fg_pre`, `fg_err`, `grow_post`
-/

import Rv64mcFaithful.ProofF.Heap.Step
import Rv64mc.Core.Repr
import Rv64mc.TacticH.SymTH

namespace Rv64mc.ProofF.Alloc.Grow

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Alloc.Hyps

variable {env : EnvH} {h : LHeap} {live old : List Hole} {m : MachineState} {top x : Word}

/-- **The header's words**: in windows, apart from the static data, `x + 8` without wrap. -/
theorem hdr_win (hA : AllocAt env.alloc m h live) (hw : WindowsH env top m)
    (hs : env.stackLimit.toNat ≤ top.toNat) (hH : HdrOk live old top x.toNat) :
    (x + 8#64).toNat = x.toNat + 8 ∧ inWindow x 8 = true ∧ inWindow (x + 8#64) 8 = true ∧
      (x.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ x.toNat) ∧
      ((x + 8#64).toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ (x + 8#64).toNat) := by
  obtain ⟨-, -, -, -, -, w6, w7, w8, w9, w10, w11, -⟩ := hw.winFacts
  obtain ⟨h8, hH⟩ := hH
  have hbt := hA.1.1
  have htp := hA.1.2.1
  have e8 : (x + 8#64).toNat = x.toNat + 8 := by
    rcases hH with hH | ⟨b, hb, -, h1, h2⟩
    · rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl]; omega
    · have := hA.1.2.2.1.block b hb
      rw [BitVec.toNat_add, show (8#64 : Word).toNat = 8 from rfl]; omega
  refine ⟨e8, ?_⟩
  rcases hH with hH | ⟨b, hb, -, h1, h2⟩
  · exact ⟨hw.stackObj (by omega) (by omega), hw.stackObj (by omega) (by omega), by omega, by omega⟩
  · have := hA.1.2.2.1.block b hb
    simp only [Hole.stop] at this h2
    exact ⟨hw.heap (by omega) (by omega), hw.heap (by omega) (by omega), by omega, by omega⟩

/-- The stack below `top`: the words a grow's prologue saves its registers into. -/
def Below (env : EnvH) (top a : Word) : Prop := env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat

/-- A block in use and not freed by the grow is still in use after it. -/
theorem mem_growLive {b : Hole} {cap ptr sz q nc : Nat} (hb : b ∈ live) (hbo : b ∉ oldBlocks cap ptr sz) :
    b ∈ growLive live cap ptr sz q nc := by
  unfold growLive
  unfold oldBlocks at hbo
  split
  · exact List.mem_cons_of_mem _ hb
  · rename_i hc
    simp only [hc, ↓reduceIte, List.mem_singleton] at hbo
    exact (List.mem_erase_of_ne hbo).2 (List.mem_cons_of_mem _ hb)

/-- `align_layout` never shrinks a size. -/
theorem le_alignSize' (x : Nat) : x ≤ alignSize x := by
  simp only [alignSize, alignUp, minSize]; omega

/-- `t - 48` and `t - 40` as numbers. -/
theorem toNat_m48 (ht : 48 ≤ top.toNat) : (top + 18446744073709551568#64).toNat = top.toNat - 48 := by
  rw [BitVec.toNat_add, show (18446744073709551568#64 : Word).toNat = 2 ^ 64 - 48 from rfl]; omega

theorem toNat_m40 (ht : 48 ≤ top.toNat) : (top + 18446744073709551576#64).toNat = top.toNat - 40 := by
  rw [BitVec.toNat_add, show (18446744073709551576#64 : Word).toNat = 2 ^ 64 - 40 from rfl]; omega

/-- **After `finish_grow`'s `Ok` and the two header stores**: `GrowPost`, and the grow's frame. -/
theorem grow_post {regs R r' r'' : Reg → Word} {M0 m1 : MachineState}
    {ncw : Word} {al sz nc : Nat}
    (hA : AllocAt env.alloc m h live) (hw : WindowsH env top m) (h2 : regs .x2 = top)
    (hs48 : env.stackLimit.toNat + 48 ≤ top.toNat) (hargs : GrowArgs al sz live regs m)
    (hcn : hdrCap regs m ≤ nc) (h0 : FrameW (Below env top) m M0)
    (hR10 : R .x10 = top + 18446744073709551568#64) (hR2 : R .x2 = top + 18446744073709551568#64)
    (hR11 : (R .x11).toNat = hdrCap regs m) (hR12 : (R .x12).toNat = hdrPtr regs m)
    (hR13 : (R .x13).toNat = nc) (hR14 : (R .x14).toNat = al) (hR15 : (R .x15).toNat = sz)
    (hf1 : FrameW (FinishGrowW env live R M0) M0 m1) (hp1 : FinishGrowPost env h R M0 r' m1)
    (htag : m1.getMem (top + 18446744073709551568#64) = 0) (hnc : ncw.toNat = nc) :
    GrowPost env al sz nc h regs m r'' ((m1.setMem (regs .x10) ncw).setMem (regs .x10 + 8#64)
        (m1.getMem (top + 18446744073709551576#64))) ∧
      FrameW (GrowW env sz live regs m) m ((m1.setMem (regs .x10) ncw).setMem (regs .x10 + 8#64)
        (m1.getMem (top + 18446744073709551576#64))) := by
  obtain ⟨hal, hsz, hH, hold⟩ := hargs
  rw [h2] at hH
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, -⟩ := hw.winFacts
  obtain ⟨e8, -, -, -, -⟩ := hdr_win hA hw (by omega) hH
  have t48 := toNat_m48 (top := top) (by omega)
  have t40 := toNat_m40 (top := top) (by omega)
  have hx := (regs .x10).isLt
  have hbt := hA.1.1
  have htp := hA.1.2.1
  have hsep := env.alloc_ok.2.2.1
  -- not the overflow
  have hov : ¬ GrowOvf nc al sz := fun ho => by
    unfold FinishGrowPost at hp1
    rw [hR13, hR14, hR15] at hp1
    simp only [ho, ↓reduceIte] at hp1
    have := hp1.1
    rw [memNat_word (a := R .x10) rfl, hR10, htag] at this
    simp at this
  unfold FinishGrowPost fgStep at hp1
  rw [hR13, hR14, hR15, hR11, hR12] at hp1
  simp only [hov, ↓reduceIte] at hp1
  -- the frame
  have hfr : FrameW (GrowW env sz live regs m) m ((m1.setMem (regs .x10) ncw).setMem (regs .x10 + 8#64)
      (m1.getMem (top + 18446744073709551576#64))) := by
    refine (((h0.mono fun a ha => ?_).trans hf1 fun a ha => ?_).setMem (.inr (.inl (.inl rfl)))).setMem
      (.inr (.inl (.inr rfl)))
    · exact HeapW.stack ha.1 (by rw [h2]; exact ha.2)
    · have e10 : (R .x10).toNat = top.toNat - 48 := by rw [hR10, t48]
      unfold FinishGrowW HeapW MayWriteH at ha
      rw [hR11, hR12, hR15, hR2, t48] at ha
      rcases ha with ha | ha | ha | ha
      · exact HeapW.stack ha.1 (by rw [h2]; omega)
      · rcases ha with rfl | rfl | rfl
        · exact HeapW.stack (by omega) (by rw [h2]; omega)
        all_goals refine HeapW.stack ?_ ?_ <;> rw [BitVec.toNat_add, e10] <;>
          (try rw [show (8 : Word).toNat = 8 from rfl]) <;> (try rw [show (16 : Word).toNat = 16 from rfl]) <;>
          (try rw [h2]) <;> omega
      · exact HeapW.static ha.1 ha.2
      · exact .inr (.inr (.inr ha))
  refine ⟨⟨hov, ?_⟩, hfr⟩
  rcases hgs : growStep h (hdrCap regs m) (hdrPtr regs m) nc al sz with _ | ⟨q, h'⟩
  · rw [hgs] at hp1; exact hp1.elim
  rw [hgs] at hp1
  obtain ⟨-, hq, -, hm1, hcp⟩ := hp1
  rw [hR10, t48] at hq
  have hq' : (m1.getMem (top + 18446744073709551576#64)).toNat = q := by
    rw [← memNat_word (x := top.toNat - 48 + 8) (by omega)]; exact hq
  obtain ⟨hg', -, hfresh⟩ := growStep_post (own := oldBlocks (hdrCap regs m) (hdrPtr regs m) sz) hA.1 le_rfl hal
    hold (fun b hb => hb) hgs
  have hc' := hg'.2.2.1
  have hbt' := hg'.1
  have htp' := hg'.2.1
  -- the new block, in use after the grow
  have hnb : (⟨q, alignSize (sz * nc)⟩ : Hole) ∈
      growLive live (hdrCap regs m) (hdrPtr regs m) sz q nc := by
    unfold growLive; split
    · exact List.mem_cons_self ..
    · rename_i hc
      refine (List.mem_erase_of_ne fun he => hfresh ?_).2 (List.mem_cons_self ..)
      rw [he]; exact hold _ (by unfold oldBlocks; simp [hc])
  have hkb := hc'.block _ hnb
  simp only [Hole.stop] at hkb
  -- the header's sixteen bytes: on the caller's stack, or inside a block in use after the grow
  have hhdr : ∀ y, (regs .x10).toNat ≤ y → y < (regs .x10).toNat + 16 →
      ¬ (env.alloc.heap ≤ y ∧ y < env.alloc.heap + env.alloc.statSize) ∧ (∀ g ∈ h'.list.holes, ¬ g.Mem y) ∧
        ¬ (⟨q, alignSize (sz * nc)⟩ : Hole).Mem y := fun y hy1 hy2 => by
    rcases hH.2 with hs | ⟨b, hb, hbo, h1, h2'⟩
    · refine ⟨by omega, fun g hg hm => ?_, fun hm => ?_⟩
      · have := hc'.hole g hg; simp only [Hole.Mem, Hole.stop] at hm this; omega
      · simp only [Hole.Mem, Hole.stop] at hm; omega
    · have hb' := mem_growLive (q := q) (nc := nc) hb hbo
      have hk := hc'.block b hb'
      simp only [Hole.stop] at hk h2'
      have hyb : b.Mem y := by simp only [Hole.Mem, Hole.stop]; omega
      refine ⟨by omega, fun g hg hm => (hc'.hole_live hg hb').not_mem hm hyb, fun hm => ?_⟩
      have := hc'.eq_of_mem (List.mem_append_right _ hnb) (List.mem_append_right _ hb') hm hyb
      exact hfresh (this ▸ hb)
  have hx8 : ∀ a : Word, (a = regs .x10 ∨ a = regs .x10 + 8#64) →
      (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 16 := by
    rintro a (rfl | rfl) <;> omega
  have hne : regs .x10 ≠ regs .x10 + 8#64 := fun he => by
    have := congrArg BitVec.toNat he; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [memNat_word (a := regs .x10) rfl, MachineState.getMem_setMem_ne hne, MachineState.getMem_setMem_eq, hnc]
  · rw [← e8, memNat_word (a := regs .x10 + 8#64) rfl, MachineState.getMem_setMem_eq, hq']
  · refine (allocAt_keep' (W := fun a => a = regs .x10 ∨ a = regs .x10 + 8#64) ⟨hg', hm1⟩
      (((FrameW.refl _ _).setMem (.inl rfl)).setMem (.inr rfl)) fun a ha => ?_).2
    have := hx8 a ha
    obtain ⟨h1, h2', -⟩ := hhdr _ this.1 this.2
    exact ⟨h1, h2'⟩
  · intro k hk
    have hk' : k < alignSize (sz * nc) := by
      have := Nat.mul_le_mul_left sz hcn
      have := le_alignSize' (sz * nc)
      omega
    have hcap0 : hdrCap regs m ≠ 0 := fun h0' => by rw [h0', Nat.mul_zero] at hk; omega
    have hob := hold ⟨hdrPtr regs m, alignSize (sz * hdrCap regs m)⟩ (by simp [oldBlocks, hcap0])
    have hko := hA.1.2.2.1.block _ hob
    simp only [Hole.stop] at hko
    have hsk := le_alignSize' (sz * hdrCap regs m)
    have eq : (BitVec.ofNat 64 (q + k)).toNat = q + k := by rw [BitVec.toNat_ofNat]; omega
    have ep : (BitVec.ofNat 64 (hdrPtr regs m + k)).toNat = hdrPtr regs m + k := by
      rw [BitVec.toNat_ofNat]; omega
    have hdq := toNat_alignToDword (BitVec.ofNat 64 (q + k))
    have hdp := toNat_alignToDword (BitVec.ofNat 64 (hdrPtr regs m + k))
    have hnm : ∀ a : Word, (a = regs .x10 ∨ a = regs .x10 + 8#64) → a ≠ alignToDword (BitVec.ofNat 64 (q + k)) :=
      fun a ha he => by
        have h1 := hx8 a ha
        apply (hhdr _ h1.1 h1.2).2.2
        simp only [Hole.Mem, Hole.stop]; rw [he, hdq, eq]; omega
    rw [getByte_setMem_ne (hnm _ (.inr rfl)), getByte_setMem_ne (hnm _ (.inl rfl)), hcp k hk]
    exact getByte_congr (h0 _ fun hb => by unfold Below at hb; rw [hdp, ep] at hb; omega)

/-- **`finish_grow`'s `Err`** (a nonzero tag) is the capacity overflow, with the error word `0`. -/
theorem fg_err {R r' : Reg → Word} {M0 m1 : MachineState} {al sz nc : Nat} (ht : 48 ≤ top.toNat)
    (hR10 : R .x10 = top + 18446744073709551568#64) (hR13 : (R .x13).toNat = nc) (hR14 : (R .x14).toNat = al)
    (hR15 : (R .x15).toNat = sz) (hp1 : FinishGrowPost env h R M0 r' m1)
    (htag : ¬ m1.getMem (top + 18446744073709551568#64) = 0) :
    GrowOvf nc al sz ∧ m1.getMem (top + 18446744073709551576#64) = 0 := by
  have t48 := toNat_m48 ht
  have t40 := toNat_m40 ht
  unfold FinishGrowPost at hp1
  rw [hR13, hR14, hR15] at hp1
  by_cases ho : GrowOvf nc al sz
  · simp only [ho, ↓reduceIte] at hp1
    refine ⟨ho, BitVec.eq_of_toNat_eq ?_⟩
    rw [← memNat_word (x := top.toNat - 48 + 8) (by omega), ← t48, ← hR10]; exact hp1.2.1
  · simp only [ho, ↓reduceIte] at hp1
    split at hp1
    · exact absurd (BitVec.eq_of_toNat_eq (by rw [← memNat_word (x := (R .x10).toNat) (by rw [hR10]), hp1.1]; rfl))
        htag
    · exact hp1.elim

/-- **`finish_grow`'s stop is the grow's.** -/
theorem fg_stop {regs R r' : Reg → Word} {M0 m' : MachineState} {al sz nc : Nat}
    (hR11 : (R .x11).toNat = hdrCap regs m) (hR12 : (R .x12).toNat = hdrPtr regs m)
    (hR13 : (R .x13).toNat = nc) (hR14 : (R .x14).toNat = al) (hR15 : (R .x15).toNat = sz)
    (hs : FinishGrowStop h R M0 r' m') : GrowStop al sz nc h regs m r' m' := by
  obtain ⟨h1, -, h3⟩ := hs
  unfold fgStep at h3
  rw [hR11, hR12, hR13, hR14, hR15] at h3
  exact ⟨h1, .inr h3⟩

/-- **At `finish_grow`'s call**: the allocator kept by the prologue's saves, the header's two words read as
`hdrCap` and `hdrPtr`, and the old buffer's size inside the heap. -/
theorem fg_pre {regs : Reg → Word} {M0 : MachineState} {al sz : Nat} (hA : AllocAt env.alloc m h live)
    (hw : WindowsH env top m) (h2 : regs .x2 = top) (hs48 : env.stackLimit.toNat + 48 ≤ top.toNat)
    (hargs : GrowArgs al sz live regs m) (h0 : FrameW (Below env top) m M0) :
    AllocAt env.alloc M0 h live ∧ (M0.getMem (regs .x10)).toNat = hdrCap regs m ∧
      (M0.getMem (regs .x10 + 8#64)).toNat = hdrPtr regs m ∧ sz * hdrCap regs m ≤ 0x78000000 := by
  obtain ⟨hal, hsz, hH, hold⟩ := hargs
  rw [h2] at hH
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, -⟩ := hw.winFacts
  obtain ⟨e8, -, -, -, -⟩ := hdr_win hA hw (by omega) hH
  have hbt := hA.1.1
  have htp := hA.1.2.1
  have hsep := env.alloc_ok.2.2.1
  have hnb : ∀ y, (regs .x10).toNat ≤ y → y < (regs .x10).toNat + 16 → ¬ (env.stackLimit.toNat ≤ y ∧ y < top.toNat) :=
    fun y h1 h2' => by
      rcases hH.2 with hs | ⟨b, hb, -, h3, h4⟩
      · omega
      · have := hA.1.2.2.1.block b hb; simp only [Hole.stop] at this h4; omega
  refine ⟨allocAt_keep hA h0 fun a ha => ⟨by unfold Below at ha; omega, by unfold Below at ha; omega⟩, ?_, ?_, ?_⟩
  · rw [h0 _ fun hb => hnb _ le_rfl (by omega) hb, ← memNat_word rfl]; rfl
  · rw [h0 _ fun hb => hnb _ (by omega) (by omega) hb, ← memNat_word e8]; rfl
  · by_cases hc : hdrCap regs m = 0
    · rw [hc]; omega
    · have hk := hA.1.2.2.1.block _ (hold ⟨hdrPtr regs m, alignSize (sz * hdrCap regs m)⟩ (by simp [oldBlocks, hc]))
      have := le_alignSize' (sz * hdrCap regs m)
      simp only [Hole.stop] at hk; omega

/-- `t - k` as a number, `c` the word `-k`. -/
theorem toNat_neg {t c : Word} {k : Nat} (hc : c.toNat + k = 2 ^ 64) (hk : k ≤ t.toNat) :
    (t + c).toNat = t.toNat - k := by
  rw [BitVec.toNat_add]; omega

/-- Doubling a word below `2^63`. -/
theorem toNat_shl1 {w : Word} (h : w.toNat < 2 ^ 63) : (w <<< 1).toNat = 2 * w.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

/-- **The prologue's three saved words survive `finish_grow` and the header stores.** -/
theorem slot_keep {regs R : Reg → Word} {M0 m1 : MachineState} {ncw v a : Word}
    (hA : AllocAt env.alloc m h live) (hw : WindowsH env top m) (h2 : regs .x2 = top)
    (hs48 : env.stackLimit.toNat + 48 ≤ top.toNat) (hH : HdrOk live old (regs .x2) (regs .x10).toNat)
    (hR10 : R .x10 = top + 18446744073709551568#64) (hR2 : R .x2 = top + 18446744073709551568#64)
    (hf1 : FrameW (FinishGrowW env live R M0) M0 m1) (ha1 : top.toNat - 24 ≤ a.toNat)
    (ha2 : a.toNat + 8 ≤ top.toNat) :
    ((m1.setMem (regs .x10) ncw).setMem (regs .x10 + 8#64) v).getMem a = M0.getMem a := by
  rw [h2] at hH
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, -⟩ := hw.winFacts
  obtain ⟨e8, -, -, -, -⟩ := hdr_win hA hw (by omega) hH
  have t48 := toNat_m48 (top := top) (by omega)
  have hhd : (regs .x10).toNat + 16 ≤ a.toNat ∨ a.toNat + 8 ≤ (regs .x10).toNat := by
    rcases hH.2 with hs | ⟨b, hb, -, h3, h4⟩
    · omega
    · have hk := hA.1.2.2.1.block b hb; have := hA.1.2.1; simp only [Hole.stop] at hk h4; omega
  rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega)),
    MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]
  refine hf1 a fun hw' => ?_
  unfold FinishGrowW HeapW MayWriteH at hw'
  rw [hR2, t48] at hw'
  have e10 : (R .x10).toNat = top.toNat - 48 := by rw [hR10, t48]
  rcases hw' with hw' | hw' | hw' | hw'
  · omega
  · rcases hw' with rfl | rfl | rfl
    · omega
    all_goals
      rw [BitVec.toNat_add, e10] at ha1
      try rw [show (8 : Word).toNat = 8 from rfl] at ha1
      try rw [show (16 : Word).toNat = 16 from rfl] at ha1
      omega
  · omega
  · omega

end Rv64mc.ProofF.Alloc.Grow

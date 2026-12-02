/-
  Rv64mcFaithful.ProofF.Keccak.NextWeights.Alloc

  **The buffer's allocation, inlined** (labels 39 to 46): from the allocator in memory at the entry `m`, the
  prologue's stores (on the stack, `FrameW` over the words at or above `stackLimit`) to the call's memory `Mc`,
  `allocate_first_fit`'s frame and its `Ok` post at `m1`, and the inlined `used += size`: the allocator in memory with
  the buffer in use (`alloc_entry`, `Heap/Step.lean`'s `alloc_step` on the image's allocator).

  ## Main results

  * `alloc_entry`
-/

import Rv64mcFaithful.ProofF.Keccak.NextWeights.State
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs

namespace Rv64mc.ProofF.Keccak.NextWeights

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffW)

/-- **The allocation of the buffer** on the image's allocator: the allocator in memory after `used` is raised, with
the block `⟨P, alignSize size⟩` in use, fresh, its top at most `τ` plus its size. -/
theorem alloc_entry {env : EnvH} (hae : env.alloc = AllocEnv.image) {m Mc m1 : MachineState} {g : LHeap}
    {live : List Hole} {τ size P : Nat} {hs' : List Hole} {regs : Reg → Word} {s16 : Word}
    (hA : AllocAt env.alloc m g live) (hτ : g.list.hi ≤ τ)
    (hfr : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat) m Mc)
    (hf : ∀ a, ¬ AffW g.list.holes regs Mc a → m1.getMem a = Mc.getMem a)
    (hx10 : env.stackLimit.toNat ≤ (regs .x10).toNat) (hx10' : (regs .x10).toNat + 24 < 2 ^ 64)
    (hx11 : regs .x11 = 0xa0002010#64)
    (hff : firstFit g.list.holes (alignSize size) 8 = some (P, hs'))
    (hH : HolesAt (memNat m1) 0 8 ((0xa0002008#64 + 8#64).toNat + 8) hs')
    (hsz : (m1.getMem s16).toNat = alignSize size) :
    AllocAt env.alloc (m1.setMem 0xa0002008#64 (m1.getMem 0xa0002008#64 + m1.getMem s16))
        ⟨{ g.list with holes := hs' }, g.used + alignSize size⟩ (⟨P, alignSize size⟩ :: live) ∧
      PostRel live [] τ (alignSize size) (⟨P, alignSize size⟩ :: live) ∧
      (⟨P, alignSize size⟩ : Hole) ∉ live ∧
      ({ g.list with holes := hs' } : HoleList).hi ≤ τ + alignSize size := by
  have hsl := env.stat_le_stack
  have hsl2 := env.stackLimit.isLt
  have hb := hA.1.1
  have ht := hA.1.2.1
  rw [hae] at hsl hb ht
  simp only [AllocEnv.image] at hsl hb ht
  -- the static's words other than `first.next` are kept by the call and by the prologue
  have hkeepS : ∀ x, 0xa0002008 ≤ x → x < 0xa0002038 → x ≠ 0xa0002018 → memNat m1 x = memNat m x := by
    intro x h1 h2 h3
    have ex : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat]; omega
    unfold memNat
    rw [hf _ fun hw => ?_, hfr _ fun hw => by simp only [ex] at hw; omega]
    rcases hw with h | h | h | h | ⟨g0, hg0, hgm⟩
    · have := congrArg BitVec.toNat h; rw [ex] at this; omega
    · have := congrArg BitVec.toNat h
      rw [ex, BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl] at this
      omega
    · have := congrArg BitVec.toNat h
      rw [ex, BitVec.toNat_add, show (16 : Word).toNat = 16 from rfl] at this
      omega
    · rw [h, hx11] at ex; exact h3 (by rw [← ex]; rfl)
    · rw [ex] at hgm
      have := hA.1.2.2.1.hole g0 hg0
      rw [hb, ht] at this
      simp only [Hole.Mem, Hole.stop] at hgm this
      omega
  have hu0 : (m1.getMem 0xa0002008#64).toNat = g.used := by
    have := hA.2.2.2.2.2.1
    rw [hae] at this
    simp only [AllocEnv.image, Nat.add_zero] at this
    rw [← hkeepS _ (le_refl _) (by decide) (by decide)] at this
    exact this
  have hal' : g.list.allocate size 8 = some (P, alignSize size, { g.list with holes := hs' }) := by
    unfold HoleList.allocate; rw [hff]; rfl
  have hla : g.alloc size 8 = some (P, ⟨{ g.list with holes := hs' }, g.used + alignSize size⟩) := by
    unfold LHeap.alloc; rw [hal']; rfl
  obtain ⟨hg', -, -⟩ := ghost_alloc_fresh (own := []) hA.1 hτ ⟨1, rfl⟩ hla
  have hul := GhostOk.used_le hg'
  rw [hae] at hul
  simp only [AllocEnv.image] at hul
  refine alloc_step (own := []) hA hτ ⟨1, rfl⟩ hff ?_ ?_ (by rw [hae]; rfl) (by rw [hae]; rfl) ?_
  · rw [hae]; exact hH
  · intro o ho
    rw [hae] at ho ⊢
    simp only [AllocEnv.image, List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
    rcases ho with rfl | rfl | rfl | rfl <;> exact hkeepS _ (by omega) (by omega) (by omega)
  · rw [BitVec.toNat_add, hu0, hsz]
    omega

/-- **A word `allocate_first_fit` does not write**: off its result's three words, off `first.next`, and on the stack
or in a block in use (no hole). -/
theorem affw_out {env : EnvH} {m Mc : MachineState} {g : LHeap}
    {lv : List Hole} (hA : AllocAt env.alloc m g lv) {regs : Reg → Word} {a : Word}
    (h10 : (regs .x10).toNat + 24 ≤ a.toNat ∨ a.toNat < (regs .x10).toNat) (hx10 : (regs .x10).toNat + 24 < 2 ^ 64)
    (h11 : regs .x11 = 0xa0002010#64) (ha : a ≠ 0xa0002018#64)
    (hh : env.alloc.top ≤ a.toNat ∨ ∃ b ∈ lv, b.Mem a.toNat) : ¬ AffW g.list.holes regs Mc a := by
  have t8 : (regs .x10 + 8).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (k := 8) (by omega)
  have t16 : (regs .x10 + 16).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (k := 16) (by omega)
  rintro (h | h | h | h | ⟨g0, hg0, hgm⟩)
  · rw [h] at h10; omega
  · rw [h, t8] at h10; omega
  · rw [h, t16] at h10; omega
  · rw [h11] at h; exact ha h
  · have hk := hA.1.2.2.1.hole g0 hg0
    have ht := hA.1.2.1
    rcases hh with hh | ⟨b, hb, hbm⟩
    · simp only [Hole.Mem, Hole.stop] at hgm hk; omega
    · exact (hA.1.2.2.1.hole_live hg0 hb).not_mem hgm hbm

/-- `alignSize` of a positive multiple of `16`. -/
theorem alignSize_16 {n : Nat} (hn : 0 < n) : alignSize (16 * n) = 16 * n := by
  unfold alignSize alignUp minSize
  rw [Nat.max_eq_left (by omega)]
  omega

/-- **The write set through the allocation**: the prologue's stores and `allocate_first_fit`'s writes (its
result's words on the stack, `first.next`, holes) are all in the contract's write set. -/
theorem wr_m1 {env : EnvH} (hae : env.alloc = AllocEnv.image) {top : Word} {m Mc m1 : MachineState} {g : LHeap}
    {live : List Hole} {regs : Reg → Word} (hA : AllocAt env.alloc m g live)
    (hfr : FrameW (fun a => env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < top.toNat) m Mc)
    (hf : ∀ a, ¬ AffW g.list.holes regs Mc a → m1.getMem a = Mc.getMem a)
    (hx10 : env.stackLimit.toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ top.toNat)
    (hx11 : regs .x11 = 0xa0002010#64) : FrameW (Wr env top live) m m1 := by
  intro a ha
  have hb := hA.1.1
  have ht := hA.1.2.1
  rw [hf a fun hw => ha ?_, hfr a fun h => ha (.inl h)]
  have hst := env.stat_le_stack
  rcases hw with h | h | h | h | ⟨g0, hg0, hgm⟩
  · subst h; exact .inl ⟨hx10.1, by omega⟩
  · subst h
    have : (regs .x10 + 8).toNat = (regs .x10).toNat + 8 := toNat_add_ofNat (k := 8) (by omega)
    exact .inl ⟨by omega, by omega⟩
  · subst h
    have : (regs .x10 + 16).toNat = (regs .x10).toNat + 16 := toNat_add_ofNat (k := 16) (by omega)
    exact .inl ⟨by omega, by omega⟩
  · rw [hx11] at h; subst h
    refine .inr (.inr (.inl ?_))
    rw [hae]; exact ⟨by decide, by decide⟩
  · have hk := hA.1.2.2.1.hole g0 hg0
    rw [hb, ht] at hk
    simp only [Hole.Mem, Hole.stop] at hgm hk
    exact .inr (.inr (.inr ⟨by omega, by omega, fun ⟨b, hbl, _, hbm⟩ =>
      (hA.1.2.2.1.hole_live hg0 hbl).not_mem (by simp only [Hole.Mem, Hole.stop]; omega) hbm⟩))

/-- info: 'Rv64mc.ProofF.Keccak.NextWeights.alloc_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alloc_entry

end Rv64mc.ProofF.Keccak.NextWeights

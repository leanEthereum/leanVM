/-
  Rv64mcFaithful.ProofF.Drop.DropGlueVecVecForm.Free

  **A drop site's free**, on the image's allocator (`env.alloc = AllocEnv.image`): the call
  `deallocate(ALLOCATOR + 8, ptr, 8, size)` of a block `b` in use, through `DeallocSpecTC`, then the inlined
  `used -= a1`. From the ghost allocator `h` in memory with the blocks `lv` in use, the call's precondition holds
  (`deallocPreC_of_allocAt`), and after the call and the store the allocator is in memory with `lv.erase b` in use
  (`free_step`): `deallocate`'s `none` (its panics) is ruled out by `b ∈ lv`. Every word the two change is on the
  stack below the call, in the allocator's static, or in the heap outside every block still in use.

  ## Main results

  * `canon_nodup`: the blocks in use are distinct
  * `holesAt_congr`: the hole list reads the same where one word off it changes
  * `free_step`
-/

import Rv64mcFaithful.ProofF.Drop.DropGlueVecVecFormDefs
import Rv64mc.CoreH.Tactic

namespace Rv64mc.ProofF.Drop.VecVecForm

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Alloc.Hyps

/-- The allocator's static, `used` its first word. -/
abbrev allocA : Word := 0xa0002008#64

/-- **The blocks in use are distinct**: they are pairwise disjoint and at least a header each. -/
theorem canon_nodup {l : HoleList} {live : List Hole} (hc : Canon l live) : live.Nodup := by
  have hd := (List.pairwise_append.1 hc.disj).2.1
  refine hd.imp_of_mem fun {a b} ha _ hab he => ?_
  subst he
  have := (hc.block a ha).1
  simp only [Disj, Hole.stop, minSize] at hab this; omega

/-- `HolesAt` reads the same where only the word at `X`, which it does not read, changes. -/
theorem holesAt_congr {mem mem' : Nat → Nat} {so no X : Nat} (hm : ∀ x, x < 2 ^ 64 → x ≠ X → mem' x = mem x) :
    ∀ {f : Nat} {hs : List Hole}, f < 2 ^ 64 → f ≠ X →
      (∀ g ∈ hs, g.addr + so < 2 ^ 64 ∧ g.addr + so ≠ X ∧ g.addr + no < 2 ^ 64 ∧ g.addr + no ≠ X) →
      HolesAt mem so no f hs → HolesAt mem' so no f hs
  | f, [], hf, hf', _, h => by simp only [HolesAt] at h ⊢; rw [hm f hf hf']; exact h
  | f, g :: t, hf, hf', hg, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have := hg g (by simp)
    exact ⟨by rw [hm f hf hf']; exact h1, by rw [hm _ this.1 this.2.1]; exact h2,
      holesAt_congr hm this.2.2.1 this.2.2.2 (fun g' hg' => hg g' (by simp [hg'])) h3⟩

/-- **Where `deallocate` writes**, freeing `b ∈ lv`: its stack, `first.next`, or heap bytes outside every block of
`lv.erase b` (the holes before, `b`, the holes after). -/
theorem dw_cases {env : EnvH} {h : LHeap} {lv : List Hole} {b : Hole} {regs : Reg → Word} {M : MachineState}
    {l' : HoleList} (hg : GhostOk env.alloc h lv) (hb : b ∈ lv) (hx11 : (regs .x11).toNat = b.addr)
    (hx13 : alignSize (regs .x13).toNat = b.size) (hl : h.list.deallocate b.addr b.size = some l')
    (hg' : GhostOk env.alloc ⟨l', h.used - b.size⟩ (lv.erase b)) {a : Word}
    (hw : DeallocW env h.list regs M a) :
    (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) ∨ a = regs .x10 + 8 ∨
      (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ c ∈ lv.erase b, ¬ c.Mem a.toNat) := by
  obtain ⟨hbot, htop, hc, -⟩ := hg
  obtain ⟨hbot', htop', hc', -⟩ := hg'
  simp only at hbot' htop' hc'
  have hnd := canon_nodup hc
  rcases hw with hw | hw | ⟨g, hg, hm⟩ | hm | ⟨l'', hl'', g, hg, hm⟩
  · exact .inl hw
  · exact .inr (.inl hw)
  · have := hc.hole g hg
    simp only [Hole.Mem, Hole.stop] at hm this
    refine .inr (.inr ⟨by omega, by omega, fun c hcm => ?_⟩)
    exact (hc.hole_live hg (List.mem_of_mem_erase hcm)).not_mem (by simp only [Hole.Mem, Hole.stop]; omega)
  · have hf : freed regs = b := by unfold freed; rw [hx11, hx13]
    rw [hf] at hm
    have := hc.block b hb
    simp only [Hole.Mem, Hole.stop] at hm this
    refine .inr (.inr ⟨by omega, by omega, fun c hcm hcx => ?_⟩)
    obtain ⟨hne, hcl⟩ := (hnd.mem_erase_iff).1 hcm
    exact hne (hc.eq_of_mem (List.mem_append_right _ hcl) (List.mem_append_right _ hb) hcx
      (by simp only [Hole.Mem, Hole.stop]; omega))
  · rw [hx11, hx13, hl] at hl''
    cases hl''
    have := hc'.hole g hg
    simp only [Hole.Mem, Hole.stop] at hm this
    refine .inr (.inr ⟨by omega, by omega, fun c hcm => ?_⟩)
    exact (hc'.hole_live hg hcm).not_mem (by simp only [Hole.Mem, Hole.stop]; omega)

/-- **A drop site's free and its `used` update**: the allocator in memory without `b`, and every word changed on the
stack below the call, in the allocator's static, or in the heap outside every block still in use. -/
theorem free_step {env : EnvH} (hae : env.alloc = AllocEnv.image) {M m1 : MachineState} {h : LHeap}
    {lv : List Hole} {b : Hole} {regs r1 : Reg → Word}
    (hat : AllocAt env.alloc M h lv) (hb : b ∈ lv) (hx10 : regs .x10 = 0xa0002010#64)
    (hx11 : (regs .x11).toNat = b.addr) (hx13 : alignSize (regs .x13).toNat = b.size)
    (hf : ∀ a, ¬ DeallocW env h.list regs M a → m1.getMem a = M.getMem a)
    (hpost : DeallocPost h.list regs M r1 m1) :
    (∃ h', AllocAt env.alloc (m1.setMem allocA (m1.getMem allocA - r1 .x11)) h' (lv.erase b)) ∧
      ∀ a, (m1.setMem allocA (m1.getMem allocA - r1 .x11)).getMem a ≠ M.getMem a →
        (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) ∨
        (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∨
        (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ c ∈ lv.erase b, ¬ c.Mem a.toNat) := by
  have hg := hat.1
  obtain ⟨h', hd, hg', -⟩ := ghost_dealloc_raw (τ := 0) (own := [b]) (s₀ := (regs .x13).toNat) hg
    (List.mem_singleton_self b) (fun c hc => (List.mem_singleton.1 hc) ▸ hb) hx13
  unfold LHeap.dealloc at hd
  obtain ⟨l', hl, rfl⟩ := Option.map_eq_some_iff.1 hd
  rw [hx13] at hl hg'
  have hpost' := hpost
  unfold DeallocPost at hpost'
  rw [hx11, hx13, hl] at hpost'
  obtain ⟨hH, -, hr11⟩ := hpost'
  have hsl := env.stat_le_stack
  have hsl2 := env.stackLimit.isLt
  have hbu : b.size ≤ h.used := by
    rw [hg.2.2.2]; exact List.le_sum_of_mem (List.mem_map_of_mem hb)
  -- the words `deallocate` writes
  have hcases := fun a (hw : DeallocW env h.list regs M a) => dw_cases hg hb hx11 hx13 hl hg' hw
  rw [hae] at hcases hsl
  simp only [AllocEnv.image] at hcases hsl
  have hx108 : regs .x10 + 8 = 0xa0002018#64 := by rw [hx10]; rfl
  -- a word of the allocator's static other than `first.next` is kept by the call
  have hkeep : ∀ x, 0xa0002008 ≤ x → x < 0xa0002038 → x ≠ 0xa0002018 →
      m1.getMem (BitVec.ofNat 64 x) = M.getMem (BitVec.ofNat 64 x) := fun x h1 h2 h3 => hf _ fun hw => by
    have hx : (BitVec.ofNat 64 x).toNat = x := by rw [BitVec.toNat_ofNat]; omega
    rcases hcases _ hw with hw | hw | hw
    · rw [hx] at hw; omega
    · rw [hx108] at hw; exact h3 (by rw [← hx, hw]; rfl)
    · rw [hx] at hw; omega
  obtain ⟨hgo, h8, h40, h24, h32, h0, hHs⟩ := hat
  rw [hae] at h8 h40 h24 h32 h0 hHs ⊢
  simp only [AllocEnv.image] at h8 h40 h24 h32 h0 hHs ⊢
  have hm1 : memNat m1 0xa0002008 = h.used := by
    unfold memNat at h0 ⊢; rw [hkeep _ (by omega) (by omega) (by omega)]; exact h0
  have hne : ∀ x, x < 2 ^ 64 → x ≠ 0xa0002008 →
      memNat (m1.setMem allocA (m1.getMem allocA - r1 .x11)) x = memNat m1 x := fun x hx hx' =>
    memNat_setMem_ne hx (by simpa using hx')
  have hk : ∀ x, 0xa0002008 < x → x < 0xa0002038 → x ≠ 0xa0002018 →
      memNat (m1.setMem allocA (m1.getMem allocA - r1 .x11)) x = memNat M x := fun x h1 h2 h3 => by
    rw [hne x (by omega) (by omega)]; unfold memNat; rw [hkeep x (by omega) h2 h3]
  have hgi := hg'
  rw [hae] at hgi
  refine ⟨⟨_, hgi, by rw [hk (2684362760 + 8) (by omega) (by omega) (by omega)]; exact h8,
    by rw [hk (2684362760 + 40) (by omega) (by omega) (by omega)]; exact h40,
    by rw [hk (2684362760 + 24) (by omega) (by omega) (by omega)]; exact h24,
    by rw [hk (2684362760 + 32) (by omega) (by omega) (by omega)]; exact h32, ?_, ?_⟩, ?_⟩
  · rw [memNat_setMem_eq (by rfl), BitVec.toNat_sub, hr11]
    unfold memNat at hm1
    have : (m1.getMem allocA).toNat = h.used := hm1
    rw [this]
    have hlt : h.used < 2 ^ 64 := this ▸ (m1.getMem allocA).isLt
    show (2 ^ 64 - b.size + h.used) % 2 ^ 64 = h.used - b.size
    omega
  · have hx10n : (regs .x10).toNat + 8 = 0xa0002008 + 16 := by rw [hx10]; rfl
    rw [hx10n] at hH
    refine holesAt_congr (X := 0xa0002008) (f := 2684362760 + 16) (fun x hx hx' => hne x hx hx') (by omega)
      (by omega) (fun g hg => ?_) hH
    have := hgi.2.2.1.hole g hg
    have ht : l'.top = 0x78000000 := by have := hgi.2.1; simpa [AllocEnv.image] using this
    dsimp only at this ⊢; simp only [Hole.stop] at this; omega
  · intro a ha
    by_cases hA : a = allocA
    · subst hA; exact .inr (.inl ⟨by decide, by decide⟩)
    rw [MachineState.getMem_setMem_ne hA] at ha
    have hw : DeallocW env h.list regs M a := by_contra fun hw => ha (hf a hw)
    rcases hcases a hw with hw | hw | hw
    · exact .inl hw
    · rw [hw, hx108]; exact .inr (.inl ⟨by decide, by decide⟩)
    · exact .inr (.inr hw)

/-- info: 'Rv64mc.ProofF.Drop.VecVecForm.free_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms free_step

/-- info: 'Rv64mc.ProofF.Drop.VecVecForm.dw_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dw_cases

end Rv64mc.ProofF.Drop.VecVecForm

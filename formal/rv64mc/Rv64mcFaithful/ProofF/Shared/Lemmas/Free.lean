/-
  Rv64mcFaithful.ProofF.Shared.Lemmas.Free

  **Freeing blocks in use on the image's allocator, for any caller** (`env.alloc = AllocEnv.image`): the call
  `deallocate(ALLOCATOR + 8, ptr, 8, size)` of a block `b` in use, through `DeallocSpecTC`, then the inlined
  `used -= a1` (`free_step`: the allocator in memory without `b`; `deallocate`'s `none`, its panics, ruled out by
  `b ∈ lv`); the heap's state of a function that frees blocks it owns (`HS`: the blocks still to free, the blocks in
  use at the end, every word of a block in use as at the entry) and one free on it (`hs_next`); and the two
  composed for a caller's frame (`free_site`). First written for the drop of `Vec<Vec<Form>>`
  (`Drop/DropGlueVecVecForm`), which uses them, as does `E::sum<Chain>`.

  ## Main definitions

  * `allocA`, `Wr`, `HS`, `FreePre`

  ## Main results

  * `holesAt_one`, `dw_cases`, `free_step`
  * `hs_next`, `hs_read`, `hs_post`, `hs_block`, `freePre_intro`, `free_contract`
  * `free_site`
-/

import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mc.CoreH.Tactic
import Rv64mcFaithful.ProofF.Heap.Step

namespace Rv64mc.ProofF.Shared

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Alloc.Hyps Rv64mc.ProofF.Alloc.Deallocate

/-- The allocator's static, `used` its first word. -/
abbrev allocA : Word := 0xa0002008#64

/-- `HolesAt` reads the same where only the word at `X`, which it does not read, changes. -/
theorem holesAt_one {mem mem' : Nat → Nat} {so no X : Nat} (hm : ∀ x, x < 2 ^ 64 → x ≠ X → mem' x = mem x) :
    ∀ {f : Nat} {hs : List Hole}, f < 2 ^ 64 → f ≠ X →
      (∀ g ∈ hs, g.addr + so < 2 ^ 64 ∧ g.addr + so ≠ X ∧ g.addr + no < 2 ^ 64 ∧ g.addr + no ≠ X) →
      HolesAt mem so no f hs → HolesAt mem' so no f hs
  | f, [], hf, hf', _, h => by simp only [HolesAt] at h ⊢; rw [hm f hf hf']; exact h
  | f, g :: t, hf, hf', hg, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have := hg g (by simp)
    exact ⟨by rw [hm f hf hf']; exact h1, by rw [hm _ this.1 this.2.1]; exact h2,
      holesAt_one hm this.2.2.1 this.2.2.2 (fun g' hg' => hg g' (by simp [hg'])) h3⟩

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
    refine holesAt_one (X := 0xa0002008) (f := 2684362760 + 16) (fun x hx hx' => hne x hx hx') (by omega)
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

/-- The contract's write set, from the entry's stack top `top`. -/
def Wr (env : EnvH) (top : Word) (live own : List Hole) : Word → Prop :=
  MayWriteH env.stackLimit env.alloc live own top fun _ => False

/-- **The heap's state**: the allocator in memory with `lv` in use, `rem` still to free, `fin` in use at the end,
the unowned blocks in use, the words of the blocks in use as at `m0`. -/
def HS (env : EnvH) (live own : List Hole) (m0 M : MachineState) (rem fin : List Hole) : Prop :=
  ∃ h lv, AllocAt env.alloc M h lv ∧ rem.Nodup ∧ (∀ b ∈ rem, b ∈ lv ∧ b ∈ own) ∧ lv.diff rem = fin ∧
    (∀ c ∈ live, c ∉ own → c ∈ lv) ∧ ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m0.getMem a

variable {env : EnvH} {live own : List Hole} {m0 : MachineState}

/-- **One free**: from `free_step`'s two facts for the head `b` of `rem`, the heap's state without it, and every
word changed in the contract's write set (below `sp ≤ top`). -/
theorem hs_next {M M' : MachineState} {h : LHeap} {lv : List Hole} {b : Hole} {rem fin : List Hole}
    {sp top : Word} (hsp : sp.toNat ≤ top.toNat) (hat : AllocAt env.alloc M h lv) (hn : (b :: rem).Nodup)
    (hin : ∀ c ∈ b :: rem, c ∈ lv ∧ c ∈ own) (hd : lv.diff (b :: rem) = fin)
    (hlo : ∀ c ∈ live, c ∉ own → c ∈ lv)
    (hk : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m0.getMem a)
    (hA : ∃ h', AllocAt env.alloc M' h' (lv.erase b))
    (hw : ∀ a, M'.getMem a ≠ M.getMem a →
      (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat) ∨
      (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∨
      (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ c ∈ lv.erase b, ¬ c.Mem a.toNat)) :
    HS env live own m0 M' rem fin ∧ ∀ a, ¬ Wr env top live own a → M'.getMem a = M.getMem a := by
  have hbo := (hin b (by simp)).2
  have hnd := canon_nodup hat.1.2.2.1
  have hlay := env.layout
  have hok := env.alloc_ok
  unfold AllocEnv.Ok at hok
  have hcb : ∀ c ∈ lv, c ∈ lv.erase b ∨ c = b := fun c hc => by
    by_cases e : c = b
    · exact .inr e
    · exact .inl ((List.mem_erase_of_ne e).2 hc)
  refine ⟨⟨_, _, hA.choose_spec, (List.nodup_cons.1 hn).2, fun c hc => ?_, ?_, fun c hc hco => ?_,
    fun c hc a ha => ?_⟩, fun a ha => ?_⟩
  · have hcb' : c ≠ b := fun e => (List.nodup_cons.1 hn).1 (e ▸ hc)
    obtain ⟨h1, h2⟩ := hin c (List.mem_cons_of_mem _ hc)
    exact ⟨(List.mem_erase_of_ne hcb').2 h1, h2⟩
  · rw [← hd, List.diff_cons]
  · exact (List.mem_erase_of_ne fun e => hco (by rw [e]; exact hbo)).2 (hlo c hc hco)
  · have hcl := List.mem_of_mem_erase hc
    rw [← hk c hcl a ha]
    by_contra hne
    have hb := hat.1.2.2.1.block c hcl
    have e1 := hat.1.1
    have e2 := hat.1.2.1
    simp only [Hole.Mem, Hole.stop] at ha hb
    rcases hw a hne with h | h | ⟨-, -, h⟩
    · omega
    · omega
    · exact h c hc (by simp only [Hole.Mem, Hole.stop]; omega)
  · by_contra hne
    refine ha ?_
    rcases hw a hne with h | h | ⟨h1, h2, h3⟩
    · exact .inl ⟨h.1, by omega⟩
    · exact .inr (.inr (.inl h))
    · refine .inr (.inr (.inr ⟨h1, h2, fun ⟨c, hc, hco, hm⟩ => h3 c ?_ hm⟩))
      exact (List.mem_erase_of_ne fun e => hco (by rw [e]; exact hbo)).2 (hlo c hc hco)

/-- **A word of a block in use reads as at the entry.** -/
theorem hs_read {M : MachineState} {rem fin : List Hole} (hH : HS env live own m0 M rem fin) {c : Hole}
    (hc : c ∈ rem) {a : Word} (ha : c.Mem a.toNat) : M.getMem a = m0.getMem a := by
  obtain ⟨_, lv, -, -, hin, -, -, hk⟩ := hH
  exact hk c (hin c hc).1 a ha

/-- **The heap's state with nothing left to free is the contract's post** at drift `0`. -/
theorem hs_post {M : MachineState} {B : List Hole} {τ : Nat} (hlive : live.Nodup)
    (hH : HS env live own m0 M [] (live.diff B)) :
    HeapPost env.alloc live own τ 0 (fun live' => live' = live.diff B ∧ ∀ b ∈ B, b ∉ live') M := by
  obtain ⟨h, lv, hat, -, -, hd, hlo, -⟩ := hH
  rw [List.diff_nil] at hd
  subst hd
  refine ⟨h, _, hat, ⟨fun c hc hco => hlo c hc hco, fun c hc hcl => absurd ?_ hcl⟩, rfl, fun b hb hb' => ?_⟩
  · exact ((hlive.mem_sdiff_iff).1 hc).1
  · exact ((hlive.mem_sdiff_iff).1 hb').2 hb

/-- **A free of a block in use**, `deallocate`'s precondition at a drop site: the ghost allocator in memory, the
block `b` in use, `self` the static's `HoleList`, `b`'s address, alignment 8, a size whose `alignSize` is `b`'s.
Irreducible, so that the executor leaves it whole at a call. -/
@[irreducible] def FreePre (env : EnvH) (h : LHeap) (lv : List Hole) (b : Hole) (regs : Reg → Word)
    (m : MachineState) : Prop :=
  AllocAt env.alloc m h lv ∧ b ∈ lv ∧ regs .x10 = 0xa0002010#64 ∧ (regs .x11).toNat = b.addr ∧
    regs .x12 = 8#64 ∧ alignSize (regs .x13).toNat = b.size

theorem freePre_intro {h : LHeap} {lv : List Hole} {b : Hole} {regs : Reg → Word} {m : MachineState}
    (hat : AllocAt env.alloc m h lv) (hb : b ∈ lv) (h10 : regs .x10 = 0xa0002010#64)
    (h11 : (regs .x11).toNat = b.addr) (h12 : regs .x12 = 8#64) (h13 : alignSize (regs .x13).toNat = b.size) :
    FreePre env h lv b regs m := by
  unfold FreePre; exact ⟨hat, hb, h10, h11, h12, h13⟩

/-- **`deallocate` at a free of a block in use never stops** (`ghost_dealloc_raw`): `DeallocSpecTC` with
`FreePre`. -/
theorem free_contract {p : Lprog (Op Reg) Reg} {f needD : Nat} (hae : env.alloc = AllocEnv.image)
    (hD : DeallocSpecTC env p f needD) (h : LHeap) (lv : List Hole) (b : Hole) :
    HoldsTH env p f needD (FreePre env h lv b) (DeallocPost h.list) (DeallocW env h.list) := by
  refine HoldsTH.of_forall (X := Unit) (fun _ => hD h.list) fun _ regs m _ hP => ?_
  unfold FreePre at hP
  obtain ⟨hat, hb, h10, h11, h12, h13⟩ := hP
  refine ⟨(), deallocPreC_of_allocAt hae hat hb (by rw [h10, hae]; rfl) h11 h13 (by rw [h12]; decide),
    fun _ _ h => h, fun _ h => h, fun r' m' hs => ?_⟩
  obtain ⟨_, hd, -⟩ := ghost_dealloc_raw (τ := 0) (own := [b]) (s₀ := (regs .x13).toNat) hat.1
    (List.mem_singleton_self b) (fun c hc => (List.mem_singleton.1 hc) ▸ hb) h13
  unfold LHeap.dealloc at hd
  have hn := hs.2
  rw [h11] at hn
  rw [hn] at hd
  simp at hd


/-- **A block in use lies in the image's heap**, 8-aligned, at least a header. -/
theorem alloc_block_bd {env : EnvH} (hae : env.alloc = AllocEnv.image) {M : MachineState} {g : LHeap}
    {lv : List Hole} (hA : AllocAt env.alloc M g lv) {b : Hole} (hb : b ∈ lv) :
    0x20000000 ≤ b.addr ∧ b.addr + b.size ≤ 0x78000000 ∧ 16 ≤ b.size ∧ b.addr % 8 = 0 := by
  have hk := hA.1.2.2.1.block b hb
  have hbot := hA.1.1
  have htp := hA.1.2.1
  rw [hae] at hbot htp
  simp only [AllocEnv.image, Hole.stop, minSize] at hbot htp hk
  omega

/-- **A block to free lies in the heap**, 8-aligned, at least a header. -/
theorem hs_block (hae : env.alloc = AllocEnv.image) {M : MachineState} {rem fin : List Hole}
    (hH : HS env live own m0 M rem fin) {b : Hole} (hb : b ∈ rem) :
    0x20000000 ≤ b.addr ∧ b.addr + b.size ≤ 0x78000000 ∧ 16 ≤ b.size ∧ b.addr % 8 = 0 :=
  let ⟨_, _, hat, _, hin, _⟩ := hH
  alloc_block_bd hae hat (hin b hb).1

/-- **A free site**: from the heap's state with `b` next to free (given by its parts, the ghost `h` and `lv` those of
the call's `FreePre`) and `deallocate`'s post, after the `used` update the heap's state without `b`, every word
outside the write set or at and above the call's `sp` kept, the static data and the code map kept. -/
theorem free_site (hae : env.alloc = AllocEnv.image) {M m1 : MachineState} {h : LHeap} {lv : List Hole} {b : Hole}
    {rem fin : List Hole} {regsC r1 : Reg → Word}
    {sp top : Word} (hC2 : regsC .x2 = sp) (hsl : env.stackLimit.toNat ≤ sp.toNat) (hsp : sp.toNat ≤ top.toNat)
    (hat : AllocAt env.alloc M h lv) (hn : (b :: rem).Nodup) (hin : ∀ c ∈ b :: rem, c ∈ lv ∧ c ∈ own)
    (hd : lv.diff (b :: rem) = fin) (hlo : ∀ c ∈ live, c ∉ own → c ∈ lv)
    (hkp : ∀ c ∈ lv, ∀ a : Word, c.Mem a.toNat → M.getMem a = m0.getMem a)
    (h10 : regsC .x10 = 0xa0002010#64) (h11 : (regsC .x11).toNat = b.addr)
    (h13 : alignSize (regsC .x13).toNat = b.size)
    (hf : ∀ a, ¬ DeallocW env h.list regsC M a → m1.getMem a = M.getMem a)
    (hpost : DeallocPost h.list regsC M r1 m1) (hS1 : env.Static m1) (hc1 : m1.code = M.code) :
    HS env live own m0 (m1.setMem allocA (m1.getMem allocA - r1 .x11)) rem fin ∧
      FrameW (Wr env top live own) M (m1.setMem allocA (m1.getMem allocA - r1 .x11)) ∧
      (∀ a : Word, sp ≤ a → (m1.setMem allocA (m1.getMem allocA - r1 .x11)).getMem a = M.getMem a) ∧
      env.Static (m1.setMem allocA (m1.getMem allocA - r1 .x11)) ∧
      (m1.setMem allocA (m1.getMem allocA - r1 .x11)).code = M.code := by
  have hb : b ∈ lv := (hin b (by simp)).1
  obtain ⟨hA, hw⟩ := free_step hae hat hb h10 h11 h13 hf hpost
  rw [hC2] at hw
  obtain ⟨hHS, hWr⟩ := hs_next hsp hat hn hin hd hlo hkp hA hw
  have hsl' := env.stat_le_stack
  have hlay := env.layout
  have hok := env.alloc_ok
  unfold AllocEnv.Ok at hok
  rw [hae] at hsl' hok hlay
  simp only [AllocEnv.image] at hsl' hok hlay
  refine ⟨hHS, hWr, fun a ha => ?_, env.static_setMem hS1 ?_, by rw [MachineState.code_setMem, hc1]⟩
  · rw [BitVec.le_def] at ha
    by_contra hne
    have := hw a hne
    rw [hae] at this
    simp only [AllocEnv.image] at this
    rcases this with h | h | h <;> omega
  · have : allocA.toNat = 2684362760 := rfl
    rw [this]; omega

end Rv64mc.ProofF.Shared

/-- info: 'Rv64mc.ProofF.Shared.dw_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.dw_cases

/-- info: 'Rv64mc.ProofF.Shared.free_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.free_step

/-- info: 'Rv64mc.ProofF.Shared.hs_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.hs_next

/-- info: 'Rv64mc.ProofF.Shared.hs_post' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.hs_post

/-- info: 'Rv64mc.ProofF.Shared.free_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.free_contract

/-- info: 'Rv64mc.ProofF.Shared.free_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.Shared.free_site

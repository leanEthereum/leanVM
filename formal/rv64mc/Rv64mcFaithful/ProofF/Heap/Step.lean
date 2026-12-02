/-
  Rv64mcFaithful.ProofF.Heap.Step

  **The inlined allocator steps**, shared by every machine proof of the faithful image. The image inlines
  `GlobalAlloc::alloc` and `dealloc` everywhere: a call site calls `HoleList::allocate_first_fit` or
  `HoleList::deallocate` itself and updates `used` in its own code. This module takes the callee's contract post as
  it is stated (`AffPost`, `DeallocPost`) and the caller's `used` store, and gives the ghost allocator after them.

  **Memory and the ghost.** `AllocAt` is kept by a frame missing the allocator's static and the heap
  (`allocAt_keep`) or missing the static and the holes (`allocAt_keep'`, a store into a block in use); `HolesAt`
  reads only `first.next` and the holes' headers (`holesAt_congr`).

  **The two steps on the model's terms**: `alloc_step` (the new headers for `firstFit`'s step, the statics kept, then
  `used` raised) and `dealloc_step` (the same for `deallocate`).

  **The two steps on the callees' posts** (`alloc_site`, `alloc_site_err`, `dealloc_site`): from the caller's
  `AllocAt`, the callee's frame and post, and the store `used ± size`, the ghost allocator of `galloc`'s or
  `deallocate`'s result in memory, and a frame over `StepW`: the call's stack below `sp`, the allocator's static, and
  the heap outside the blocks in use before the step. `StepW.heapW` puts that frame into a caller's `HeapW`.

  **Offsets.** The callee contracts read the image's offsets (`Hole`'s `size` at 0, `next` at 8, `first.next` at
  `self + 8`), so the site lemmas take `Offs env.alloc`, which `AllocEnv.image` meets (`offs_image`).

  ## Main definitions

  * `Offs`, `StepW`

  ## Main results

  * `toNat_neg`, `holesAt_congr`, `memNat_keep`, `memNat_word`, `allocAt_keep`, `allocAt_keep'`, `holesOk_of_canon`,
    `canon_nodup`, `hole_free`
  * `alloc_step`, `dealloc_step`
  * `alloc_site`, `alloc_site_err`, `galloc_none_not_room`, `dealloc_site`, `deallocStop_false`
  * `StepW.heapW`, `StepW.mono`
-/

import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mcFaithful.ProofF.Heap.Used
import Rv64mc.CoreH.Tactic

namespace Rv64mc.ProofF.Heap

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Alloc.AllocateFirstFit (HolesOk AffPost AffW)
open Rv64mc.ProofF.Alloc.Hyps (DeallocPost DeallocW DeallocStop freed galloc_some)

/-- `t - k` as a number, `c` the word `-k`. -/
theorem toNat_neg {t c : Word} {k : Nat} (hc : c.toNat + k = 2 ^ 64) (hk : k ≤ t.toNat) :
    (t + c).toNat = t.toNat - k := by
  rw [BitVec.toNat_add]; omega

/-! ## Offsets -/

/-- The image's offsets of the allocator's fields and of `Hole`'s (`AllocEnv.image`'s). -/
def Offs (ae : AllocEnv) : Prop :=
  ae.sizeOff = 0 ∧ ae.nextOff = 8 ∧ ae.firstSizeOff = 8 ∧ ae.firstNextOff = 16 ∧ ae.bottomOff = 24 ∧
    ae.topOff = 32 ∧ ae.pendingOff = 40 ∧ ae.usedOff = 0

theorem offs_image : Offs AllocEnv.image := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem offs_of_image {ae : AllocEnv} (h : ae = AllocEnv.image) : Offs ae := h ▸ offs_image

/-! ## Memory reads -/

/-- `HolesAt` reads `firstNext` and each hole's two header words only. -/
theorem holesAt_congr {mem mem' : Nat → Nat} {so no : Nat} :
    ∀ {f : Nat} {hs : List Hole}, HolesAt mem so no f hs → mem' f = mem f →
      (∀ h ∈ hs, mem' (h.addr + so) = mem (h.addr + so) ∧ mem' (h.addr + no) = mem (h.addr + no)) →
      HolesAt mem' so no f hs
  | _, [], h, hf, _ => by simp only [HolesAt] at h ⊢; rw [hf, h]
  | _, g :: t, h, hf, hk => by
    obtain ⟨ha, hs, ht⟩ := h
    have hg := hk g (by simp)
    refine ⟨by rw [hf, ha], by rw [hg.1, hs], holesAt_congr ht (by rw [hg.2]) fun x hx => hk x (by simp [hx])⟩

/-- `memNat` of a word kept by a frame, at an address outside the write set. -/
theorem memNat_keep {W : Word → Prop} {m m' : MachineState} (h : FrameW W m m') {x : Nat}
    (hw : ¬ W (BitVec.ofNat 64 x)) : memNat m' x = memNat m x := by
  unfold memNat; rw [h _ hw]

/-- `memNat` at a word's value. -/
theorem memNat_word {m : MachineState} {a : Word} {x : Nat} (h : a.toNat = x) : memNat m x = (m.getMem a).toNat := by
  subst h; unfold memNat; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The ghost allocator kept -/

/-- **The allocator in memory is kept by a write set missing its static and the heap.** -/
theorem allocAt_keep {env : EnvH} {W : Word → Prop} {m m' : MachineState} {h : LHeap} {live : List Hole}
    (hA : AllocAt env.alloc m h live) (hf : FrameW W m m')
    (hW : ∀ a : Word, W a → ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
      ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top)) :
    AllocAt env.alloc m' h live := by
  obtain ⟨hg, h1, h2, h3, h4, h5, h6⟩ := hA
  have hst := env.stat_le_stack
  have hsl := env.stackLimit.isLt
  have hl := env.layout
  have hsl' := env.staticLo.isLt
  have hin : ∀ x, x < 2 ^ 64 → (env.alloc.heap ≤ x ∧ x < env.alloc.heap + env.alloc.statSize) ∨
      (env.alloc.bottom ≤ x ∧ x < env.alloc.top) → memNat m' x = memNat m x := fun x hx hr =>
    memNat_keep hf fun hw => by
      have := hW _ hw
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
      omega
  obtain ⟨-, -, hfo, -, -, -, hsz, hnz, -⟩ := env.alloc_fields
  have fo : ∀ o ∈ [env.alloc.firstSizeOff, env.alloc.firstNextOff, env.alloc.bottomOff, env.alloc.topOff,
      env.alloc.pendingOff, env.alloc.usedOff], memNat m' (env.alloc.heap + o) = memNat m (env.alloc.heap + o) :=
    fun o ho => hin _ (by have := hfo o ho; omega) (.inl (by have := hfo o ho; omega))
  refine ⟨hg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fo _ (by simp)]; exact h1
  · rw [fo _ (by simp)]; exact h2
  · rw [fo _ (by simp)]; exact h3
  · rw [fo _ (by simp)]; exact h4
  · rw [fo _ (by simp)]; exact h5
  · refine holesAt_congr h6 (fo _ (by simp)) fun g hgm => ?_
    have hk := hg.2.2.1.hole g hgm
    have hb := hg.1
    have ht := hg.2.1
    simp only [Hole.stop, minSize] at hk
    exact ⟨hin _ (by omega) (.inr (by omega)), hin _ (by omega) (.inr (by omega))⟩

/-- **The allocator kept by writes missing its static and its holes** (a store into a block in use). -/
theorem allocAt_keep' {env : EnvH} {W : Word → Prop} {m m' : MachineState} {h : LHeap} {live : List Hole}
    (hA : AllocAt env.alloc m h live) (hf : FrameW W m m')
    (hW : ∀ a : Word, W a → ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
      ∀ g ∈ h.list.holes, ¬ g.Mem a.toNat) :
    AllocAt env.alloc m' h live := by
  obtain ⟨hg, h1, h2, h3, h4, h5, h6⟩ := hA
  have hst := env.stat_le_stack
  have hsl := env.stackLimit.isLt
  have hly := env.layout
  have hlo := env.staticLo.isLt
  obtain ⟨-, -, hfo, -, -, -, hsz, hnz, -⟩ := env.alloc_fields
  have fo : ∀ o ∈ [env.alloc.firstSizeOff, env.alloc.firstNextOff, env.alloc.bottomOff, env.alloc.topOff,
      env.alloc.pendingOff, env.alloc.usedOff], memNat m' (env.alloc.heap + o) = memNat m (env.alloc.heap + o) :=
    fun o ho => memNat_keep hf fun hw => by
      have := (hW _ hw).1
      have := hfo o ho
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at *
      omega
  refine ⟨hg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fo _ (by simp)]; exact h1
  · rw [fo _ (by simp)]; exact h2
  · rw [fo _ (by simp)]; exact h3
  · rw [fo _ (by simp)]; exact h4
  · rw [fo _ (by simp)]; exact h5
  · refine holesAt_congr h6 (fo _ (by simp)) fun g hgm => ?_
    have hk := hg.2.2.1.hole g hgm
    have ht := hg.2.1
    simp only [Hole.stop, minSize] at hk
    have hin : ∀ k, k < 16 → memNat m' (g.addr + k) = memNat m (g.addr + k) := fun k hk' =>
      memNat_keep hf fun hw => by
        have := (hW _ hw).2 g hgm
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
        exact this ⟨by omega, by simp only [Hole.stop]; omega⟩
    exact ⟨hin _ (by omega), hin _ (by omega)⟩

/-- **`allocate_first_fit`'s hole shape from `Canon`.** -/
theorem holesOk_of_canon {l : HoleList} {live : List Hole} (hc : Canon l live) :
    HolesOk l.bottom l.top l.holes := by
  refine ⟨fun g hg => ?_, (List.pairwise_append.1 hc.disj).1⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc.hole g hg
  exact ⟨by omega, h1, by omega, h4, h5⟩

/-- **The blocks in use are distinct**: they are pairwise disjoint and at least a header each. -/
theorem canon_nodup {l : HoleList} {live : List Hole} (hc : Canon l live) : live.Nodup := by
  have hd := (List.pairwise_append.1 hc.disj).2.1
  refine hd.imp_of_mem fun {a b} ha _ hab he => ?_
  subst he
  have := (hc.block a ha).1
  simp only [Disj, Hole.stop, minSize] at hab this; omega

/-- **A hole's bytes are free**: inside the heap, in no block in use. -/
theorem hole_free {ae : AllocEnv} {h : LHeap} {live : List Hole} (hg : GhostOk ae h live) {g : Hole}
    (hgm : g ∈ h.list.holes) {x : Nat} (hx : g.Mem x) : ae.bottom ≤ x ∧ x < ae.top ∧ ∀ b ∈ live, ¬ b.Mem x := by
  have hk := hg.2.2.1.hole g hgm
  rw [hg.1, hg.2.1] at hk
  simp only [Hole.Mem, Hole.stop] at hx hk
  exact ⟨by omega, by omega, fun b hb => (Canon.hole_live hg.2.2.1 hgm hb).not_mem (by
    simp only [Hole.Mem, Hole.stop]; omega)⟩

/-! ## A step's write set -/

/-- **A step's write set**: the stack below `sp`, the allocator's static, and the heap outside the blocks `lv` in use
before the step (`MayWriteH` owning nothing, writing no `out`). -/
def StepW (env : EnvH) (lv : List Hole) (sp : Word) : Word → Prop :=
  MayWriteH env.stackLimit env.alloc lv [] sp fun _ => False

namespace StepW

variable {env : EnvH} {lv : List Hole} {sp a : Word}

theorem stack (h1 : env.stackLimit.toNat ≤ a.toNat) (h2 : a.toNat < sp.toNat) : StepW env lv sp a :=
  .inl ⟨h1, h2⟩

theorem static (h1 : env.alloc.heap ≤ a.toNat) (h2 : a.toNat < env.alloc.heap + env.alloc.statSize) :
    StepW env lv sp a :=
  .inr (.inr (.inl ⟨h1, h2⟩))

theorem free (h1 : env.alloc.bottom ≤ a.toNat) (h2 : a.toNat < env.alloc.top) (h3 : ∀ b ∈ lv, ¬ b.Mem a.toNat) :
    StepW env lv sp a :=
  .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 b hb hm⟩))

/-- **A later step's write set within an earlier one's**: more blocks in use, a lower stack top. -/
theorem mono {lv' : List Hole} {sp' : Word} (h : StepW env lv' sp' a) (hl : ∀ b ∈ lv, b ∈ lv')
    (hsp : sp'.toNat ≤ sp.toNat) : StepW env lv sp a := by
  rcases h with h | h | h | ⟨h1, h2, hp⟩
  · exact .inl ⟨h.1, by omega⟩
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => hp ⟨b, hl b hb, by simp, hm⟩⟩))

/-- **A step's write set within a heap contract's**, entered from the live set `live` owning `own`: every block it
must keep is still in use (`hl`), and the step's stack is the contract's. -/
theorem heapW {live own : List Hole} {Out : (Reg → Word) → MachineState → Word → Prop} {regs : Reg → Word}
    {m : MachineState} (h : StepW env lv sp a) (hl : ∀ b ∈ live, b ∉ own → b ∈ lv)
    (hsp : sp.toNat ≤ (regs .x2).toNat) : HeapW env live own Out regs m a := by
  rcases h with h | h | h | ⟨h1, h2, hp⟩
  · exact .inl ⟨h.1, by omega⟩
  · exact h.elim
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, hbo, hm⟩ => hp ⟨b, hl b hb hbo, by simp, hm⟩⟩))

/-- A step's write set misses the static data. -/
theorem static_apart (h : StepW env lv sp a) : a.toNat < env.staticLo.toNat ∨ env.staticHi.toNat ≤ a.toNat := by
  have hl := env.layout
  have ho := env.alloc_ok.2.2.2.2
  rcases h with h | h | h | h
  · omega
  · exact h.elim
  · omega
  · omega

end StepW

/-! ## The steps on the model's terms -/

/-- **One allocation, inlined**: `allocate_first_fit`'s headers for `firstFit`'s step, the statics kept, then `used`
raised by the block's size: the allocator in memory with the new block in use, a `PostRel` at its size, the block
fresh, the top at most `τ` plus its size. -/
theorem alloc_step {env : EnvH} {M M1 : MachineState} {h : LHeap} {live own : List Hole} {τ size align p : Nat}
    {hs' : List Hole} {a v : Word} (hA : AllocAt env.alloc M h live) (hτ : h.list.hi ≤ τ) (hal : align ∣ 8)
    (hff : firstFit h.list.holes (alignSize size) align = some (p, hs'))
    (hH : HolesAt (memNat M1) env.alloc.sizeOff env.alloc.nextOff (env.alloc.heap + env.alloc.firstNextOff) hs')
    (hkeep : ∀ o ∈ [env.alloc.firstSizeOff, env.alloc.bottomOff, env.alloc.topOff, env.alloc.pendingOff],
      memNat M1 (env.alloc.heap + o) = memNat M (env.alloc.heap + o))
    (huo : env.alloc.usedOff = 0) (ha : a.toNat = env.alloc.heap) (hv : v.toNat = h.used + alignSize size) :
    AllocAt env.alloc (M1.setMem a v) ⟨{ h.list with holes := hs' }, h.used + alignSize size⟩
      (⟨p, alignSize size⟩ :: live) ∧
      PostRel live own τ (alignSize size) (⟨p, alignSize size⟩ :: live) ∧ (⟨p, alignSize size⟩ : Hole) ∉ live ∧
      ({ h.list with holes := hs' } : HoleList).hi ≤ τ + alignSize size := by
  obtain ⟨hg, h1, h2, h3, h4, -, -⟩ := hA
  have hal' : h.list.allocate size align = some (p, alignSize size, { h.list with holes := hs' }) := by
    unfold HoleList.allocate; rw [hff]; rfl
  have hla : h.alloc size align = some (p, ⟨{ h.list with holes := hs' }, h.used + alignSize size⟩) := by
    unfold LHeap.alloc; rw [hal']; rfl
  obtain ⟨hg', hr, hf⟩ := ghost_alloc_fresh (own := own) hg hτ hal hla
  have hhi := hg.2.2.1.alloc_hi hal hal'
  obtain ⟨-, -, hfo, hnd, -, -, -, -, -⟩ := env.alloc_fields
  obtain ⟨-, -, hok, -, -⟩ := env.alloc_ok
  have hst := env.stat_le_stack
  have hsl := env.stackLimit.isLt
  have hly := env.layout
  have hlo := env.staticLo.isLt
  have hne : ∀ x, x < 2 ^ 64 → x ≠ env.alloc.heap → memNat (M1.setMem a v) x = memNat M1 x := fun x hx hxa =>
    memNat_setMem_ne hx (by rw [ha]; exact hxa)
  have fo : ∀ o ∈ [env.alloc.firstSizeOff, env.alloc.bottomOff, env.alloc.topOff, env.alloc.pendingOff],
      memNat (M1.setMem a v) (env.alloc.heap + o) = memNat M (env.alloc.heap + o) := fun o ho => by
    have ho' : o ∈ [env.alloc.firstSizeOff, env.alloc.firstNextOff, env.alloc.bottomOff, env.alloc.topOff,
        env.alloc.pendingOff, env.alloc.usedOff] := by simp at ho ⊢; omega
    have h8 := hfo o ho'
    have hnu : o ≠ env.alloc.usedOff := by
      intro he; subst he; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at hnd
      simp at ho; omega
    rw [hne _ (by omega) (by omega), hkeep o ho]
  have hpm : ∀ x, x ∈ hs' → x ∈ ({ h.list with holes := hs' } : HoleList).holes := fun _ h => h
  refine ⟨⟨hg', ?_, ?_, ?_, ?_, ?_, ?_⟩, hr, hf, by have := hhi.2; have := hhi.1; omega⟩
  · rw [fo _ (by simp)]; exact h1
  · rw [fo _ (by simp)]; exact h2
  · rw [fo _ (by simp)]; exact h3
  · rw [fo _ (by simp)]; exact h4
  · rw [huo, Nat.add_zero, memNat_setMem_eq ha.symm, hv]
  · have hfn := hfo env.alloc.firstNextOff (by simp)
    have hnu : env.alloc.firstNextOff ≠ env.alloc.usedOff := by
      intro he; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at hnd
      omega
    refine holesAt_congr hH (hne _ (by omega) (by omega)) fun g hgm => ?_
    have hk := hg'.2.2.1.hole g (hpm g hgm)
    have hb := hg'.1
    have ht := hg'.2.1
    obtain ⟨-, -, -, -, -, -, hsz, hnz, -⟩ := env.alloc_fields
    simp only [Hole.stop, minSize] at hk hb ht
    exact ⟨hne _ (by omega) (by omega), hne _ (by omega) (by omega)⟩

/-- **One free, inlined**: `deallocate`'s headers for the model's step, the statics kept, then `used` lowered by the
block's size: the allocator in memory without the block, a `PostRel` at drift `0`. -/
theorem dealloc_step {env : EnvH} {M M1 : MachineState} {h : LHeap} {live own : List Hole} {b : Hole} {τ : Nat}
    {l' : HoleList} {a v : Word} (hA : AllocAt env.alloc M h live) (hb : b ∈ own) (hown : ∀ c ∈ own, c ∈ live)
    (hd : h.list.deallocate b.addr (alignSize b.size) = some l')
    (hH : HolesAt (memNat M1) env.alloc.sizeOff env.alloc.nextOff (env.alloc.heap + env.alloc.firstNextOff) l'.holes)
    (hkeep : ∀ o ∈ [env.alloc.firstSizeOff, env.alloc.bottomOff, env.alloc.topOff, env.alloc.pendingOff],
      memNat M1 (env.alloc.heap + o) = memNat M (env.alloc.heap + o))
    (huo : env.alloc.usedOff = 0) (ha : a.toNat = env.alloc.heap) (hv : v.toNat = h.used - b.size) :
    AllocAt env.alloc (M1.setMem a v) ⟨l', h.used - b.size⟩ (live.erase b) ∧ PostRel live own τ 0 (live.erase b) := by
  obtain ⟨hg, h1, h2, h3, h4, -, -⟩ := hA
  obtain ⟨h', hd', hg', hr⟩ := ghost_dealloc (τ := τ) hg hb hown
  have hk := hg.2.2.1.block b (hown b hb)
  have hal : alignSize b.size = b.size := alignSize_eq hk.2.2.1 hk.1
  unfold LHeap.dealloc at hd'
  rw [hal] at hd hd'
  rw [hd] at hd'
  simp only [Option.map_some, Option.some.injEq] at hd'
  subst hd'
  obtain ⟨-, -, hfo, hnd, -, -, -, -, -⟩ := env.alloc_fields
  obtain ⟨-, -, hok, -, -⟩ := env.alloc_ok
  have hst := env.stat_le_stack
  have hsl := env.stackLimit.isLt
  have hne : ∀ x, x < 2 ^ 64 → x ≠ env.alloc.heap → memNat (M1.setMem a v) x = memNat M1 x := fun x hx hxa =>
    memNat_setMem_ne hx (by rw [ha]; exact hxa)
  have fo : ∀ o ∈ [env.alloc.firstSizeOff, env.alloc.bottomOff, env.alloc.topOff, env.alloc.pendingOff],
      memNat (M1.setMem a v) (env.alloc.heap + o) = memNat M (env.alloc.heap + o) := fun o ho => by
    have ho' : o ∈ [env.alloc.firstSizeOff, env.alloc.firstNextOff, env.alloc.bottomOff, env.alloc.topOff,
        env.alloc.pendingOff, env.alloc.usedOff] := by simp at ho ⊢; omega
    have h8 := hfo o ho'
    have hnu : o ≠ env.alloc.usedOff := by
      intro he; subst he; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at hnd
      simp at ho; omega
    rw [hne _ (by omega) (by omega), hkeep o ho]
  refine ⟨⟨hg', ?_, ?_, ?_, ?_, ?_, ?_⟩, hr⟩
  · rw [fo _ (by simp)]; exact h1
  · rw [fo _ (by simp)]; exact h2
  · rw [fo _ (by simp)]; exact h3
  · rw [fo _ (by simp)]; exact h4
  · rw [huo, Nat.add_zero, memNat_setMem_eq ha.symm, hv]
  · have hfn := hfo env.alloc.firstNextOff (by simp)
    have hnu : env.alloc.firstNextOff ≠ env.alloc.usedOff := by
      intro he; simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at hnd
      omega
    refine holesAt_congr hH (hne _ (by omega) (by omega)) fun g hgm => ?_
    have hk := hg'.2.2.1.hole g hgm
    have hb := hg'.1
    have ht := hg'.2.1
    have hly := env.layout
    have hlo := env.staticLo.isLt
    obtain ⟨-, -, -, -, -, -, hsz, hnz, -⟩ := env.alloc_fields
    simp only [Hole.stop, minSize] at hk hb ht
    exact ⟨hne _ (by omega) (by omega), hne _ (by omega) (by omega)⟩

/-! ## The steps on the callees' posts -/

/-- The allocator's static's words: below the stack, outside the heap, at most `2^64`. -/
private theorem stat_facts (env : EnvH) :
    env.alloc.heap + env.alloc.statSize ≤ env.stackLimit.toNat ∧ env.stackLimit.toNat < 2 ^ 64 ∧
      (env.alloc.heap + env.alloc.statSize ≤ env.alloc.bottom ∨ env.alloc.top ≤ env.alloc.heap) ∧
      env.alloc.top ≤ env.staticLo.toNat ∧ env.staticLo.toNat < 2 ^ 64 :=
  ⟨env.stat_le_stack, env.stackLimit.isLt, env.alloc_ok.2.2.1, env.layout.1, env.staticLo.isLt⟩

/-- A word's number below `2^64` as `BitVec.ofNat`'s. -/
private theorem toNat_ofNat_lt {x : Nat} (hx : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat]; omega

/-- **An inlined allocation, `Ok`**: from the caller's `AllocAt` at `M`, `allocate_first_fit`'s frame and post at
`m1` (called with the slot `a0` on the stack below `sp`, `self` the allocator's `HoleList`, `a2` an alignment
dividing `8`), its `Ok` (the slot's alignment word `s8` nonzero) and the store `used + size` at `a`: `galloc`'s block
`p` and allocator `g'`, `p` in the slot, `AllocAt` of `g'` with the block in use, fresh, its top at most `τ` plus the
size, the block inside the heap, and a frame over `StepW` of the blocks in use before. -/
theorem alloc_site {env : EnvH} (hO : Offs env.alloc) {M m1 : MachineState} {g : LHeap} {lv : List Hole} {τ : Nat}
    {regs r' : Reg → Word} {sp a s s8 v : Word} (hA : AllocAt env.alloc M g lv) (hτ : g.list.hi ≤ τ)
    (hself : (regs .x11).toNat = env.alloc.heap + 8) (hslot : env.stackLimit.toNat ≤ (regs .x10).toNat)
    (hslot' : (regs .x10).toNat + 24 ≤ sp.toNat) (hal : (regs .x12).toNat ∣ 8)
    (hf : FrameW (AffW g.list.holes regs M) M m1) (hpost : AffPost g.list.holes regs M r' m1)
    (hs8 : s8.toNat = (regs .x10).toNat + 8) (hok : m1.getMem s8 ≠ 0)
    (ha : a.toNat = env.alloc.heap) (hs : s.toNat = (regs .x10).toNat + 16) (hv : v = m1.getMem a + m1.getMem s) :
    ∃ p g', galloc g (regs .x13).toNat (regs .x12).toNat = some (p, g') ∧ (m1.getMem (regs .x10)).toNat = p ∧
      AllocAt env.alloc (m1.setMem a v) g' (⟨p, alignSize (regs .x13).toNat⟩ :: lv) ∧
      (⟨p, alignSize (regs .x13).toNat⟩ : Hole) ∉ lv ∧ g'.list.hi ≤ τ + alignSize (regs .x13).toNat ∧
      (env.alloc.bottom ≤ p ∧ p + alignSize (regs .x13).toNat ≤ env.alloc.top ∧ p % 8 = 0) ∧
      FrameW (StepW env lv sp) M (m1.setMem a v) := by
  obtain ⟨hOs, hOn, hOfs, hOfn, hOb, hOt, hOp, hOu⟩ := hO
  obtain ⟨hss, hsl, hout, htl, hlo⟩ := stat_facts env
  obtain ⟨-, -, hfo, -, -, -, -, -, -⟩ := env.alloc_fields
  have h8 := hfo env.alloc.firstNextOff (by simp)
  have hx10 := (regs .x10).isLt
  have t8 : (8 : Word).toNat = 8 := rfl
  have t16 : (16 : Word).toNat = 16 := rfl
  unfold AffPost at hpost
  rcases hff : firstFit g.list.holes (alignSize (regs .x13).toNat) (regs .x12).toNat with _ | ⟨p, hs'⟩
  · rw [hff] at hpost
    exact absurd (BitVec.eq_of_toNat_eq (by rw [← memNat_word hs8, hpost.1]; rfl)) hok
  rw [hff] at hpost
  obtain ⟨hp0, -, hp16, hH⟩ := hpost
  -- the static's words outside `allocate_first_fit`'s write set
  have hnW : ∀ o, o ∈ [env.alloc.firstSizeOff, env.alloc.bottomOff, env.alloc.topOff, env.alloc.pendingOff,
      env.alloc.usedOff] → memNat m1 (env.alloc.heap + o) = memNat M (env.alloc.heap + o) := fun o ho' =>
    memNat_keep hf fun hw => by
      have ho8 := hfo o (by simp at ho' ⊢; omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'
      unfold AffW at hw
      rw [hOfs, hOb, hOt, hOp, hOu] at ho'
      have e := toNat_ofNat_lt (x := env.alloc.heap + o) (by omega)
      rcases hw with h | h | h | h | ⟨g0, hg0, hgm⟩
      · have := congrArg BitVec.toNat h; rw [e] at this; omega
      · have := congrArg BitVec.toNat h; rw [e, BitVec.toNat_add, t8] at this; omega
      · have := congrArg BitVec.toNat h; rw [e, BitVec.toNat_add, t16] at this; omega
      · have := congrArg BitVec.toNat h; rw [e, BitVec.toNat_add, t8] at this; omega
      · rw [e] at hgm
        have := hole_free hA.1 hg0 hgm
        omega
  have hu1 : (m1.getMem a).toNat = g.used := by
    rw [← memNat_word ha, ← Nat.add_zero env.alloc.heap, ← hOu, hnW _ (by simp)]
    exact hA.2.2.2.2.2.1
  have hz : (m1.getMem s).toNat = alignSize (regs .x13).toNat := by rw [← memNat_word hs]; exact hp16
  have hal' : g.list.allocate (regs .x13).toNat (regs .x12).toNat =
      some (p, alignSize (regs .x13).toNat, { g.list with holes := hs' }) := by
    unfold HoleList.allocate; rw [hff]; rfl
  have hla : galloc g (regs .x13).toNat (regs .x12).toNat =
      some (p, ⟨{ g.list with holes := hs' }, g.used + alignSize (regs .x13).toNat⟩) := by
    unfold galloc LHeap.alloc; rw [hal']; rfl
  obtain ⟨hg', -, -⟩ := ghost_alloc_fresh (own := []) hA.1 hτ hal hla
  have hul := GhostOk.used_le hg'
  have hv' : v.toNat = g.used + alignSize (regs .x13).toNat := by
    rw [hv, BitVec.toNat_add, hu1, hz]; simp only at hul; omega
  have hH' : HolesAt (memNat m1) env.alloc.sizeOff env.alloc.nextOff (env.alloc.heap + env.alloc.firstNextOff) hs' := by
    rw [hOs, hOn, hOfn, show env.alloc.heap + 16 = (regs .x11).toNat + 8 by omega]; exact hH
  obtain ⟨hAS, -, hfr, hhi⟩ := alloc_step (own := []) hA hτ hal hff hH' (fun o ho => hnW o (by simp at ho ⊢; omega))
    hOu ha hv'
  have hb := hAS.1.2.2.1.block _ (List.mem_cons_self ..)
  rw [hAS.1.1, hAS.1.2.1] at hb
  refine ⟨p, _, hla, by rw [← memNat_word rfl]; exact hp0, hAS, hfr, hhi,
    ⟨hb.2.2.2.1, hb.2.2.2.2, Nat.mod_eq_zero_of_dvd hb.2.1⟩, ?_⟩
  refine FrameW.setMem (hf.mono fun x hw => ?_) (StepW.static (by omega) (by omega))
  unfold AffW at hw
  rcases hw with h | h | h | h | ⟨g0, hg0, hgm⟩
  · subst h; exact StepW.stack hslot (by omega)
  · subst h; exact StepW.stack (by rw [BitVec.toNat_add, t8]; omega) (by rw [BitVec.toNat_add, t8]; omega)
  · subst h; exact StepW.stack (by rw [BitVec.toNat_add, t16]; omega) (by rw [BitVec.toNat_add, t16]; omega)
  · subst h; exact StepW.static (by rw [BitVec.toNat_add, t8]; omega) (by rw [BitVec.toNat_add, t8]; omega)
  · have := hole_free hA.1 hg0 hgm
    exact StepW.free this.1 this.2.1 this.2.2

/-- **An inlined allocation, `Err`**: where the slot's alignment word is `0`, `galloc` fails. -/
theorem alloc_site_err {M m1 : MachineState} {g : LHeap} {regs r' : Reg → Word} {s8 : Word}
    (hal : (regs .x12).toNat ∣ 8) (hpost : AffPost g.list.holes regs M r' m1)
    (hs8 : s8.toNat = (regs .x10).toNat + 8) (hz : m1.getMem s8 = 0) :
    galloc g (regs .x13).toNat (regs .x12).toNat = none := by
  unfold AffPost at hpost
  rcases hff : firstFit g.list.holes (alignSize (regs .x13).toNat) (regs .x12).toNat with _ | ⟨p, hs'⟩
  · unfold galloc LHeap.alloc HoleList.allocate; rw [hff]; rfl
  · rw [hff] at hpost
    have h1 := hpost.2.1
    rw [memNat_word hs8, hz] at h1
    have := Nat.pos_of_dvd_of_pos hal (by decide)
    simp at h1; omega

/-- **A failed allocation leaves no `Room`** for its size above `τ` (`galloc_some`). -/
theorem galloc_none_not_room {ae : AllocEnv} {h : LHeap} {live : List Hole} {τ size align : Nat}
    (hg : GhostOk ae h live) (hτ : h.list.hi ≤ τ) (hal : align ∣ 8) (hn : galloc h size align = none) :
    ¬ Room ae τ (alignSize size) := fun hr => by
  obtain ⟨r, hr⟩ := galloc_some hg hτ hal hr
  rw [hn] at hr; cases hr

/-- **`deallocate`'s stop is ruled out** at a free of a block in use. -/
theorem deallocStop_false {env : EnvH} {M m' : MachineState} {g : LHeap} {lv : List Hole} {b : Hole}
    {regs r' : Reg → Word} (hA : AllocAt env.alloc M g lv) (hb : b ∈ lv) (hptr : (regs .x11).toNat = b.addr)
    (hsz : alignSize (regs .x13).toNat = b.size) (hs : DeallocStop g.list regs M r' m') : False := by
  obtain ⟨_, hd, -⟩ := ghost_dealloc (τ := 0) (own := [b]) hA.1 (List.mem_singleton_self b)
    (fun c hc => (List.mem_singleton.1 hc) ▸ hb)
  have hn := hs.2
  have hk := hA.1.2.2.1.block b hb
  rw [hptr, hsz] at hn
  unfold LHeap.dealloc at hd
  rw [alignSize_eq hk.2.2.1 hk.1, hn] at hd
  simp at hd

/-- **An inlined free**: from the caller's `AllocAt` at `M` with `b` in use, `deallocate`'s frame and post at `m1`
(called with `self` the allocator's `HoleList`, `a1` the block, `a3` a size whose `alignSize` is the block's), and
the store `used - a1'` at `a` (`a1'` the size it returns): the model's step, the size returned, `AllocAt` of the
allocator without the block, and a frame over `StepW` of the blocks in use after, below the call's stack top. -/
theorem dealloc_site {env : EnvH} (hO : Offs env.alloc) {M m1 : MachineState} {g : LHeap} {lv : List Hole}
    {b : Hole} {regs r' : Reg → Word} {a v : Word} (hA : AllocAt env.alloc M g lv) (hb : b ∈ lv)
    (hself : (regs .x10).toNat = env.alloc.heap + 8) (hptr : (regs .x11).toNat = b.addr)
    (hsz : alignSize (regs .x13).toNat = b.size)
    (hf : FrameW (DeallocW env g.list regs M) M m1) (hpost : DeallocPost g.list regs M r' m1)
    (ha : a.toNat = env.alloc.heap) (hv : v = m1.getMem a - r' .x11) :
    ∃ l', g.list.deallocate b.addr b.size = some l' ∧ (r' .x11).toNat = b.size ∧ r' .x10 = regs .x12 ∧
      AllocAt env.alloc (m1.setMem a v) ⟨l', g.used - b.size⟩ (lv.erase b) ∧
      FrameW (StepW env (lv.erase b) (regs .x2)) M (m1.setMem a v) := by
  obtain ⟨hOs, hOn, hOfs, hOfn, hOb, hOt, hOp, hOu⟩ := hO
  obtain ⟨hss, hsl, hout, htl, hlo⟩ := stat_facts env
  obtain ⟨-, -, hfo, -, -, -, -, -, -⟩ := env.alloc_fields
  have h8 := hfo env.alloc.firstNextOff (by simp)
  have hk := hA.1.2.2.1.block b hb
  have hbs : alignSize b.size = b.size := alignSize_eq hk.2.2.1 hk.1
  obtain ⟨g₁, hd₁, hg₁, -⟩ := ghost_dealloc (τ := 0) (own := [b]) hA.1 (List.mem_singleton_self b)
    (fun c hc => (List.mem_singleton.1 hc) ▸ hb)
  unfold LHeap.dealloc at hd₁
  rw [hbs] at hd₁
  obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.1 hd₁
  unfold DeallocPost at hpost
  rw [hptr, hsz, hl'] at hpost
  obtain ⟨hH, h10, h11⟩ := hpost
  have hdw : ∀ x : Word, DeallocW env g.list regs M x → (env.stackLimit.toNat ≤ x.toNat ∧ x.toNat < (regs .x2).toNat) ∨
      x.toNat = env.alloc.heap + 16 ∨
      (env.alloc.bottom ≤ x.toNat ∧ x.toNat < env.alloc.top ∧ ∀ c ∈ lv.erase b, ¬ c.Mem x.toNat) := by
    intro x hw
    unfold DeallocW at hw
    rcases hw with h | h | ⟨g0, hg0, hgm⟩ | hm | ⟨l'', hl'', g0, hg0, hgm⟩
    · exact .inl h
    · subst h; refine .inr (.inl ?_)
      rw [BitVec.toNat_add, show (8 : Word).toNat = 8 from rfl]; omega
    · have := hole_free hA.1 hg0 hgm
      exact .inr (.inr ⟨this.1, this.2.1, fun c hc => this.2.2 c (List.mem_of_mem_erase hc)⟩)
    · have hf' : freed regs = b := by unfold freed; rw [hptr, hsz]
      rw [hf'] at hm
      have hnd := canon_nodup hA.1.2.2.1
      have e1 := hA.1.1
      have e2 := hA.1.2.1
      simp only [Hole.Mem, Hole.stop] at hm hk
      refine .inr (.inr ⟨by omega, by omega, fun c hcm hcx => ?_⟩)
      obtain ⟨hne, hcl⟩ := (hnd.mem_erase_iff).1 hcm
      exact hne (hA.1.2.2.1.eq_of_mem (List.mem_append_right _ hcl) (List.mem_append_right _ hb) hcx
        (by simp only [Hole.Mem, Hole.stop]; omega))
    · rw [hptr, hsz, hl'] at hl''
      cases hl''
      have := hole_free hg₁ hg0 hgm
      exact .inr (.inr this)
  have hnW : ∀ o, o ∈ [env.alloc.firstSizeOff, env.alloc.bottomOff, env.alloc.topOff, env.alloc.pendingOff,
      env.alloc.usedOff] → memNat m1 (env.alloc.heap + o) = memNat M (env.alloc.heap + o) := fun o ho' =>
    memNat_keep hf fun hw => by
      have ho8 := hfo o (by simp at ho' ⊢; omega)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho'
      rw [hOfs, hOb, hOt, hOp, hOu] at ho'
      have e := toNat_ofNat_lt (x := env.alloc.heap + o) (by omega)
      rcases hdw _ hw with h | h | h <;> rw [e] at h <;> omega
  have hu1 : (m1.getMem a).toNat = g.used := by
    rw [← memNat_word ha, ← Nat.add_zero env.alloc.heap, ← hOu, hnW _ (by simp)]
    exact hA.2.2.2.2.2.1
  have hle : b.size ≤ g.used := by
    rw [hA.1.2.2.2]
    exact List.le_sum_of_mem (List.mem_map_of_mem hb)
  have hv' : v.toNat = g.used - b.size := by
    rw [hv, BitVec.toNat_sub, hu1, h11]
    have := g.used
    have hu := (m1.getMem a).isLt
    rw [hu1] at hu
    omega
  have hH' : HolesAt (memNat m1) env.alloc.sizeOff env.alloc.nextOff (env.alloc.heap + env.alloc.firstNextOff)
      l'.holes := by
    rw [hOs, hOn, hOfn, show env.alloc.heap + 16 = (regs .x10).toNat + 8 by omega]; exact hH
  obtain ⟨hAS, -⟩ := dealloc_step (own := [b]) (τ := 0) hA (List.mem_singleton_self b)
    (fun c hc => (List.mem_singleton.1 hc) ▸ hb) (by rw [hbs]; exact hl') hH'
    (fun o ho => hnW o (by simp at ho ⊢; omega)) hOu ha hv'
  refine ⟨l', hl', h11, h10, hAS, ?_⟩
  refine FrameW.setMem (hf.mono fun x hw => ?_) (StepW.static (by omega) (by omega))
  rcases hdw x hw with h | h | ⟨h1, h2, h3⟩
  · exact StepW.stack h.1 h.2
  · exact StepW.static (by omega) (by omega)
  · exact StepW.free h1 h2 h3

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Heap.alloc_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alloc_site

/-- info: 'Rv64mc.ProofF.Heap.alloc_site_err' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms alloc_site_err

/-- info: 'Rv64mc.ProofF.Heap.dealloc_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dealloc_site

/-- info: 'Rv64mc.ProofF.Heap.deallocStop_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms deallocStop_false

/-- info: 'Rv64mc.ProofF.Heap.alloc_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms alloc_step

/-- info: 'Rv64mc.ProofF.Heap.dealloc_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dealloc_step

end Rv64mc.ProofF.Heap

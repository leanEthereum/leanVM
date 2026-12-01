/-
  Rv64mcFaithful.ProofF.BytecodeNew.Heap

  The inlined `GlobalAlloc::alloc` and `dealloc` on the ghost allocator, as `Bytecode::new`'s sort loop uses them:
  `allocate_first_fit`'s precondition from `AllocAt` (`holesOk_of_canon`), `used` raised after it (`alloc_step`) or
  lowered after `deallocate` (`dealloc_step`), and the allocator kept by writes missing its static and its holes
  (`allocAt_keep`, `allocAt_keep'`). These are the lemmas of the same names in `ProofF/RingSwitch/Help.lean` and
  `AllocStep.lean` (track P0's `ring_switch`, not yet committed), copied here so that this module does not depend on
  work in progress; the two copies are to be merged into one shared module.

  ## Main results

  * `holesAt_congr`, `memNat_keep`, `allocAt_keep`, `allocAt_keep'`, `holesOk_of_canon`, `alloc_step`,
    `dealloc_step`
-/

import Rv64mcFaithful.ProofF.BytecodeNew.Place
import Rv64mcFaithful.ProofF.Alloc.Hyps

namespace Rv64mc.ProofF.BytecodeNew

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Alloc.AllocateFirstFit (HolesOk)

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

/-- **The allocator in memory is kept by a write set missing its static and the heap.** -/
theorem allocAt_keep {env : EnvH} {W : Word → Prop} {m m' : MachineState} {h : LHeap} {live : List Hole}
    (hA : AllocAt env.alloc m h live) (hf : FrameW W m m') (hwin : env.alloc.top ≤ 0x78000000)
    (hW : ∀ a : Word, W a → ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
      ¬ (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top)) :
    AllocAt env.alloc m' h live := by
  obtain ⟨hg, h1, h2, h3, h4, h5, h6⟩ := hA
  have hF := env.alloc_fields
  have hok := env.alloc_ok
  have hst := env.stat_le_stack
  have hsl := env.stackLimit.isLt
  have hin : ∀ x, x < 2 ^ 64 → (env.alloc.heap ≤ x ∧ x < env.alloc.heap + env.alloc.statSize) ∨
      (env.alloc.bottom ≤ x ∧ x < env.alloc.top) → memNat m' x = memNat m x := fun x hx hr =>
    memNat_keep hf fun hw => by
      have := hW _ hw
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at this
      omega
  obtain ⟨-, -, hfo, -, -, -, hsz, hnz, -⟩ := hF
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
  have hF := env.alloc_fields
  obtain ⟨-, -, hfo, hnd, -, -, -, -, -⟩ := hF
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

/-- **`allocate_first_fit`'s hole shape from `Canon`.** -/
theorem holesOk_of_canon {l : HoleList} {live : List Hole} (hc : Canon l live) :
    HolesOk l.bottom l.top l.holes := by
  refine ⟨fun g hg => ?_, (List.pairwise_append.1 hc.disj).1⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc.hole g hg
  exact ⟨by omega, h1, by omega, h4, h5⟩

/-- **The allocator kept by writes missing its static and its holes** (a store into a block in use). -/
theorem allocAt_keep' {env : EnvH} {W : Word → Prop} {m m' : MachineState} {h : LHeap} {live : List Hole}
    (hA : AllocAt env.alloc m h live) (hf : FrameW W m m')
    (hW : ∀ a : Word, W a → ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∧
      ∀ g ∈ h.list.holes, ¬ g.Mem a.toNat) :
    AllocAt env.alloc m' h live := by
  obtain ⟨hg, h1, h2, h3, h4, h5, h6⟩ := hA
  have hF := env.alloc_fields
  have hst := env.stat_le_stack
  have hsl := env.stackLimit.isLt
  have hly := env.layout
  have hlo := env.staticLo.isLt
  obtain ⟨-, -, hfo, -, -, -, hsz, hnz, -⟩ := hF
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

end Rv64mc.ProofF.BytecodeNew

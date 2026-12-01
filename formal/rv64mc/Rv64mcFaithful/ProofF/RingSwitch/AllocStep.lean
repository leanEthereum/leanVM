/-
  Rv64mcFaithful.ProofF.RingSwitch.AllocStep

  The inlined `GlobalAlloc::alloc` on the ghost allocator: `allocate_first_fit`'s precondition from `AllocAt`
  (`holesOk_of_canon`), its headers for the model's step and `used` raised by the block's size giving `AllocAt` of the
  model's `LHeap.alloc` with the new block in use (`alloc_step`), and the allocator kept by writes missing its static
  and its holes (`allocAt_keep'`, for a store into a block in use).

  ## Main results

  * `holesOk_of_canon`, `alloc_step`, `allocAt_keep'`
-/

import Rv64mcFaithful.ProofF.RingSwitch.Help

namespace Rv64mc.ProofF.RingSwitch

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Alloc.AllocateFirstFit (HolesOk)

/-- **`allocate_first_fit`'s hole shape from `Canon`.** -/
theorem holesOk_of_canon {l : HoleList} {live : List Hole} (hc : Canon l live) :
    HolesOk l.bottom l.top l.holes := by
  refine ⟨fun g hg => ?_, (List.pairwise_append.1 hc.disj).1⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hc.hole g hg
  exact ⟨by omega, h1, by omega, h4, h5⟩

/-- A list's sizes, split by a predicate. -/
theorem sum_split (l : List Hole) (q : Hole → Bool) : (l.map Hole.size).sum =
    ((l.filter q).map Hole.size).sum + ((l.filter fun c => !q c).map Hole.size).sum := by
  induction l with
  | nil => simp
  | cons c t ih => by_cases h : q c <;> simp [h, ih] <;> omega

/-- **Blocks pairwise apart within `[lo, hi)` add up to at most `hi - lo`.** -/
theorem sum_size_le : ∀ (n : Nat) (l : List Hole), l.length ≤ n → ∀ lo hi : Nat,
    (∀ b ∈ l, lo ≤ b.addr ∧ b.stop ≤ hi) → l.Pairwise Disj → (l.map Hole.size).sum ≤ hi - lo
  | _, [], _, _, _, _, _ => by simp
  | 0, _ :: _, hl, _, _, _, _ => by simp at hl
  | n + 1, b :: rest, hl, lo, hi, hin, hp => by
    obtain ⟨hd, hr⟩ := List.pairwise_cons.1 hp
    have hb := hin b (by simp)
    have hlA := List.length_filter_le (fun c : Hole => decide (c.stop ≤ b.addr)) rest
    have hlB := List.length_filter_le (fun c : Hole => !decide (c.stop ≤ b.addr)) rest
    simp only [List.length_cons] at hl
    have hA := sum_size_le n (rest.filter fun c => decide (c.stop ≤ b.addr)) (by omega) lo b.addr
      (fun c hc => by
        obtain ⟨hc, hcs⟩ := List.mem_filter.1 hc
        have := hin c (by simp [hc]); simp at hcs; exact ⟨this.1, hcs⟩)
      (hr.filter _)
    have hB := sum_size_le n (rest.filter fun c => !decide (c.stop ≤ b.addr)) (by omega) b.stop hi
      (fun c hc => by
        obtain ⟨hc, hcs⟩ := List.mem_filter.1 hc
        have := hin c (by simp [hc]); simp at hcs
        have hdc := hd c hc
        simp only [Disj] at hdc
        exact ⟨by omega, this.2⟩)
      (hr.filter _)
    simp only [List.map_cons, List.sum_cons]
    rw [sum_split rest fun c => decide (c.stop ≤ b.addr)]
    simp only [Hole.stop] at hb hA hB ⊢
    omega

/-- **`used` is at most the heap's size.** -/
theorem used_le {ae : AllocEnv} {h : LHeap} {live : List Hole} (hg : GhostOk ae h live) :
    h.used ≤ ae.top - ae.bottom := by
  rw [hg.2.2.2, ← hg.1, ← hg.2.1]
  exact sum_size_le _ live le_rfl _ _ (fun b hb => let k := hg.2.2.1.block b hb; ⟨k.2.2.2.1, k.2.2.2.2⟩)
    (List.pairwise_append.1 hg.2.2.1.disj).2.1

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

end Rv64mc.ProofF.RingSwitch

/-- info: 'Rv64mc.ProofF.RingSwitch.alloc_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.ProofF.RingSwitch.alloc_step

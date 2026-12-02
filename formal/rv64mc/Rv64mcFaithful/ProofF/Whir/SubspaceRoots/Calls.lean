/-
  Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Calls

  What `subspace_roots`' two calls in the outer loop leave. `memmove(lp, lp + 8, 8 c)` (`MemmoveGH`, on bytes)
  moves the layer's words one down (`shift_word`); `grow_one` of the roots (`GrowOneSpecT`, its model step exact)
  raises the allocator's top by at most the new block (`growStep_hi`).

  ## Main results

  * `shift_word`, `growStep_hi`
-/

import Rv64mcFaithful.ProofF.Whir.SubspaceRoots.Defs
import Rv64mcFaithful.ProofF.Alloc.Hyps
import Rv64mc.Proof.Transcript.Bytes
import Rv64mcFaithful.ProofF.Whir.Pending

namespace Rv64mc.ProofF.Whir.SubspaceRoots

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open LeanVM.Parameters
open Rv64mc.ProofF.Alloc.Hyps (growStep oldBlocks Copied)

/-- **The words a one-word `memmove` down leaves**: word `j` of `lp` is the old word `j + 1`. -/
theorem shift_word {m m' : MachineState} {lp : Word} {c j : Nat} (hlp : lp.toNat % 8 = 0)
    (hn : lp.toNat + 8 * c < 2 ^ 64) (hj : j + 1 < c)
    (h : ∀ k, k < 8 * (c - 1) → m'.getByte (lp + BitVec.ofNat 64 k) = m.getByte (lp + 8#64 + BitVec.ofNat 64 k)) :
    m'.getMem (lp + BitVec.ofNat 64 (8 * j)) = m.getMem (lp + BitVec.ofNat 64 (8 * (j + 1))) := by
  have e1 : (lp + BitVec.ofNat 64 (8 * j)).toNat = lp.toNat + 8 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * j) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have e2 : (lp + BitVec.ofNat 64 (8 * (j + 1))).toNat = lp.toNat + 8 * (j + 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * (j + 1)) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  refine Rv64mc.Proof.Transcript.getMem_of_bytes (by omega) (by omega) fun t ht => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h _ (by omega), BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
    ← BitVec.ofNat_add, show 8 + (8 * j + t) = 8 * (j + 1) + t by omega]

/-- **`memmove` below its `sp` keeps the words at and above it**: `MemmoveGH` with its destination's end at most
`sp` (`dst + n ≤ sp`), its post given the frame kept. -/
theorem memmove_keep {env : EnvH} {p : Lprog (Op Reg) Reg} {f need : Nat} (h : Pending.MemmoveGH env p f need) :
    HoldsTH env p f need
      (fun regs _ => (Rv64mc.ProofF.BytecodeNew.ReadOk env (regs .x2) (regs .x11) (regs .x12).toNat ∧
        Rv64mc.ProofF.BytecodeNew.DstOk env (regs .x2) (regs .x10) (regs .x12).toNat) ∧
        (regs .x10).toNat + (regs .x12).toNat ≤ (regs .x2).toNat)
      (fun regs m _ m' => ((∀ k, k < (regs .x12).toNat →
          m'.getByte (regs .x10 + BitVec.ofNat 64 k) = m.getByte (regs .x11 + BitVec.ofNat 64 k)) ∧
        ∀ a : Word, ¬ ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) →
          ¬ (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) → m'.getByte a = m.getByte a) ∧
        ∀ a : Word, regs .x2 ≤ a → m'.getMem a = m.getMem a)
      (fun regs _ a => StackW env (regs .x2)
        (fun a => (regs .x10).toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + (regs .x12).toNat) a) :=
  Isa.TContract.mono h
    (fun _ _ _ _ hp => ⟨⟨hp.1.1, hp.1.2.1, hp.1.2.2.1, hp.1.2.2.2.1.1, hp.1.2.2.2.2⟩, hp.2⟩)
    (fun _ _ regs m _ _ hpre ⟨⟨ha, hf, hs, hq⟩, hc⟩ => ⟨⟨ha, hf, hs, hq, fun a hle => hf a fun hw => by
      rw [BitVec.le_def] at hle
      have := hpre.1.2.2.2.1.2
      rcases hw with ⟨-, hlt⟩ | ⟨-, hw⟩ <;> omega⟩, hc⟩)
    fun _ _ _ _ _ _ _ hst => hst

/-- **`n` bytes of the heap from an aligned `a` are readable.** -/
theorem readOk_heap {env : EnvH} {sp a : Word} {n : Nat} (ha : a.toNat % 8 = 0) (hn : n % 8 = 0)
    (h1 : 0x10000000 ≤ a.toNat) (h2 : a.toNat + n ≤ 0x78000000) (h3 : a.toNat + n ≤ env.stackLimit.toNat) :
    Rv64mc.ProofF.BytecodeNew.ReadOk env sp a n := by
  refine .inr ⟨(inWindow_iff (w := _)).2 (.inl ⟨?_, ?_⟩), .inl (by omega)⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

/-- **`n` bytes of the heap from an aligned `a` are writable.** -/
theorem dstOk_heap {env : EnvH} {sp a : Word} {n : Nat} (ha : a.toNat % 8 = 0) (hn : n % 8 = 0)
    (h1 : env.alloc.bottom ≤ a.toNat) (h2 : a.toNat + n ≤ env.alloc.top) :
    Rv64mc.ProofF.BytecodeNew.DstOk env sp a n :=
  .inr (.inr ⟨by omega, by omega⟩)

/-- **What the layer's `memmove` leaves**: the frame since the entry, the allocator, the roots kept; the layer's
words one down. -/
theorem moved_common {env : EnvH} {live : List Hole} {τ : Nat} {regs : Reg → Word} {m M M1 : MachineState}
    {n rcap : Nat} {rp lp : Word} {rs ly : List K} {g : LHeap}
    (hC : Common env live τ regs m n rcap rp lp rs ly g M) (hly : 0 < ly.length)
    (hlim : env.stackLimit.toNat + 0x1d0 ≤ (regs .x2).toNat)
    (hf : ∀ a, ¬ StackW env (regs .x2 + 0xfffffffffffffe30#64)
      (fun a => lp.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < lp.toNat + 8 * (ly.length - 1)) a → M1.getMem a = M.getMem a)
    (hb : ∀ k, k < 8 * (ly.length - 1) →
      M1.getByte (lp + BitVec.ofNat 64 k) = M.getByte (lp + 8#64 + BitVec.ofNat 64 k)) :
    FrameW (HeapW env live [] (SretOut GenF.Layouts.Vec.byteSize) regs m) m M1 ∧ AllocAt env.alloc M1 g
      (⟨rp.toNat, alignSize (8 * rcap)⟩ :: ⟨lp.toNat, alignSize (8 * n)⟩ :: live) ∧ RootsW M1 rp rs ∧
      LayerW M1 lp ly.tail := by
  obtain ⟨hF, hS, hcode, hRW, hLW, h0, h1, h2, ⟨hA, h3, h4, h5⟩, h6, h7, h8, h9⟩ := hC
  have hl := env.layout
  have hsh := env.alloc_ok.2.2.1
  have hss := env.stat_le_stack
  have hsp : (regs .x2 + 0xfffffffffffffe30#64).toNat = (regs .x2).toNat - 0x1d0 :=
    Rv64mc.ProofF.Whir.SubspaceAt.subK rfl (by omega)
  have hlb := Rv64mc.ProofF.Whir.SubspaceAt.le_alignSize (8 * n)
  have hrb := Rv64mc.ProofF.Whir.SubspaceAt.le_alignSize (8 * rcap)
  have hlh := Rv64mc.ProofF.Whir.SubspaceAt.live_in_heap hA (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hrh := Rv64mc.ProofF.Whir.SubspaceAt.live_in_heap hA (List.mem_cons_self ..)
  simp only [Hole.stop] at hlh hrh
  have hd := (List.pairwise_append.1 hA.1.2.2.1.disj).2.1
  have hdisj : ∀ c ∈ ⟨rp.toNat, alignSize (8 * rcap)⟩ :: live, Disj ⟨lp.toNat, alignSize (8 * n)⟩ c := by
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc'
    · exact (List.pairwise_cons.1 hd).1 _ (List.mem_cons_self ..) |>.symm
    · exact (List.pairwise_cons.1 (List.pairwise_cons.1 hd).2).1 c hc'
  have hrl := hdisj _ (List.mem_cons_self ..)
  simp only [Disj, Hole.stop] at hrl
  have hW : ∀ a : Word, StackW env (regs .x2 + 0xfffffffffffffe30#64)
      (fun a => lp.toNat / 8 * 8 ≤ a.toNat ∧ a.toNat < lp.toNat + 8 * (ly.length - 1)) a →
      (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) ∨
        (⟨lp.toNat, alignSize (8 * n)⟩ : Hole).Mem a.toNat := by
    rintro a (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact .inl ⟨h1, by omega⟩
    · exact .inr (by simp only [Hole.Mem, Hole.stop]; omega)
  have hF1 : FrameW (fun a => (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < (regs .x2).toNat) ∨
      (⟨lp.toNat, alignSize (8 * n)⟩ : Hole).Mem a.toNat) M M1 := fun a ha => hf a fun h => ha (hW a h)
  refine ⟨hF.trans hF1 fun a h => ?_, Rv64mc.ProofF.Heap.allocAt_keep' hA hF1 fun a h => ?_, fun j hj => ?_,
    fun j hj => ?_⟩
  · rcases h with h | h
    · exact HeapW.stack h.1 h.2
    · simp only [Hole.Mem, Hole.stop] at h
      exact Rv64mc.ProofF.Whir.SubspaceAt.free_heapW (fun c hc => hdisj c (List.mem_cons_of_mem _ hc))
        (by simp only [Hole.Mem, Hole.stop]; omega) (by omega) (by omega)
  · rcases h with h | h
    · exact ⟨by omega, fun c hc hm => by have := (hole_free hA.1 hc hm).2.1; omega⟩
    · simp only [Hole.Mem, Hole.stop] at h
      exact ⟨by omega, fun c hc hm => (Canon.hole_live hA.1.2.2.1 hc
        (List.mem_cons_of_mem _ (List.mem_cons_self ..))).not_mem hm (by simp only [Hole.Mem, Hole.stop]; omega)⟩
  · obtain ⟨er, -⟩ := heap_word hA (List.mem_cons_self ..) (j := j) (by omega)
    rw [hF1 _ fun h => by
      rcases h with h | h
      · omega
      · simp only [Hole.Mem, Hole.stop] at h; omega]
    exact hRW j hj
  · rw [List.length_tail] at hj
    rw [List.getElem_tail, shift_word (c := ly.length) h9 (by omega) (by omega) hb]
    exact hLW (j + 1) (by omega)

/-- **A grow raises the allocator's top by at most the new block.** -/
theorem growStep_hi {ae : AllocEnv} {h h' : LHeap} {live : List Hole} {cap ptr nc al sz q : Nat}
    (hg : GhostOk ae h live) (hal : al ∣ 8) (hold : ∀ b ∈ oldBlocks cap ptr sz, b ∈ live)
    (hs : growStep h cap ptr nc al sz = some (q, h')) : h'.list.hi ≤ h.list.hi + alignSize (sz * nc) := by
  have halloc : ∀ {h₁ : LHeap} {q₁ : Nat}, galloc h (sz * nc) al = some (q₁, h₁) →
      h₁.list.hi ≤ h.list.hi + alignSize (sz * nc) := by
    intro h₁ q₁ ha
    unfold galloc LHeap.alloc at ha
    obtain ⟨⟨p, s, l'⟩, hl, he⟩ := Option.map_eq_some_iff.1 ha
    cases he
    have hs' : s = alignSize (sz * nc) := by
      unfold HoleList.allocate at hl
      obtain ⟨r, -, hr⟩ := Option.map_eq_some_iff.1 hl
      cases hr; rfl
    obtain ⟨h1, h2⟩ := hg.2.2.1.alloc_hi hal hl
    show l'.hi ≤ _
    omega
  unfold growStep at hs
  by_cases hc : cap = 0
  · simp only [hc, ↓reduceIte] at hs
    exact halloc hs
  · simp only [hc, ↓reduceIte] at hs
    unfold grealloc at hs
    simp only [Option.bind_eq_bind, Option.pure_def] at hs
    obtain ⟨⟨q₁, h₁⟩, ha, hd⟩ := Option.bind_eq_some_iff.1 hs
    obtain ⟨h₂, hd', he⟩ := Option.bind_eq_some_iff.1 hd
    cases he
    have hb : (⟨ptr, alignSize (sz * cap)⟩ : Hole) ∈ live := hold _ (by simp [oldBlocks, hc])
    obtain ⟨hg₁, -⟩ := ghost_alloc (own := []) hg le_rfl hal ha
    unfold gdealloc LHeap.dealloc at hd'
    obtain ⟨l₂, hl₂, he₂⟩ := Option.map_eq_some_iff.1 hd'
    cases he₂
    have := hg₁.2.2.1.dealloc_hi (b := ⟨ptr, alignSize (sz * cap)⟩) (List.mem_cons_of_mem _ hb) hl₂
    have := halloc ha
    show l₂.hi ≤ _
    omega

/-- **A grow of the roots writes inside the frame since the entry**: its stack, the header in the caller's frame, the
allocator's static, the heap outside the blocks in use but the roots' old buffer. -/
theorem grow_heapW {env : EnvH} {live : List Hole} {regs : Reg → Word} {m : MachineState} {rb lb : Hole}
    {sp hdr a : Word} {Out : (Reg → Word) → MachineState → Word → Prop} (hrb : rb ∉ live)
    (hsp : sp.toNat ≤ (regs .x2).toNat) (hh1 : env.stackLimit.toNat ≤ hdr.toNat) (hh2 : hdr.toNat + 16 ≤ (regs
        .x2).toNat)
    (hh3 : (hdr + 8#64).toNat = hdr.toNat + 8)
    (h : MayWriteH env.stackLimit env.alloc (rb :: lb :: live) [rb] sp (fun a => a = hdr ∨ a = hdr + 8#64) a) :
    HeapW env live [] Out regs m a := by
  rcases h with ⟨h1, h2⟩ | (rfl | rfl) | h | ⟨h1, h2, h3⟩
  · exact HeapW.stack h1 (by omega)
  · exact HeapW.stack hh1 (by omega)
  · exact HeapW.stack (by omega) (by omega)
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr ⟨h1, h2, fun ⟨b, hb, _, hm⟩ => h3 ⟨b, ?_, fun hb' => ?_, hm⟩⟩))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)
    · rw [List.mem_singleton.1 hb'] at hb; exact hrb hb

/-- **A word of a copied buffer**: word `j` at the copy's destination `q` is the source's. -/
theorem copied_word {M M' : MachineState} {rp : Word} {q nb j : Nat} (hcp : Copied M M' rp.toNat q nb)
    (hq8 : q % 8 = 0) (hrp8 : rp.toNat % 8 = 0) (hj : 8 * j + 8 ≤ nb) (hq : q + nb < 2 ^ 64)
    (hr : rp.toNat + nb < 2 ^ 64) :
    M'.getMem (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * j)) = M.getMem (rp + BitVec.ofNat 64 (8 * j)) := by
  have e1 : (BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * j)).toNat = q + 8 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := q) (by omega),
      Nat.mod_eq_of_lt (a := 8 * j) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have e2 : (rp + BitVec.ofNat 64 (8 * j)).toNat = rp.toNat + 8 * j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 8 * j) (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  refine Rv64mc.Proof.Transcript.getMem_of_bytes (by omega) (by omega) fun t ht => ?_
  have h := hcp (8 * j + t) (by omega)
  have a1 : BitVec.ofNat 64 q + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 t = BitVec.ofNat 64 (q + (8 * j + t)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  have a2 : rp + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 t = BitVec.ofNat 64 (rp.toNat + (8 * j + t)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, e2, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := t) (by omega),
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [a1, a2, h]

/-- An aligned size of at least two words is its own `alignSize`. -/
theorem alignSize_eight {x : Nat} (h : 2 ≤ x) : alignSize (8 * x) = 8 * x := by
  unfold alignSize alignUp minSize; omega

end Rv64mc.ProofF.Whir.SubspaceRoots

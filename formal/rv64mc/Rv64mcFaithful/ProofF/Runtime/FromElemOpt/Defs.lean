/-
  Rv64mcFaithful.ProofF.Runtime.FromElemOpt.Defs

  **What the proof of `<Option<E> as SpecFromElem>::from_elem` (`vec![o; n]`) cuts at** (wave T3). `FromElemOptEC`'s
  precondition, as the run reads it (`OptPre`): the element and the result's slot as numbers, each outside the entry's
  write set (`Unwritten`: neither on the callee's stack, nor in the allocator's static, nor in a free hole), so that
  the allocation and the stores into the new block keep them. The memory facts every point after the allocation keeps
  (`Kept`): the allocator with the new block in use, every word outside the entry's write set, the six saves, the
  static data, the windows and the code. The header's stores make the result (`optVecAt_vecHdr`).

  ## Main definitions

  * `Unwritten`, `OptPre`, `Kept`

  ## Main results

  * `unwritten_of`, `optPre_of`: `FromElemOptEC`'s precondition gives `OptPre`
  * `optVecAt_vecHdr`: the header's three stores make the `Vec<Option<E>>` of `n` copies
-/

import Rv64mcFaithful.ProofF.Shared.Contracts.Runtime
import Rv64mcFaithful.ProofF.Shared.Lemmas.Store
import Rv64mcFaithful.ProofF.Bus.Shifted
import Rv64mcFaithful.ProofF.Auto.Site
import Rv64mc.Proof.Runtime.DropSliceT

namespace Rv64mc.ProofF.Runtime.FromElemOpt

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Bus.Shifted (mem0)

/-- **The `n` bytes from `a` lie outside the entry's write set** (the callee's stack below `sp`, the allocator's
static, the heap's free bytes): every store of the run into its own frame, the allocator or the new block keeps them. -/
def Unwritten (env : EnvH) (live : List Hole) (regs : Reg → Word) (m : MachineState) (a : Word) (n : Nat) : Prop :=
  ∀ y : Word, a.toNat ≤ y.toNat → y.toNat < a.toNat + n → ¬ HeapW env live [] (fun _ _ _ => False) regs m y

/-- **`FromElemOptEC`'s precondition as the run reads it**: the element `o` at `a1`, 8-aligned, in a window and
unwritten; the slot `a0` 8-aligned, on the caller's stack or in the heap, unwritten, apart from the element; `24 n`
at most `isize::MAX`. -/
def OptPre (env : EnvH) (o : Option (Word × Word)) (live : List Hole) (regs : Reg → Word) (m : MachineState) :
    Prop :=
  (regs .x11).toNat % 8 = 0 ∧ OptEAtH m (regs .x11) o ∧ inWindow (regs .x11) 24 = true ∧
    Unwritten env live regs m (regs .x11) 24 ∧ (regs .x10).toNat % 8 = 0 ∧
    (((regs .x2).toNat ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ 0xc0000000) ∨
      (env.alloc.bottom ≤ (regs .x10).toNat ∧ (regs .x10).toNat + 24 ≤ env.alloc.top)) ∧
    Unwritten env live regs m (regs .x10) 24 ∧
    ((regs .x10).toNat + 24 ≤ (regs .x11).toNat ∨ (regs .x11).toNat + 24 ≤ (regs .x10).toNat) ∧
    24 * (regs .x12).toNat ≤ 2 ^ 63 - 1

/-- **`OffFree` and a stack bound give `Unwritten`**: below the stack limit or at and above `sp`, and outside the heap
and the static or inside a block in use. -/
theorem unwritten_of {env : EnvH} {live : List Hole} {g : LHeap} (hg : GhostOk env.alloc g live)
    {regs : Reg → Word} {m : MachineState} {a : Word} {n : Nat}
    (hs : a.toNat + n ≤ env.stackLimit.toNat ∨ (regs .x2).toNat ≤ a.toNat) (ho : OffFree env live a n) :
    Unwritten env live regs m a n := by
  have hao := env.alloc_ok.2.2.1
  intro y h1 h2 hw
  rcases hw with ⟨hw1, hw2⟩ | hw | ⟨hw1, hw2⟩ | ⟨hw1, hw2, hw3⟩
  · omega
  · exact hw
  · rcases ho with ho | ⟨-, ho⟩ | ⟨b, hb, hb1, hb2⟩
    · omega
    · omega
    · have hk := hg.2.2.1.block b hb
      rw [hg.1, hg.2.1] at hk
      simp only [Hole.stop] at hk
      omega
  · rcases ho with ho | ⟨ho, -⟩ | ⟨b, hb, hb1, hb2⟩
    · omega
    · omega
    · exact hw3 ⟨b, hb, by simp, by simp only [Hole.Mem, Hole.stop]; omega⟩

/-- **`FromElemOptEC`'s precondition gives `OptPre`**, with the allocator in memory. -/
theorem optPre_of {env : EnvH} {live : List Hole} {g : LHeap} (hg : GhostOk env.alloc g live)
    {o : Option (Word × Word)} {regs : Reg → Word} {m : MachineState} (h8 : (regs .x11).toNat % 8 = 0)
    (he : OptEAtH m (regs .x11) o) (hr : ReadOk env (regs .x2) (regs .x11) GenF.Layouts.OptionE.byteSize)
    (ho : OffFree env live (regs .x11) GenF.Layouts.OptionE.byteSize) (hs : SretOk env live regs)
    (hap : Apart (regs .x10) vecB (regs .x11) GenF.Layouts.OptionE.byteSize)
    (hn : GenF.Layouts.OptionE.byteSize * (regs .x12).toNat ≤ 2 ^ 63 - 1) : OptPre env o live regs m := by
  obtain ⟨hd, hs8, hso⟩ := hs
  have hly := env.layout
  have e1 : (regs .x11).toNat / 8 * 8 = (regs .x11).toNat := by omega
  have e2 : ((regs .x11).toNat + 24 + 7) / 8 * 8 = (regs .x11).toNat + 24 := by omega
  have f1 : (regs .x10).toNat / 8 * 8 = (regs .x10).toNat := by omega
  have f2 : ((regs .x10).toNat + 24 + 7) / 8 * 8 = (regs .x10).toNat + 24 := by omega
  rcases hr with hr | ⟨hw, hr⟩
  · exact absurd hr (by decide)
  rw [e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq, Nat.add_sub_cancel_left] at hw
  rw [e1, e2] at hr
  rcases hd with hd | hd | hd
  · exact absurd hd (by decide)
  all_goals rw [f1, f2] at hd
  all_goals
    refine ⟨h8, he, hw, unwritten_of hg hr ho, hs8, by simp only [vecB, GenF.Layouts.Vec.byteSize] at *; omega,
      unwritten_of hg ?_ hso, hap, hn⟩
    simp only [vecB, GenF.Layouts.Vec.byteSize] at *
    omega

/-- **What every point after the allocation keeps**: the allocator `g'` with the new block `⟨q, sz⟩` in use, every
word outside the entry's write set, the six saves below `top`, the static data, the windows, the code. -/
def Kept (env : EnvH) (live : List Hole) (g' : LHeap) (q sz : Nat) (top ret : Word) (regs : Reg → Word)
    (m M : MachineState) : Prop :=
  AllocAt env.alloc M g' (⟨q, sz⟩ :: live) ∧
    (∀ y, ¬ HeapW env live [] (fun _ _ _ => False) regs m y → M.getMem y = m.getMem y) ∧
    (∀ y : Word, top.toNat - 48 ≤ y.toNat → y.toNat < top.toNat → M.getMem y = (mem0 m top ret regs).getMem y) ∧
    env.Static M ∧ WindowsH env top M ∧ M.code = m.code

/-- **The header's stores make the `Vec<Option<E>>`** of `n` copies of `o`: the elements from `q` in `M` (outside the
header), the buffer `BufH`. -/
theorem optVecAt_vecHdr {M : MachineState} {a q nw : Word} {o : Option (Word × Word)} {bs : List Hole}
    (ha : a.toNat + 24 ≤ 2 ^ 64) (hq : q.toNat + 24 * nw.toNat < 2 ^ 64) (hb : BufH q (24 * nw.toNat) bs)
    (hap : nw.toNat = 0 ∨ q.toNat + 24 * nw.toNat ≤ a.toNat ∨ a.toNat + 24 ≤ q.toNat)
    (he : ∀ k, k < nw.toNat → OptEAtH M (q + BitVec.ofNat 64 (24 * k)) o) :
    OptEVecAtH (vecHdr M a nw q) a (List.replicate nw.toNat o) bs := by
  have r0 : (vecHdr M a nw q).getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 nw.toNat := by
    unfold vecHdr; simp
  have r1 : (vecHdr M a nw q).getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) = q := by
    unfold vecHdr; simp [GenF.Layouts.Vec.ptr]
  have r2 : (vecHdr M a nw q).getMem (a + BitVec.ofNat 64 GenF.Layouts.Vec.len) =
      BitVec.ofNat 64 (List.replicate nw.toNat o).length := by
    unfold vecHdr; simp [GenF.Layouts.Vec.len]
  refine ⟨nw.toNat, q, bs, List.replicate nw.toNat [], r0, r1, r2, by simp, nw.isLt, by simpa using hq, hb,
    by simp, fun k h _ => ⟨?_, by simp⟩, by simp⟩
  have hk : k < nw.toNat := by simpa using h
  have hq' : (q + BitVec.ofNat 64 (24 * k)).toNat = q.toNat + 24 * k := toNat_add_lt (by omega)
  have hkeep : ∀ c : Nat, c < 24 → (vecHdr M a nw q).getMem (q + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 c) =
      M.getMem (q + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 c) := fun c hc =>
    vecHdr_keep ha (by rw [toNat_add_lt (by omega), hq']; omega)
  simp only [List.getElem_replicate]
  have hek := he k hk
  cases o with
  | none =>
    simp only [OptEAtH] at hek ⊢
    rw [hkeep _ (by decide)]; exact hek
  | some e =>
    simp only [OptEAtH, EAtH] at hek ⊢
    obtain ⟨h0, h1, h2⟩ := hek
    have ea : ∀ c d : Nat, c + d < 24 → q + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 c + BitVec.ofNat 64 d =
        q + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 (c + d) := fun c d h => by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    refine ⟨by rw [hkeep _ (by decide)]; exact h0, ?_, ?_⟩
    · rw [ea _ _ (by decide), hkeep _ (by decide), ← ea _ _ (by decide)]; exact h1
    · rw [ea _ _ (by decide), hkeep _ (by decide), ← ea _ _ (by decide)]; exact h2

/-- **`24 n` as the code computes it**, `(n <<< 4) + (n <<< 3)`, below `2^64`. -/
theorem bytes_eq {x : Word} (h : 24 * x.toNat < 2 ^ 64) : (x <<< 4 + x <<< 3).toNat = 24 * x.toNat :=
  Rv64mc.Proof.Runtime.DropSliceT.shl_add_shl (by omega)

/-- **An unwritten word keeps every allocator whose blocks in use include the entry's**: it is not in the
allocator's static, and a hole holding it would make it a free byte of the heap. -/
theorem keepA_of_unw {env : EnvH} {live lv : List Hole} {g : LHeap} (hg : GhostOk env.alloc g lv)
    (hl : ∀ b ∈ live, b ∈ lv) {regs : Reg → Word} {m : MachineState} {y : Word}
    (hy : ¬ HeapW env live [] (fun _ _ _ => False) regs m y) : Auto.KeepA env g y :=
  ⟨fun h => hy (HeapW.static h.1 h.2), fun _ hh hm => by
    have := hole_free hg hh hm
    exact hy (HeapW.free this.1 this.2.1 fun b hb => this.2.2 b (hl b hb))⟩

/-- **A word of a new block at the head of the live set is a free byte at entry**, in the entry's write set. -/
theorem heapW_of_blk {env : EnvH} {live : List Hole} {g : LHeap} {q sz : Nat}
    (hg : GhostOk env.alloc g (⟨q, sz⟩ :: live)) {Out : (Reg → Word) → MachineState → Word → Prop}
    {regs : Reg → Word} {m : MachineState} {y : Word} (h1 : q ≤ y.toNat) (h2 : y.toNat < q + sz) :
    HeapW env live [] Out regs m y := by
  have hk := hg.2.2.1.block _ (List.mem_cons_self ..)
  rw [hg.1, hg.2.1] at hk
  simp only [Hole.stop] at hk
  exact HeapW.free (by omega) (by omega) fun b hb hm => by
    have := disj_head hg.2.2.1 hb
    simp only [Disj, Hole.stop, Hole.Mem] at this hm; omega

/-- **`Kept` through a store into the new block.** -/
theorem Kept.setMem {env : EnvH} {live : List Hole} {g' : LHeap} {q sz : Nat} {top ret : Word}
    {regs : Reg → Word} {m M : MachineState} (h : Kept env live g' q sz top ret regs m M)
    (hlim : env.stackLimit.toNat + 48 ≤ top.toNat) {y : Word} (h1 : q ≤ y.toNat) (h2 : y.toNat < q + sz) (v : Word) :
    Kept env live g' q sz top ret regs m (M.setMem y v) := by
  obtain ⟨hA, hFr, hSv, hSt, hW, hcd⟩ := h
  have hk := hA.1.2.2.1.block _ (List.mem_cons_self ..)
  rw [hA.1.1, hA.1.2.1] at hk
  simp only [Hole.stop] at hk
  have hly := env.layout
  have hao := env.alloc_ok.2.2.1
  have hss := env.stat_le_stack
  refine ⟨Auto.allocAt_setMem hA (Auto.keepA_live hA.1 (by omega) (List.mem_cons_self ..)
      (by simp only [Hole.Mem, Hole.stop]; omega)), fun z hz => ?_, fun z hz1 hz2 => ?_,
    EnvH.static_setMem hSt (.inl (by omega)), hW.after (by simp), by simp [hcd]⟩
  · rw [MachineState.getMem_setMem_ne fun e => hz (by rw [e]; exact heapW_of_blk hA.1 h1 h2)]; exact hFr z hz
  · rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by omega))]; exact hSv z hz1 hz2

/-- **An `Option<E>` kept** by a memory that keeps its 24 bytes. -/
theorem optEAt_keep {M M' : MachineState} {w : Word} {o : Option (Word × Word)} (hw : w.toNat + 24 ≤ 2 ^ 64)
    (hf : ∀ y : Word, w.toNat ≤ y.toNat → y.toNat < w.toNat + 24 → M'.getMem y = M.getMem y)
    (h : OptEAtH M w o) : OptEAtH M' w o := by
  have hf' : ∀ c : Nat, c < 24 → M'.getMem (w + BitVec.ofNat 64 c) = M.getMem (w + BitVec.ofNat 64 c) :=
    fun c hc => hf _ (by rw [toNat_add_lt (by omega)]; omega) (by rw [toNat_add_lt (by omega)]; omega)
  have eb : ∀ c d : Nat, w + BitVec.ofNat 64 c + BitVec.ofNat 64 d = w + BitVec.ofNat 64 (c + d) :=
    fun c d => by rw [BitVec.add_assoc, BitVec.ofNat_add]
  cases o with
  | none =>
    simp only [OptEAtH] at h ⊢
    rw [hf' _ (by decide)]; exact h
  | some e =>
    simp only [OptEAtH, EAtH] at h ⊢
    obtain ⟨h0, h1, h2⟩ := h
    refine ⟨by rw [hf' _ (by decide)]; exact h0, ?_, ?_⟩
    · rw [eb, hf' _ (by decide), ← eb]; exact h1
    · rw [eb, hf' _ (by decide), ← eb]; exact h2

/-- **Three words stored from `x`** make the `Option<E>` whose tag and limbs they are (`Some` reads all three, `None`
the tag alone). -/
theorem optEAt_stores {M : MachineState} {x t a b : Word} {o : Option (Word × Word)}
    (h : match o with
      | none => t = 0#64
      | some e => t = 1#64 ∧ a = e.1 ∧ b = e.2) :
    OptEAtH (((M.setMem x t).setMem (x + 8#64) a).setMem (x + 16#64) b) x o := by
  have n8 : x ≠ x + 8#64 := fun e => by have := congrArg BitVec.toNat e; simp [BitVec.toNat_add] at this; omega
  have n16 : x ≠ x + 16#64 := fun e => by have := congrArg BitVec.toNat e; simp [BitVec.toNat_add] at this; omega
  have n816 : x + 8#64 ≠ x + 16#64 := fun e => by
    have := congrArg BitVec.toNat e; simp [BitVec.toNat_add] at this; omega
  have e8 : x + BitVec.ofNat 64 8 + BitVec.ofNat 64 8 = x + 16#64 := by rw [BitVec.add_assoc]; rfl
  cases o with
  | none =>
    simp only [OptEAtH] at h ⊢
    simp [MachineState.getMem_setMem_ne n8, MachineState.getMem_setMem_ne n16, h]
  | some e =>
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp only [OptEAtH, EAtH, GenF.Layouts.OptionE.tagOffset, GenF.Layouts.OptionE.Some.f0, GenF.Layouts.E.c0,
      GenF.Layouts.E.c1, GenF.Layouts.OptionE.Some.tag, BitVec.add_zero, e8]
    refine ⟨?_, ?_, ?_⟩
    · rw [MachineState.getMem_setMem_ne n16, MachineState.getMem_setMem_ne n8, MachineState.getMem_setMem_eq]
    · rw [show x + BitVec.ofNat 64 8 = x + 8#64 from rfl, MachineState.getMem_setMem_ne n816,
        MachineState.getMem_setMem_eq]
    · rw [MachineState.getMem_setMem_eq]

/-- **The element's three words copied to `x`** make the same `Option<E>` there. -/
theorem optEAt_copy {M M' : MachineState} {a x : Word} {o : Option (Word × Word)} (h : OptEAtH M a o) :
    OptEAtH (((M'.setMem x (M.getMem a)).setMem (x + 8#64) (M.getMem (a + 8#64))).setMem (x + 16#64)
      (M.getMem (a + 16#64))) x o := by
  apply optEAt_stores
  cases o with
  | none => simpa [OptEAtH] using h
  | some e =>
    simp only [OptEAtH, EAtH, GenF.Layouts.OptionE.tagOffset, GenF.Layouts.OptionE.Some.f0, GenF.Layouts.E.c0,
      GenF.Layouts.E.c1, GenF.Layouts.OptionE.Some.tag, BitVec.add_zero] at h
    obtain ⟨h0, h1, h2⟩ := h
    exact ⟨h0, h1, by rw [← h2, BitVec.add_assoc]; rfl⟩

/-- **A slot and a block in the entry's write set are apart** when the slot is unwritten. -/
theorem apart_of_unw {env : EnvH} {live : List Hole} {regs : Reg → Word} {m : MachineState} {s : Word} {k q n : Nat}
    (hu : Unwritten env live regs m s k) (hk : 0 < k) (hs : s.toNat + k ≤ 2 ^ 64)
    (hb : ∀ y : Word, q ≤ y.toNat → y.toNat < q + n → HeapW env live [] (fun _ _ _ => False) regs m y) :
    n = 0 ∨ q + n ≤ s.toNat ∨ s.toNat + k ≤ q := by
  by_contra hc
  have hy : (BitVec.ofNat 64 (max s.toNat q)).toNat = max s.toNat q := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  exact hu (BitVec.ofNat 64 (max s.toNat q)) (by omega) (by omega) (hb _ (by omega) (by omega))

end Rv64mc.ProofF.Runtime.FromElemOpt

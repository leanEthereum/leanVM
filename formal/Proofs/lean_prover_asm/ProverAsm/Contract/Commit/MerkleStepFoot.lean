module

public import ProverAsm.Contract.Commit.MerkleAdmissible

/-!
# The Merkle sink's steps, one at a time: footprint, heap, mapped memory

`merkle_sinkAdmissible` bounds a whole claim's writes (`eff_footB`). These lemmas bound each STEP of a claim
(`cstep`), with the same footprints `W` (the header words, the nodes and counters) and blocks `B` (the bytes
of `Arena` in the flags' block of the memory after the step), and the heap `merkleHeap`:

- `cstep_footB`: a step writes only `W` and `B` of its result;
- `cstep_heap`: the heap after a step holds only bytes of the heap before it or of `Arena` (the job's `Fresh`);
- `mStepsL_cstep`: every step of a claim is a `cstep` of one of its tasks.

They are the Merkle side of the held draft `drafts/sink-r1prime.diff` (per-step confinement in
`SinkAdmissible`'s linearizable branch). Mapped memory stays mapped along a step: `cstep_kept`.
-/

namespace ProverAsm.Contract.Commit.Merkle

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Model.Merkle.Builder

@[expose] public section

section
variable {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat}
  {Arena Free : BitVec 64 → Prop} {a : BitVec 64}

/-- **A claim's flag `xchg` and allocation keep every byte off the header words and off `Arena`**, when the
claim does not skip: the flag is in the flags' block, `G0` bytes of `Arena` (allocated before, or at `a`). -/
theorem claimMem_arena (hfa : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) {d : DataMem} {t : Nat}
    (hs : ¬ Skip cx p Arena d t) {q : BitVec 64} (hH : ¬ HdrW p q) (hA : ¬ Arena q) :
    (claimMem cx p (fun _ ↦ a) d t).get? q = d.get? q := by
  have ht : t < cx.G0 := Nat.lt_of_not_le fun h ↦ hs (.inl h)
  have har : ∀ i < cx.G0, Arena (flagsPtr p (preClaim cx p (fun _ ↦ a) d) + BitVec.ofNat 64 i) := by
    unfold preClaim
    split
    · rename_i ho
      have h2 : FlagsIn p Arena d ∧ flagsLen p d = cx.G0 :=
        Classical.byContradiction fun h ↦ hs (.inr ⟨ho, .inr h⟩)
      exact fun i hi ↦ h2.1.2 i (by rw [h2.2]; exact hi)
    · exact fun i hi ↦ by rw [initFlags_ptr]; exact hfa i hi
  have hne : ¬ (q - (flagsPtr p (preClaim cx p (fun _ ↦ a) d) + BitVec.ofNat 64 t)).toNat < 1 :=
    fun h ↦ hA (by rw [eq_of_sub_lt_one h]; exact har t ht)
  rw [claimMem_eq, setFlag_get, ite_eq_right hne]
  unfold preClaim
  split
  · rfl
  · have h4 : ¬ (q - (p + BitVec.ofNat 64 mbOnce)).toNat < 4 := fun h ↦ hH (.inr (inRange_once_F h))
    have h8 : ¬ (q - (p + BitVec.ofNat 64 mbFlagsLen)).toNat < 8 := fun h ↦
      hH (.inr (inRange_mono h (by decide)))
    have hP : ¬ (q - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat < 8 := fun h ↦ hH (.inl h)
    have hG : ¬ (q - a).toNat < cx.G0 := fun h ↦ hA (by rw [eq_add_of_inRange (n := cx.G0) h]; exact hfa _ h)
    rw [initFlags_get, ite_eq_right h4, ite_eq_right h8, ite_eq_right hP, ite_eq_right hG]

/-- **A claim's step writes only the header words, the nodes and counters and the bytes of `Arena` in its
result's flags' block** (per-step `ConfinedB`, the footprints and blocks of `merkle_sinkAdmissible`). -/
theorem cstep_footB (hL : Layout p base uptr N cut Arena Free) (hfa : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (c : Claim) (t : Nat) (s : DataMem × MLoc) :
    SameOutside s.1 (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t s).1 (fun q ↦
      (HdrW p q ∨ InBuilder base uptr N cut q) ∨
        (FlagsBlk p (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t s).1 q ∧ Arena q)) := by
  intro q hq
  have hH : ¬ HdrW p q := fun h ↦ hq (.inl (.inl h))
  have hB : ¬ InBuilder base uptr N cut q := fun h ↦ hq (.inl (.inr h))
  have hstep := (cstep_foot (cx := cx) hL hfa c t s).1 q hH hB
  by_cases hF : FlagsBlk p (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t s).1 q
  · have hA : ¬ Arena q := fun h ↦ hq (.inr ⟨hF, h⟩)
    unfold cstep
    split
    · exact memStep_get _ _ hB
    · split
      · rfl
      · rename_i hs
        exact (memStep_get _ _ hB).trans (claimMem_arena hfa hs hH hA)
  · exact hstep hF

/-- The heap's bytes are the flags' block's. -/
theorem heapAt_merkleHeap {d : DataMem} {q : BitVec 64} :
    HeapAt (merkleHeap p) d q ↔ FlagsBlk p d q := by
  unfold HeapAt merkleHeap FlagsBlk OnceDone
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

/-- **The heap after a step holds only bytes of the heap before it or of `Arena`** (the job's `Fresh`). -/
theorem cstep_heap (hfa : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hL : Layout p base uptr N cut Arena Free)
    (c : Claim) (t : Nat) (s : DataMem × MLoc) {q : BitVec 64}
    (h : HeapAt (merkleHeap p) (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t s).1 q) :
    HeapAt (merkleHeap p) s.1 q ∨ Arena q := by
  rw [heapAt_merkleHeap] at h ⊢
  rcases cstep_flagsBlk hL hfa c t s h with h1 | ⟨i, hi, rfl⟩
  · exact .inl h1
  · exact .inr (hfa i hi)

/-- **`MerkleSame` absorbs a change of scratch bytes, at a claim's result** (route (a′) of the deep pass's `Same`,
`JobSpecInLive.of_outside`'s conversion): from `d'` the same as the result `e` and `d` equal to `d'` but on bytes
`C` of the scratch cells `Free`, `d` is the same as `e`, when the result's flags, once allocated, are in `Arena`.
No law of `MerkleSame`: the flags-in-`Arena` guard is the result's (`hfe`), carried to `d'` by `MerkleSame.flagsIn`
and to `d` by the header, which `C` misses; then `same_of_free` and transitivity. -/
theorem merkle_conv (cx : Ctx) (hL : Layout p base uptr N cut Arena Free) (hAF : ∀ q, Arena q → ¬ Free q)
    {C : BitVec 64 → Prop} (hC : ∀ q, C q → Free q) {e : DataMem} (hfe : OnceDone p e → FlagsIn p Arena e)
    {d d' : DataMem} (hdd : SameOutside d d' C) (hb : MerkleSame p Arena Free d' e) :
    MerkleSame p Arena Free d e := by
  have hs : SameOutside d d' Free := fun q hq ↦ hdd q fun h ↦ hq (hC q h)
  have hh : ∀ i < mbBytes, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ hs _ (hL.hdr i hi).2.2
  obtain ⟨e1, -, -, e4, -⟩ := hdr_words (cx := cx) (Arena := Arena) hh
  have hfl : OnceDone p d → FlagsIn p Arena d := fun ho ↦ by
    have ho' : OnceDone p d' := e1.mpr ho
    exact e4.mp ((hb.flagsIn ho').mpr (hfe (hb.once_iff.mp ho')))
  exact (same_of_free (cx := cx) hL hAF hfl hs).trans hb

/-! ## The flags in `Arena`, a readiness (route (i) for `SinkInv`'s heap off the job's regions) -/

/-- **The flags, once allocated, are in `Arena`.** -/
def FlagsGuard (p : BitVec 64) (Arena : BitVec 64 → Prop) (d : DataMem) : Prop := OnceDone p d → FlagsIn p Arena d

/-- **The heap is off bytes `X` that `Arena` misses**, under the guard: the heap is the flags' block. -/
theorem heapOff_of_guard {d : DataMem} (hg : FlagsGuard p Arena d) {X : BitVec 64 → Prop}
    (hX : ∀ q, Arena q → ¬ X q) {q : BitVec 64} (hq : HeapAt (merkleHeap p) d q) : ¬ X q := by
  rw [heapAt_merkleHeap] at hq
  obtain ⟨ho, hin⟩ := hq
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
  exact hX _ ((hg ho).2 i hi)

/-- **The heap stays off bytes `X` that `Arena` misses, across the renaming** (`HoGuard.same`'s heap part for the
Merkle sink, rev 7's (D) line 1): a flags' block in `Arena` is off `X`; one outside `Arena` is the same block
in both memories (`MerkleSame.ptrKept`), so off `X` as it was. No guard that the flags are in `Arena`: a block an
earlier transform allocated is covered. -/
theorem MerkleSame.heapOff {d d' : DataMem} (h : MerkleSame p Arena Free d d') {X : BitVec 64 → Prop}
    (hX : ∀ q, Arena q → ¬ X q) (hoff : ∀ q, HeapAt (merkleHeap p) d q → ¬ X q) :
    ∀ q, HeapAt (merkleHeap p) d' q → ¬ X q := by
  intro q hq
  rw [heapAt_merkleHeap] at hq
  obtain ⟨ho', hin⟩ := hq
  have ho := h.once_iff.mpr ho'
  by_cases hf : FlagsIn p Arena d'
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
    exact hX _ (hf.2 i hi)
  · obtain ⟨e, l⟩ := h.block_eq ho fun h1 ↦ hf ((h.flagsIn ho).mp h1)
    exact hoff q (heapAt_merkleHeap.mpr ⟨ho, by rw [e, l]; exact hin⟩)

/-- **`MerkleSame` keeps the guard.** -/
theorem FlagsGuard.same {d d' : DataMem} (hg : FlagsGuard p Arena d) (h : MerkleSame p Arena Free d d') :
    FlagsGuard p Arena d' := fun ho' ↦
  have ho := h.once_iff.mpr ho'
  (h.flagsIn ho).mp (hg ho)

/-- **A change off the header keeps the guard** (the scratch cells `Free`, the header off them). -/
theorem FlagsGuard.of_hdr (cx : Ctx) {d d' : DataMem} (hg : FlagsGuard p Arena d)
    (hh : ∀ i < mbBytes, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    FlagsGuard p Arena d' := fun ho' ↦ by
  obtain ⟨e1, -, -, e4, -⟩ := hdr_words (cx := cx) (Arena := Arena) hh
  exact e4.mpr (hg (e1.mp ho'))

/-- **A claim's step keeps the guard**, its flags placed at `a`, `G0` bytes of `Arena` that do not wrap. -/
theorem FlagsGuard.of_cstep (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (c : Claim) (t : Nat) (s : DataMem × MLoc)
    (hg : FlagsGuard p Arena s.1) : FlagsGuard p Arena (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t s).1 := by
  unfold cstep
  split
  · exact hg.of_hdr cx (memStep_hdr hL _ _)
  · split
    · exact hg
    · rename_i hs
      have ht : t < cx.G0 := Nat.lt_of_not_le fun h ↦ hs (.inl h)
      have hpre : FlagsGuard p Arena (preClaim cx p (fun _ ↦ a) s.1) := by
        unfold preClaim
        split
        · exact hg
        · exact fun _ ↦ ⟨by rw [initFlags_ptr, initFlags_len]; exact hfa.1,
            fun i hi ↦ by rw [initFlags_ptr]; rw [initFlags_len] at hi; exact hfa.2 i hi⟩
      have har : Arena (flagsPtr p (preClaim cx p (fun _ ↦ a) s.1) + BitVec.ofNat 64 t) := by
        unfold preClaim
        split
        · rename_i ho
          have h2 : FlagsIn p Arena s.1 ∧ flagsLen p s.1 = cx.G0 :=
            Classical.byContradiction fun h ↦ hs (.inr ⟨ho, .inr h⟩)
          exact h2.1.2 t (by rw [h2.2]; exact ht)
        · rw [initFlags_ptr]; exact hfa.2 t ht
      have h1 : FlagsGuard p Arena (claimMem cx p (fun _ ↦ a) s.1 t) :=
        hpre.of_hdr cx fun i hi ↦ by rw [claimMem_eq]; exact setFlag_hdr hL har hi
      exact h1.of_hdr cx (memStep_hdr hL _ _)

/-- **A claim's steps keep the guard.** -/
theorem FlagsGuard.of_steps (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (c : Claim) :
    ∀ (ts : List Nat) (s : DataMem × MLoc), FlagsGuard p Arena s.1 →
      FlagsGuard p Arena (runSteps (ts.map (cstep cx p base uptr N cut Arena (fun _ ↦ a) c)) s).1
  | [], _, hg => hg
  | t :: ts, s, hg => FlagsGuard.of_steps hL hfa c ts _ (hg.of_cstep hL hfa c t s)

/-- **The Merkle sink's call keeps the guard** (`merkleEff`, any rows): the flags of its result, once allocated,
are in `Arena` when they were before (`hfe` of route (a′), from the claim's start). -/
theorem FlagsGuard.of_merkleEff (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (f : Nat) (xs : List K) {d : DataMem}
    (hg : FlagsGuard p Arena d) : FlagsGuard p Arena (merkleEff cx p base uptr N cut Arena a f xs d) :=
  FlagsGuard.of_steps hL hfa _ _ _ hg

/-- **Every step of a claim is a `cstep` of one of its tasks.** -/
theorem mStepsL_cstep {first : Nat} {c : Claim} {f : DataMem × MLoc → DataMem × MLoc}
    (h : f ∈ Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) :
    ∃ t, f = cstep cx p base uptr N cut Arena (fun _ ↦ a) c t := by
  obtain ⟨t, -, rfl⟩ := List.mem_map.mp h
  exact ⟨t, rfl⟩

end

end

end ProverAsm.Contract.Commit.Merkle

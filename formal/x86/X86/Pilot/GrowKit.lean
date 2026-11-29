module

public import X86.Spec.Alloc

/-!
# A vector's growth: what the allocator did

`Moved d d' p0 n0 p n al`: the block of `n0` bytes at `p0` (none when `n0 = 0`) moved to a block of `n` bytes at `p`,
nonnull, aligned to `al`, holding the old block's first `min n0 n` bytes; its bytes past the old block were not data
memory, the old block's bytes past it no longer are; the registry's entry moved. `__rust_alloc` gives it with
`n0 = 0` (`moved_of_fresh`), `__rust_realloc` with the old block. It carries back over writes before the call
(`Moved.pre`) and forward over writes after it (`Moved.post`) that miss the blocks.
-/

namespace X86.Pilot.GrowKit

open X86 X86.Alloc X86.AllocModel

@[expose] public section

variable [AllocModel]

/-- The block `(p0, n0)` moved to `(p, n)`, aligned to `al`. -/
def Moved (d d' : DataMem) (p0 : BitVec 64) (n0 : Nat) (p : BitVec 64) (n al : Nat) : Prop :=
  p ≠ 0 ∧ NoWrap p n ∧ Mapped d' p n ∧ Apart p n base size ∧ p.toNat % al = 0 ∧
    (∀ i < min n0 n, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p0 + BitVec.ofNat 64 i)) ∧
    (∀ i < n, ¬InRange p0 n0 (p + BitVec.ofNat 64 i) → d.get? (p + BitVec.ofNat 64 i) = none) ∧
    (∀ i < n0, ¬InRange p n (p0 + BitVec.ofNat 64 i) → d'.get? (p0 + BitVec.ofNat 64 i) = none) ∧
    live d' p = some n ∧ (n0 ≠ 0 → p0 ≠ p → live d' p0 = none) ∧
    (∀ q, (n0 ≠ 0 → q ≠ p0) → q ≠ p → live d' q = live d q)

/-- A fresh block is a move from nothing. -/
theorem moved_of_fresh {d d' : DataMem} {p p0 : BitVec 64} {n al : Nat} (hp : p ≠ 0) (hF : Fresh d d' p n)
    (hal : p.toNat % al = 0) (hA : Adds d d' p n) : Moved d d' p0 0 p n al :=
  ⟨hp, hF.1, hF.2.2.1, hF.2.2.2, hal, fun i hi => absurd hi (by omega), fun i hi _ => hF.2.1 i hi,
    fun i hi => absurd hi (by omega), hA.1, fun h => absurd rfl h, fun q _ hq => hA.2 q hq⟩

/-- **Back over writes before the call** that miss the old block, in bytes that were data memory. -/
theorem Moved.pre {d0 d1 d2 : DataMem} {p0 p : BitVec 64} {n0 n al : Nat} (hm : Moved d1 d2 p0 n0 p n al)
    {X : BitVec 64 → Prop} (h01 : SameOutside d0 d1 X) (hX : ∀ q, X q → (d0.get? q).isSome) (hk : Kept d0 d1)
    (hl : ∀ q, live d1 q = live d0 q) (hp0 : ∀ i < n0, ¬X (p0 + BitVec.ofNat 64 i)) : Moved d0 d2 p0 n0 p n al := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hm
  refine ⟨h1, h2, h3, h4, h5, fun i hi => (h6 i hi).trans (h01 _ (hp0 i (by omega))), fun i hi hn => ?_, h8, h9,
    h10, fun q hq hq' => (h11 q hq hq').trans (hl q)⟩
  have e := h7 i hi hn
  by_cases hq : X (p + BitVec.ofNat 64 i)
  · have := hk _ (hX _ hq)
    rw [e] at this
    exact absurd this (by decide)
  · rw [← h01 _ hq]; exact e

/-- **Forward over writes after the call** to bytes that were data memory outside the old block, still data memory. -/
theorem Moved.post {d1 d2 d3 : DataMem} {p0 p : BitVec 64} {n0 n al : Nat} (hm : Moved d1 d2 p0 n0 p n al)
    {Y : BitVec 64 → Prop} (h23 : SameOutside d2 d3 Y) (hY : ∀ q, Y q → (d1.get? q).isSome ∧ ¬InRange p0 n0 q)
    (hY2 : ∀ q, Y q → (d2.get? q).isSome) (hk : Kept d2 d3) (hl : ∀ q, live d3 q = live d2 q) :
    Moved d1 d3 p0 n0 p n al := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hm
  have hnY : ∀ i < n, ¬Y (p + BitVec.ofNat 64 i) := fun i hi hq => by
    obtain ⟨hs, hn⟩ := hY _ hq
    rw [h7 i hi hn] at hs
    exact absurd hs (by decide)
  refine ⟨h1, h2, h3.of_kept hk, h4, h5, fun i hi => (h23 _ (hnY i (by omega))).trans (h6 i hi), h7,
    fun i hi hn => ?_, (hl p).trans h9, fun a b => (hl p0).trans (h10 a b),
    fun q hq hq' => (hl q).trans (h11 q hq hq')⟩
  have e := h8 i hi hn
  have hq : ¬Y (p0 + BitVec.ofNat 64 i) := fun hq => by
    have := hY2 _ hq
    rw [e] at this
    exact absurd this (by decide)
  rw [h23 _ hq]; exact e

/-- A byte that was data memory outside the old block is not in the new one. -/
theorem Moved.not_new {d d' : DataMem} {p0 p : BitVec 64} {n0 n al : Nat} (hm : Moved d d' p0 n0 p n al)
    {q : BitVec 64} (hq : (d.get? q).isSome) (hq0 : ¬InRange p0 n0 q) : ¬InRange p n q := by
  intro h
  have e : p + BitVec.ofNat 64 (q - p).toNat = q := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have := hm.2.2.2.2.2.2.1 _ h (by rw [e]; exact hq0)
  rw [e] at this
  rw [this] at hq
  exact absurd hq (by decide)

/-- The registry kept by writes that miss it. -/
theorem live_of_same {d d' : DataMem} {X : BitVec 64 → Prop} (h : SameOutside d d' X)
    (hX : ∀ i < size, ¬X (base + BitVec.ofNat 64 i)) : ∀ q, live d' q = live d q :=
  fun _ => by rw [live_congr fun i hi => h _ (hX i hi)]

omit [AllocModel] in
/-- A byte not data memory after writes to data memory and nothing freed was not before. -/
theorem none_back {d d' : DataMem} {X : BitVec 64 → Prop} (hX : ∀ q, X q → (d.get? q).isSome)
    (hf : SameOutside d d' X) (hk : Kept d d') {q : BitVec 64} (hq : d'.get? q = none) : d.get? q = none := by
  by_cases h : X q
  · have := hk _ (hX q h)
    rw [hq] at this
    exact absurd this (by decide)
  · rw [← hf q h]; exact hq

end

end X86.Pilot.GrowKit

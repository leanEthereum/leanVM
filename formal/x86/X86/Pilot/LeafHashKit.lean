module

public import X86.Pilot.LeafHashDefs

/-!
# `LeafHasher::hash`: geometry

The frame `B` (from `from_elem`'s return address up, 136 bytes), the stack `KOf` below the return address, and the
images' end below `2 ^ 64` from the registry at the top (`end_lt`).
-/

namespace X86.Pilot.LeafHash

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.HashManyCall

@[expose] public section

section
variable [AllocModel] [XHost]

/-- The frame's base: `from_elem`'s return address. -/
def B (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 128

omit [XHost] in
/-- A fresh block apart from a registry at the top of the address space ends at an address. -/
theorem end_lt (htop : InRange base size (BitVec.allOnes 64)) {p : BitVec 64} {n : Nat}
    (hA : Apart p n base size) : p.toNat + n < 2 ^ 64 := by
  have hb := base_nw (self := ‹AllocModel›)
  unfold InRange at htop
  unfold NoWrap at hb
  unfold Apart at hA
  rw [BitVec.toNat_sub, BitVec.toNat_allOnes] at htop
  have := p.isLt
  have := base.isLt
  omega

/-- The stack's places as numbers. -/
theorem geo {m : MachineData} (hpre : Pre m) :
    (KOf (rspOf m)).toNat = (rspOf m).toNat - (stack + 3152) ∧ (B m).toNat = (rspOf m).toNat - 128 ∧
      stack + 3160 ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
  have h := hpre.kLo
  have hn := hpre.kNw
  have hk : (KOf (rspOf m)).toNat = (rspOf m).toNat - (stack + 3152) := toNat_below (by omega)
  unfold NoWrap at hn
  exact ⟨hk, toNat_below (by omega), h, by omega⟩

/-- The images' length, `n * image`. -/
def lenL (m : MachineData) : Nat := imOf m.dmem (sfOf m) * (nOf m).toNat

/-- The images' block at `p` in `d`: for a zero length dangling (1), the registry kept, else fresh, nonnull, in the
registry. -/
structure Blk (m : MachineData) (p : BitVec 64) (d : DataMem) : Prop where
  z : lenL m = 0 → p = BitVec.ofNat 64 1 ∧ ∀ q, live d q = live m.dmem q
  nz : lenL m ≠ 0 → p ≠ 0 ∧ Alloc.Fresh m.dmem d p (lenL m) ∧ Adds m.dmem d p (lenL m)

/-- What the function may have written: the stack, the registry, the images. -/
def Fr (m : MachineData) (p q : BitVec 64) : Prop :=
  InRange (KOf (rspOf m)) (stack + 3152) q ∨ InRange base size q ∨ InRange p (lenL m) q

omit [XHost] in
theorem Blk.keep {m : MachineData} {p : BitVec 64} {d d' : DataMem} (h : Blk m p d) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ i < size, ¬X (base + BitVec.ofNat 64 i)) (hk : Kept d d') : Blk m p d' := by
  have hl : ∀ q, live d' q = live d q := live_eq hf hX
  refine ⟨fun h0 => ⟨(h.z h0).1, fun q => (hl q).trans ((h.z h0).2 q)⟩, fun h0 => ?_⟩
  obtain ⟨h1, ⟨f1, f2, f3, f4⟩, a1, a2, a3⟩ := h.nz h0
  exact ⟨h1, ⟨f1, f2, f3.of_kept hk, f4⟩, by rw [hl]; exact a1, fun q hq => (hl q).trans (a2 q hq), a3⟩

/-- The frame: mapped in any memory keeping the entry's, not wrapping. -/
theorem frame_ok {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) :
    Mapped d (B m) 136 ∧ NoWrap (B m) 136 := by
  obtain ⟨g0, g1, g2, g3⟩ := geo hpre
  exact part_ok hpre.kMap hpre.kNw hk (by omega) (by omega)

end

end

end X86.Pilot.LeafHash

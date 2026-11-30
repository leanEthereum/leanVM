module

public import X86.Pilot.LayoutOfMidPost3

/-!
# `cpu::layout::layout_of`: the `Vec<Block>`s through a `table_blocks` call

A range fresh at the entry, data memory, off the registry and apart from side `s`'s old buffers keeps its bytes
(`keepR`). Side `s`'s `Vec<Block>` holds its old blocks moved and the new ones (`sideS`); the other sides' are kept
(`sideO`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

theorem in_self {p : BitVec 64} {n b : Nat} (h : NoWrap p n) (hb : b < n) : InRange p n (p + BitVec.ofNat 64 b) := by
  have h' := h
  unfold NoWrap at h'
  rw [inRange_iff h, toNat_add_ofNat _ _ (by omega_only [h', hb])]
  omega_only [hb]

variable [XHost] [AllocModel]

section
variable {m md : MachineData} {t : Nat} {d0 : DataMem} {s : Nat} {d' : DataMem} {ps : Nat → BitVec 64}

/-- A range apart from side `s`'s old `Vec<Block>` buffer is off it. -/
theorem MS.offO (hms : MS m t d0 s md.dmem) (hs : s < 3) {A : BitVec 64} {n : Nat} (hA : NoWrap A n)
    (h : capAt md.dmem (vo m s) ≠ 0 → Apart A n (ptrAt md.dmem (vo m s)) (capAt md.dmem (vo m s) * 80)) :
    ∀ b < n, ¬OBs m s md.dmem (A + BitVec.ofNat 64 b) := fun _ hb =>
  notIn_blk fun hc => not_inRange_of_apart (h hc) hA ((hms.buf s hs).2.2.2 hc).2.2.2.1 hb

/-- A range apart from side `s`'s `Vec<Vec<Coord>>` buffer is off it. -/
theorem MS.offV (hms : MS m t d0 s md.dmem) (hs : s < 3) {A : BitVec 64} {n : Nat} (hA : NoWrap A n)
    (h : capAt md.dmem (hv m s) ≠ 0 → Apart A n (ptrAt md.dmem (hv m s)) (capAt md.dmem (hv m s) * 24)) :
    ∀ b < n, ¬VB m s md.dmem (A + BitVec.ofNat 64 b) := fun _ hb =>
  notIn_blk fun hc => not_inRange_of_apart (h hc) hA ((hms.vv s hs (Nat.le_refl _)).own hc).2.2.2.1 hb

/-- **A range kept**: fresh at the entry, data memory, off the registry and side `s`'s old buffers. -/
theorem TBX.keepR (hx : TBX m md t s d' ps) {A : BitVec 64} {n : Nat} (hA : NoWrap A n) (hm : Mapped md.dmem A n)
    (hf : ∀ b < n, m.dmem.get? (A + BitVec.ofNat 64 b) = none) (hO : ∀ b < n, ¬OBs m s md.dmem (A + BitVec.ofNat 64 b))
    (hV : ∀ b < n, ¬VB m s md.dmem (A + BitVec.ofNat 64 b)) (hg : Apart A n base size) :
    ∀ b < n, d'.get? (A + BitVec.ofNat 64 b) = md.dmem.get? (A + BitVec.ofNat 64 b) := fun b hb =>
  hx.keep _ (hm b hb) (.inl (hf b hb)) (hO b hb) (hV b hb) (not_inRange_of_apart hg hA AllocModel.base_nw hb)

/-- **Another side's `Vec<Block>` buffer kept.** -/
theorem bufKeep (hms : MS m t d0 s md.dmem) (hs : s < 3) (hx : TBX m md t s d' ps) {i : Nat} (hi : i < 3)
    (hne : i ≠ s) (hc : capAt md.dmem (vo m i) ≠ 0) :
    ∀ b < capAt md.dmem (vo m i) * 80, d'.get? (ptrAt md.dmem (vo m i) + BitVec.ofNat 64 b) =
      md.dmem.get? (ptrAt md.dmem (vo m i) + BitVec.ofNat 64 b) := by
  obtain ⟨-, -, -, b4⟩ := hms.buf i hi
  obtain ⟨-, -, c3, c4, c5, c6⟩ := b4 hc
  exact hx.keepR c4 c3 c6 (hms.offO hs c4 fun hc' => hms.ap i hi s hs hne hc hc')
    (hms.offV hs c4 fun hc' => apart_symm (hms.vb s hs i hi (Nat.le_refl _) hc' hc)) c5

end

end

end X86.Pilot.LayoutOf

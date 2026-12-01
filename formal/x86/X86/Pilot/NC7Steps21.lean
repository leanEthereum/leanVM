module

public import X86.Pilot.NC7Steps20

/-!
# `New_call_7`: the task's end (44)

The output's `Vec` to slot `g` (`len`, `ptr`, `len`), `g + 1` and its multiples to the frame, then the next task's
head (58) or the exit (593) (`t44`).
-/

namespace X86.Pilot.NC7Steps21

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.New_call_d2ffa4e2 X86.Pilot.NC7Walks X86.Pilot.NC7Model
  X86.Pilot.NC7Inv1 X86.Pilot.NC7Inv2 X86.Pilot.NC7Steps1 X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps3
  X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Steps7 X86.Pilot.NC7Steps8 X86.Pilot.NC7Steps16
  X86.Pilot.NC7Steps17 X86.Pilot.NC7Steps19 X86.Pilot.NC7Facts3

@[expose] public section

variable [XHostV] [AllocModel]

/-- Slot `g`'s place: in the range's slots, apart from the frame. -/
theorem slot_facts {m : MachineData} (hpre : Pre m) {g : Nat} (h1 : sOf m ≤ g) (h2 : g < eOf m) :
    slot m g = slot m (sOf m) + BitVec.ofNat 64 (24 * (g - sOf m)) ∧ NoWrap (slot m g) 24 ∧
      Apart (G m) 41720 (slot m g) 24 ∧ Mapped m.dmem (slot m g) 24 := by
  have hs := slot_add h1 0
  rw [BitVec.add_zero, Nat.add_zero] at hs
  have hl : 24 * (g - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by have := slot_lt h1 h2 (o := 23) (by decide); omega
  obtain ⟨-, hnG⟩ := mapG hpre (Kept.refl _)
  refine ⟨hs, hs ▸ hpre.oNw.shift hl (by decide),
    hs ▸ (apartG hpre hpre.fO hpre.oNw (by omega)).part hnG hpre.oNw hl (by decide) (by decide),
    hs ▸ hpre.oMap.shift hl⟩

/-- Slot `g`'s bytes are among the first `g + 1` slots'. -/
theorem slot_in {m : MachineData} (hpre : Pre m) {g : Nat} (h1 : sOf m ≤ g) (h2 : g < eOf m) {q : BitVec 64}
    (h : InRange (slot m g) 24 q) : InRange (slot m (sOf m)) (24 * (g + 1 - sOf m)) q := by
  obtain ⟨hs, hn, -, -⟩ := slot_facts hpre h1 h2
  have hl : 24 * (g - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by have := slot_lt h1 h2 (o := 23) (by decide); omega
  have hon := hpre.oNw
  unfold NoWrap at hn hon
  rw [hs] at h hn
  rw [toNat_add_ofNat _ _ (by omega)] at hn
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h
  rw [inRange_iff (by omega)]
  omega

/-- Slot `g`'s bytes are not an earlier slot's. -/
theorem slot_ne {m : MachineData} (hpre : Pre m) {g g' : Nat} (h1 : sOf m ≤ g') (hg : g' < g) (h2 : g < eOf m)
    {o : Nat} (ho : o < 24) : ¬InRange (slot m g) 24 (slot m g' + BitVec.ofNat 64 o) := by
  obtain ⟨hs, hn, -, -⟩ := slot_facts hpre (by omega) h2
  have hl : 24 * (g - sOf m) + 24 ≤ 24 * (eOf m - sOf m) := by
    have := slot_lt (g' := g) (by omega) h2 (o := 23) (by decide); omega
  have hon := hpre.oNw
  unfold NoWrap at hn hon
  rw [slot_add h1, hs, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
    toNat_add_ofNat _ _ (by omega)]
  omega

/-- **A slot done stays done** through writes in the frame and windows and in a later slot. -/
theorem Done.slotW {m : MachineData} (hpre : Pre m) {d d' : DataMem} (hkm : Kept m.dmem d) {g g' : Nat}
    (hD : Done m g' d) (h1 : sOf m ≤ g') (hg : g' < g) (h2 : g < eOf m) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hX : ∀ q, X q → InRange (WB m) (WIN + 41712) q ∨ InRange (slot m g) 24 q)
    (hk : Kept d d') (hl : ∀ q, live d' q = live d q) : Done m g' d' := by
  have hs : ∀ o, o < 24 → ¬X (slot m g' + BitVec.ofNat 64 o) := fun o ho h => by
    rcases hX _ h with h | h
    · rw [slot_add h1] at h
      exact slot_out hpre hkm (slot_lt h1 (by omega) ho) (.inl h)
    · exact slot_ne hpre h1 hg h2 ho h
  have hw : ∀ o, o + 8 ≤ 24 → word d' (slot m g' + BitVec.ofNat 64 o) = word d (slot m g' + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun i hi h => hs (o + i) (by omega)
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact h)
  have hc := hw 0 (by decide)
  rw [BitVec.add_zero] at hc
  have hp := hw 8 (by decide)
  have hB := hD.blk
  have hbX : ∀ i < 8 * lenOf m, ¬X (word d (slot m g' + BitVec.ofNat 64 8) + BitVec.ofNat 64 i) := fun i hi h => by
    rcases hX _ h with h | h
    · exact blk_out hpre hB hi (.inl h)
    · have := mapped_in hpre.oMap ((slot_in hpre (by omega) h2 h).mono (Nat.mul_le_mul_left _ (by omega)))
      rw [hB.fresh i hi] at this
      exact absurd this (by decide)
  refine ⟨hc.trans hD.cap, (hw 16 (by decide)).trans hD.len, ?_, fun j hj => ?_⟩
  · rw [hp]
    exact ⟨hB.ne, hB.nw, hB.map.of_kept hk, hB.rg, hB.fresh, (hl _).trans hB.lv⟩
  · rw [hp, ← hD.val j hj]
    exact hf.word fun i hi h => hbX (8 * j + i) (by omega)
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact h)

end

end X86.Pilot.NC7Steps21

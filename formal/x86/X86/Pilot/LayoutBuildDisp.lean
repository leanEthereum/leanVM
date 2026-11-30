module

public import X86.Pilot.LayoutBuildQZero
public import X86.Pilot.LayoutBuildDWalks
public import X86.Pilot.DispatchView

/-!
# `cpu::layout::build`: a dispatch from the frame

At a call of `dispatch` from the frame (RSP at `B0 m`), `dwin`: the stack `dispatch` and a task of `S` bytes need
(data memory inside the window, below the frame), its alignment, the frame's words outside its window. The outputs
of a `map_collect` over a buffer `G` of 8-byte slots: a range's bytes inside the buffer (`outIdx`, `slotIn`), fresh
at the entry (`outNone`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.End (stackWin)

@[expose] public section

/-- A byte offset inside a range. -/
theorem inOff {B : BitVec 64} {a b n : Nat} (ha : a ≤ b) (hb : b < a + n) :
    InRange (B + BitVec.ofNat 64 a) n (B + BitVec.ofNat 64 b) := by
  unfold InRange
  have := B.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- A byte of a range, its offset from the buffer. -/
theorem outIdx {B p : BitVec 64} {a n : Nat} (h : InRange (B + BitVec.ofNat 64 a) n p) (hn : a + n < 2 ^ 64) :
    a ≤ (p - B).toNat ∧ (p - B).toNat < a + n := by
  unfold InRange at h
  have := B.isLt
  have := p.isLt
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  omega

/-- Slot `i`'s bytes in range `s..e`. -/
theorem slotIn {G : BitVec 64} {s e i j : Nat} (h1 : s ≤ i) (h2 : i < e) (hj : j < 8) :
    InRange (G + BitVec.ofNat 64 (8 * s)) (8 * (e - s)) (G + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inOff (by omega) (by omega)

/-- A range's bytes are fresh at the entry. -/
theorem outNone {m : MachineData} {G p : BitVec 64} {n s e : Nat}
    (gnone : ∀ i < n, m.dmem.get? (G + BitVec.ofNat 64 i) = none)
    (h : InRange (G + BitVec.ofNat 64 (8 * s)) (8 * (e - s)) p) (hs : s ≤ e) (he : 8 * e ≤ n) (hn : n < 2 ^ 64) :
    m.dmem.get? p = none := by
  obtain ⟨h1, h2⟩ := outIdx h (by omega)
  rw [inR_eq (p := G) (a := p)]
  exact gnone _ (by omega)

section
variable [AllocModel]

/-- **The stack at a dispatch from the frame**, for a task of `S` bytes. -/
theorem dwin {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {d : MachineData}
    (hsp : rspOf d = B0 m) (hk : Kept m.dmem d.dmem) {S : Nat} (hS : S ≤ 4096) :
    StackOk d (D + S) ∧ (rspOf d).toNat % 16 = 8 ∧
      (∀ p, InRange (stackWin (D + S) d) (D + S + 8) p →
        InRange (W D m) (wN D + 8) p ∧ (m.dmem.get? p).isSome ∧ p.toNat < (F m).toNat) ∧
      (∀ p, InRange (stackWin (D + S) d) (D + S) p → InRange (W D m) (wN D) p) ∧
      ∀ o j, 16 ≤ o → o ≤ 744 → j < 8 → ¬InRange (stackWin (D + S) d) (D + S) (F m + BitVec.ofNat 64 o +
        BitVec.ofNat 64 j) := by
  have hN := nums h
  have r0 := hN.r0
  have top := hN.top
  have hb := hN.b0
  have hf := hN.f
  have hw := hN.w
  have al := h.al
  have big : stack + 752 + D + 4096 + 8 ≤ wN D := by unfold wN; omega
  have hsw : (stackWin (D + S) d).toNat = (rspOf m).toNat - 752 - (D + S) := by
    unfold stackWin
    rw [hsp, toNat_below (by rw [hb]; omega), hb]
  have e : stackWin (D + S) d = W D m + BitVec.ofNat 64 (wN D - 752 - (D + S)) := by
    apply BitVec.eq_of_toNat_eq
    rw [hsw, toNat_add_ofNat _ _ (by rw [hw]; omega), hw]
    omega
  have wnw := h.wNw
  unfold NoWrap at wnw
  rw [hw] at wnw
  refine ⟨⟨by rw [hsp, hb]; omega, by rw [hsp, hb]; omega, ?_⟩, by rw [hsp, hb]; omega, fun p hp => ?_,
    fun p hp => ?_, fun o j h1 h2 hj hx => ?_⟩
  · have := (h.wMap.shift (o := wN D - 752 - (D + S)) (n' := D + S + 8) (by omega)).of_kept hk
    rwa [← e] at this
  · have hp' := (inRange_iff (by rw [hsw]; omega)).mp hp
    rw [hsw] at hp'
    have hin : InRange (W D m) (wN D + 8) p := (inRange_iff (by rw [hw]; omega)).mpr (by rw [hw]; omega)
    exact ⟨hin, mapAt h.wMap hin, by rw [hf]; omega⟩
  · have hp' := (inRange_iff (by rw [hsw]; omega)).mp hp
    rw [hsw] at hp'
    exact (inRange_iff (by rw [hw]; omega)).mpr (by rw [hw]; omega)
  · have hx' := (inRange_iff (by rw [hsw]; omega)).mp hx
    rw [hsw, toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by rw [hf]; omega), hf]; omega),
      toNat_add_ofNat _ _ (by rw [hf]; omega), hf] at hx'
    omega

end

end

end X86.Pilot.LayoutBuild

module

public import X86.Pilot.LayoutOfMidPost8

/-!
# `cpu::layout::layout_of`: the calls' state through a write below the frame's headers

A change of window bytes below `F + 16` (the return address and the stack argument of a call), the registry's
entries and data memory kept, keeps the calls' state (`MS.keepF`): everything it reads is fresh at the entry or a
frame word above `F + 16`.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

variable [XHost] [AllocModel]

section
variable {m : MachineData} {t : Nat} {d0 d d' : DataMem} {s : Nat} {X : BitVec 64 → Prop}

/-- The window bytes below `F + 16`. -/
def LowW (m : MachineData) (X : BitVec 64 → Prop) : Prop := ∀ a, X a → InRange (W m) wN a ∧ a.toNat < (F m).toNat + 16

theorem LowW.fresh (hpre : Pre m) (hX : LowW m X) {a : BitVec 64} (ha : m.dmem.get? a = none) : ¬X a := fun hx => by
  obtain ⟨i, hi, e⟩ := in_off' (hX a hx).1
  have := hpre.wMap i (by omega_only [hi])
  rw [← e, ha] at this
  exact absurd this (by decide)

theorem LowW.frame (hpre : Pre m) (hX : LowW m X) {o : Nat} (ho : 16 ≤ o) (ho' : o < 944) :
    ¬X (F m + BitVec.ofNat 64 o) := fun hx => by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have := (hX _ hx).2
  rw [toNat_add_ofNat _ _ (by omega_only [g1, g4, ho'])] at this
  omega_only [this, ho]

/-- A header at frame `o ≥ 16` through such a change. -/
theorem LowW.hdr (hpre : Pre m) (hX : LowW m X) (hf : SameOutside d d' X) {o : Nat} (ho : 16 ≤ o)
    (ho' : o + 24 ≤ 944) :
    capAt d' (F m + BitVec.ofNat 64 o) = capAt d (F m + BitVec.ofNat 64 o) ∧
      ptrAt d' (F m + BitVec.ofNat 64 o) = ptrAt d (F m + BitVec.ofNat 64 o) ∧
      lenAt d' (F m + BitVec.ofNat 64 o) = lenAt d (F m + BitVec.ofNat 64 o) := by
  have wk : ∀ j, j + 8 ≤ 24 → word d' (F m + BitVec.ofNat 64 (o + j)) = word d (F m + BitVec.ofNat 64 (o + j)) :=
    fun j hj => hf.word fun i hi => by rw [off2]; exact hX.frame hpre (by omega_only [ho]) (by omega_only [ho', hj, hi])
  refine ⟨by unfold capAt; have := wk 0 (by omega_only []); rw [Nat.add_zero] at this; rw [this], ?_, ?_⟩
  · unfold PushKit.ptrAt; rw [off2]; exact wk 8 (by omega_only [])
  · unfold lenAt; rw [off2, wk 16 (by omega_only [])]

/-- **The calls' state through a write below the headers.** -/
theorem MS.keepF (hpre : Pre m) (h : MS m t d0 s d) (hX : LowW m X) (hf : SameOutside d d' X) (hk : Kept d d')
    (hl : ∀ q, live d' q = live d q) : MS m t d0 s d' := by
  have hO : ∀ i < 3, capAt d' (vo m i) = capAt d (vo m i) ∧ ptrAt d' (vo m i) = ptrAt d (vo m i) ∧
      lenAt d' (vo m i) = lenAt d (vo m i) := fun i hi => hX.hdr hpre hf (by omega_only []) (by omega_only [hi])
  have hV : ∀ i, capAt d' (hv m i) = capAt d (hv m i) ∧ ptrAt d' (hv m i) = ptrAt d (hv m i) ∧
      lenAt d' (hv m i) = lenAt d (hv m i) := fun i => by
    have := hvO_lt i; exact hX.hdr hpre hf (by omega_only [this]) (by omega_only [this])
  have hR := hX.hdr hpre hf (o := 344) (by omega_only []) (by omega_only [])
  have r1 : rowP m d' = rowP m d := by have := hR.2.1; unfold PushKit.ptrAt at this; rwa [off2] at this
  have r2 : rowC m d' = rowC m d := hR.1
  have hYX : ∀ a, YM m s d a → ¬X a := fun a ha => hX.fresh hpre ha.1
  have hYY : ∀ a, YM m s d a → YM m s d' a := fun a ⟨y1, y2, y3, y4, y5, y6⟩ =>
    ⟨y1, by rw [hf a (hYX a ⟨y1, y2, y3, y4, y5, y6⟩)]; exact y2, y3, by rw [r1, r2]; exact y4,
      fun i hi hc => by rw [(hO i hi).1] at hc; rw [(hO i hi).1, (hO i hi).2.1]; exact y5 i hi hc,
      fun i hi hsi hc => by rw [(hV i).1] at hc; rw [(hV i).1, (hV i).2.1]; exact y6 i hi hsi hc⟩
  -- A block fresh at the entry misses the change.
  have hB : ∀ {p : BitVec 64} {n : Nat}, (∀ b < n, m.dmem.get? (p + BitVec.ofNat 64 b) = none) →
      ∀ b < n, ¬X (p + BitVec.ofNat 64 b) := fun hp b hb => hX.fresh hpre (hp b hb)
  have hr := h.row
  refine ⟨h.t6, h.s3, fun i hi => ?_, fun i hi => ?_, fun i hi j hj hij hc hc' => ?_, fun i hi hsi => ?_,
    fun i hi j hj hsi hsj hij hc hc' => ?_, fun i hi j hj hsi hc hc' => ?_, ?_, fun i hi hsi hc => ?_,
    fun j hj hc => ?_, (h.fr.trans hf).mono fun a ha => ha.elim id fun hx => .inr (.inl (hX a hx).1),
    h.kp.trans hk, fun q hq => (hl q).trans (h.lv q hq), h.k0⟩
  · obtain ⟨hl0, hb⟩ := h.bl i hi
    obtain ⟨c1, c2, c3⟩ := hO i hi
    obtain ⟨b1, -, -, b4⟩ := h.buf i hi
    refine ⟨c3.trans hl0, fun j hj => ?_⟩
    rw [c2]
    have hc : capAt d (vo m i) ≠ 0 := by rw [← hl0] at hj; omega_only [hj, b1]
    refine BlockAt.keep hf (hb j hj) (fun o ho => ?_) hYX hYY
    rw [off2]
    rw [← hl0] at hj
    exact hB (b4 hc).2.2.2.2.2 _ (by omega_only [hj, b1, ho])
  · obtain ⟨c1, c2, c3⟩ := hO i hi
    obtain ⟨b1, b2, b3, b4⟩ := h.buf i hi
    unfold BufOk
    rw [c1, c2, c3]
    exact ⟨b1, b2, b3, fun hc => ⟨(b4 hc).1, (hl _).trans (b4 hc).2.1, (b4 hc).2.2.1.of_kept hk, (b4 hc).2.2.2.1,
      (b4 hc).2.2.2.2.1, (b4 hc).2.2.2.2.2⟩⟩
  · rw [(hO i hi).1] at hc; rw [(hO j hj).1] at hc'
    rw [(hO i hi).1, (hO i hi).2.1, (hO j hj).1, (hO j hj).2.1]
    exact h.ap i hi j hj hij hc hc'
  · have hv0 := h.vv i hi hsi
    obtain ⟨c1, c2, c3⟩ := hV i
    refine ⟨c3.trans hv0.len, by rw [c1]; exact hv0.le, by rw [c1]; exact hv0.c63, fun hc => ?_, fun k hk' => ?_⟩
    · rw [c1] at hc
      rw [c1, c2]
      obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hv0.own hc
      exact ⟨o1, (hl _).trans o2, o3.of_kept hk, o4, o5, o6⟩
    · rw [c2]
      have hel := hv0.el k hk'
      have hle := hv0.le
      have hln := hv0.len
      have hc : capAt d (hv m i) ≠ 0 := by omega_only [hk', hle]
      obtain ⟨-, -, -, -, -, o6⟩ := hv0.own hc
      have we : ∀ o, o + 8 ≤ 24 → word d' (ptrAt d (hv m i) + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 o) =
          word d (ptrAt d (hv m i) + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 o) := fun o ho =>
        hf.word fun b hb => by
          simp only [off2]
          exact hX.fresh hpre (fresh_of_kept h.k0 (o6 _ (by omega_only [hk', hle, ho, hb])))
      have w0 := we 0 (by omega_only [])
      rw [BitVec.add_zero] at w0
      have w8 := we 8 (by omega_only [])
      have w16 := we 16 (by omega_only [])
      exact ⟨w0.trans hel.cap, w16.trans hel.len, hel.l63, by rw [w8]; exact hel.nw,
        fun j hj => by rw [w8]; exact hYY _ (hel.y j hj),
        fun j hj => by
          rw [w8]
          refine CoordAt.mono hYY (CoordAt.congr hf (fun a ha _ => hYX a ha) (hel.c j hj) fun b hb => ?_)
          rw [off2]
          exact hYX _ (hel.y _ (by omega_only [hj, hb]))⟩
  · rw [(hV i).1] at hc; rw [(hV j).1] at hc'
    rw [(hV i).1, (hV i).2.1, (hV j).1, (hV j).2.1]
    exact h.vap i hi j hj hsi hsj hij hc hc'
  · rw [(hV i).1] at hc; rw [(hO j hj).1] at hc'
    rw [(hV i).1, (hV i).2.1, (hO j hj).1, (hO j hj).2.1]
    exact h.vb i hi j hj hsi hc hc'
  · have wr : ∀ b < rowC m d * 8, d'.get? (rowP m d + BitVec.ofNat 64 b) = d.get? (rowP m d + BitVec.ofNat 64 b) :=
      fun b hb => hf _ (hB (fun b hb => fresh_of_kept h.k0 (hr.f0 b hb)) b hb)
    have e360 : word d' (F m + 360#64) = word d (F m + 360#64) := hf.word fun i hi => by
      rw [show (360#64 : BitVec 64) = BitVec.ofNat 64 360 from rfl, off2]
      exact hX.frame hpre (by omega_only []) (by omega_only [hi])
    have hmap : Mapped d' (rowP m d) (rowC m d * 8) := hr.map.of_kept hk
    refine ⟨e360.trans hr.len, by rw [r2]; exact hr.cap, by rw [r2]; exact hr.c63, by rw [r1]; exact hr.ne,
      by rw [r1, r2]; exact hr.nw, by rw [r1, r2]; exact hr.f0, by rw [r1, r2]; exact hmap,
      by rw [r1, r2]; exact hr.rg, by rw [r1, r2, hl]; exact hr.lv, fun i hi => ?_⟩
    have hc := hr.cap
    have e : word d' (rowP m d + BitVec.ofNat 64 (8 * i)) = word d (rowP m d + BitVec.ofNat 64 (8 * i)) :=
      word_congr fun b hb => by rw [off2]; exact wr _ (by omega_only [hi, hb, hc])
    rw [r1, e]
    exact hr.val i hi
  · rw [(hV i).1] at hc
    rw [(hV i).1, (hV i).2.1, r1, r2]
    exact h.vr i hi hsi hc
  · rw [(hO j hj).1] at hc
    rw [(hO j hj).1, (hO j hj).2.1, r1, r2]
    exact h.rb j hj hc

end

end

end X86.Pilot.LayoutOf

module

public import X86.Pilot.LayoutOfEntDefs

/-!
# `cpu::layout::layout_of`: a boundary side through writes

A side's blocks kept by writes that miss its four blocks and its header (`BSide.keep`); the bytes its coordinates
occupy satisfy the body's `Yc` once both sides are in place (`yb_yc`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit X86.Cfg

@[expose] public section

theorem blocks_mem {q : Nat × Nat} (h : q ∈ Boundary.blocks) :
    q = (26, 512) ∨ q = (28, 240) ∨ q = (29, 96) ∨ q = (30, 160) := by
  simpa [Boundary.blocks] using h

variable [AllocModel] [XHostV]

/-- **A side kept** by writes missing its four blocks and its header, the registry's entries at them kept. -/
theorem BSide.keep {m : MachineData} {G : Nat → BitVec 64} {v : BitVec 64} {b : Bool} {d d' : DataMem}
    (h : BSide m G v b d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hb : ∀ q ∈ Boundary.blocks, ∀ i < q.2, ¬X (G q.1 + BitVec.ofNat 64 i))
    (hv : ∀ i < 24, ¬X (v + BitVec.ofNat 64 i)) (hl : ∀ q ∈ Boundary.blocks, live d' (G q.1) = live d (G q.1)) :
    BSide m G v b d' := by
  have hw : ∀ o, o + 8 ≤ 24 → word d' (v + BitVec.ofNat 64 o) = word d (v + BitVec.ofNat 64 o) := fun o ho =>
    hf.word fun i hi => by rw [off2]; exact hv _ (by omega)
  have hcap : capAt d' v = capAt d v := by
    unfold capAt; have := hw 0 (by omega); rw [BitVec.add_zero] at this; rw [this]
  have hptr : PushKit.ptrAt d' v = PushKit.ptrAt d v := hw 8 (by omega)
  have hlen : lenAt d' v = lenAt d v := by unfold lenAt; rw [hw 16 (by omega)]
  have hY : ∀ a, YB G a → ¬X a := fun a ha hx => by
    rcases ha with ha | ha | ha
    · obtain ⟨i, hi, rfl⟩ := in_off' ha; exact hb (26, 512) (by simp [Boundary.blocks]) i hi hx
    · obtain ⟨i, hi, rfl⟩ := in_off' ha; exact hb (29, 96) (by simp [Boundary.blocks]) i hi hx
    · obtain ⟨i, hi, rfl⟩ := in_off' ha; exact hb (30, 160) (by simp [Boundary.blocks]) i hi hx
  refine ⟨⟨hlen.trans h.blks.1, fun i hi => ?_⟩, hcap.trans h.cap, hptr.trans h.ptr, hlen.trans h.len, h.nz,
    fun q hq => ?_, h.ap⟩
  · rw [hptr, h.ptr]
    have hb3 : i < 3 := by have := h.blks.1; rw [h.len] at this; omega
    have := h.blks.2 i hi
    rw [h.ptr] at this
    exact BlockAt.keep hf this (fun j hj => by
      rw [off2]; exact hb (28, 240) (by simp [Boundary.blocks]) _ (by omega)) hY (fun _ h => h)
  · obtain ⟨o1, o2, o3, o4, o5⟩ := h.own q hq
    exact ⟨(hl q hq).trans o1, fun i hi => by rw [hf _ (hb q hq i hi)]; exact o2 i hi, o3, o4, o5⟩

/-- **A side's coordinates' bytes** satisfy `Yc` given both sides' headers and `count`'s empty one. -/
theorem yb_yc {m : MachineData} {G G' : Nat → BitVec 64} {d : DataMem}
    (hsP : BSide m G (F m + 272#64) false d) (hsQ : BSide m G' (F m + 296#64) true d)
    (hap : ∀ q ∈ Boundary.blocks, ∀ q' ∈ Boundary.blocks, Apart (G q.1) q.2 (G' q'.1) q'.2)
    (hc : capAt d (F m + 320#64) = 0) :
    (∀ a, YB G a → Yc m d a) ∧ (∀ a, YB G' a → Yc m d a) := by
  -- A byte of block `q` of a side, not the side's buffer.
  have one : ∀ {H : Nat → BitVec 64} {v : BitVec 64} {b : Bool}, BSide m H v b d →
      ∀ q ∈ Boundary.blocks, q ≠ (28, 240) → ∀ i < q.2,
        m.dmem.get? (H q.1 + BitVec.ofNat 64 i) = none ∧ (d.get? (H q.1 + BitVec.ofNat 64 i)).isSome ∧
        ¬InRange base size (H q.1 + BitVec.ofNat 64 i) ∧ ¬InRange (H 28) 240 (H q.1 + BitVec.ofNat 64 i) := by
    intro H v b hs q hq hne i hi
    obtain ⟨o1, o2, o3, o4, o5⟩ := hs.own q hq
    obtain ⟨-, -, b3, -, -⟩ := hs.own (28, 240) (by simp [Boundary.blocks])
    have ap := Boundary.PostAp.apart hs.ap hq (show ((28 : Nat), (240 : Nat)) ∈ Boundary.blocks by
      simp [Boundary.blocks]) hne
    exact ⟨o5 i hi, o2 i hi, not_inRange_of_apart o4 o3 AllocModel.base_nw hi,
      not_inRange_of_apart ap o3 b3 hi⟩
  have hvh : ∀ v ∈ vH m, v = F m + 272#64 ∨ v = F m + 296#64 ∨ v = F m + 320#64 := by
    intro v hv; simpa [vH] using hv
  constructor
  · intro a ha
    have go : ∀ q ∈ Boundary.blocks, q ≠ (28, 240) → InRange (G q.1) q.2 a → Yc m d a := by
      intro q hq hne hin
      obtain ⟨i, hi, rfl⟩ := in_off' hin
      obtain ⟨y1, y2, y3, y4⟩ := one hsP q hq hne i hi
      obtain ⟨-, -, n3, -, -⟩ := hsP.own q hq
      refine ⟨y1, y2, y3, fun v hv hcv => ?_⟩
      rcases hvh v hv with rfl | rfl | rfl
      · rw [hsP.cap, hsP.ptr]; exact y4
      · rw [hsQ.cap, hsQ.ptr]
        obtain ⟨-, -, b3, -, -⟩ := hsQ.own (28, 240) (by simp [Boundary.blocks])
        exact not_inRange_of_apart (hap q hq (28, 240) (by simp [Boundary.blocks])) n3 b3 hi
      · exact absurd hc hcv
    rcases ha with ha | ha | ha
    · exact go (26, 512) (by simp [Boundary.blocks]) (by decide) ha
    · exact go (29, 96) (by simp [Boundary.blocks]) (by decide) ha
    · exact go (30, 160) (by simp [Boundary.blocks]) (by decide) ha
  · intro a ha
    have go : ∀ q ∈ Boundary.blocks, q ≠ (28, 240) → InRange (G' q.1) q.2 a → Yc m d a := by
      intro q hq hne hin
      obtain ⟨i, hi, rfl⟩ := in_off' hin
      obtain ⟨y1, y2, y3, y4⟩ := one hsQ q hq hne i hi
      obtain ⟨-, -, n3, -, -⟩ := hsQ.own q hq
      refine ⟨y1, y2, y3, fun v hv hcv => ?_⟩
      rcases hvh v hv with rfl | rfl | rfl
      · rw [hsP.cap, hsP.ptr]
        obtain ⟨-, -, b3, -, -⟩ := hsP.own (28, 240) (by simp [Boundary.blocks])
        exact not_inRange_of_apart (hap (28, 240) (by simp [Boundary.blocks]) q hq).symm n3 b3 hi
      · rw [hsQ.cap, hsQ.ptr]; exact y4
      · exact absurd hc hcv
    rcases ha with ha | ha | ha
    · exact go (26, 512) (by simp [Boundary.blocks]) (by decide) ha
    · exact go (29, 96) (by simp [Boundary.blocks]) (by decide) ha
    · exact go (30, 160) (by simp [Boundary.blocks]) (by decide) ha

end

end X86.Pilot.LayoutOf

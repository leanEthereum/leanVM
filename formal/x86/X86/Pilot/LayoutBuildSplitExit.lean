module

public import X86.Pilot.LayoutBuildSplitTurn
public import X86.Pilot.FromElemF64Lv

/-!
# `cpu::layout::build`: `vec![0; 25 steps]`

`feOk`: from the call (`AtFE`) through `from_elem`'s contract (`PostLv`) to `At159`: the vector at frame offset 600
(capacity at least `25 steps`, its words zero), `MK` gaining its buffer. `from_elem`'s writes: its result (the frame's
600 to 624), its stack below the frame, the registry, bytes fresh at the call (`feX`), which the frame's words, the
buffers and the entry's data bytes miss.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExtKit

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- `from_elem`'s writes at a call from the frame. -/
def feX (st : MachineData) (q : BitVec 64) : Prop :=
  InRange (FromElemF64.outOf st) 24 q ∨ InRange base size q ∨ InRange (FromElemF64.W st) (stack + 296) q ∨
    st.dmem.get? q = none

omit [XHostV] in
theorem outIn {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {st : MachineData}
    (hdi : reg st .rdi = F m + 600#64) {q : BitVec 64} (hx : InRange (FromElemF64.outOf st) 24 q) :
    InRange (B0 m) 752 q := by
  have e : FromElemF64.outOf st = B0 m + BitVec.ofNat 64 608 := by
    unfold FromElemF64.outOf; rw [hdi, f_b0]
  rw [e] at hx
  exact inSub ((reg0 h).2.1.mono (by decide)) (by decide) hx

omit [XHostV] in
theorem wIn {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {st : MachineData}
    (hsp : rspOf st = B0 m) {q : BitVec 64} (hx : InRange (FromElemF64.W st) (stack + 296) q) :
    InRange (W D m) (wN D) q := by
  have hN := nums h
  have r0 := hN.r0
  have top := hN.top
  have hb := hN.b0
  have hw := hN.w
  have big2 : stack + 1048 ≤ wN D := by unfold wN; omega
  have e : (FromElemF64.W st).toNat = (rspOf m).toNat - 752 - (stack + 296) := by
    unfold FromElemF64.W
    rw [hsp, toNat_below (by rw [hb]; omega_only [r0, big2]), hb]
  rw [inRange_iff (by rw [e]; omega_only [r0, big2, top]), e] at hx
  rw [inRange_iff (by rw [hw]; omega_only [r0, big2, top]), hw]
  have h1 := hx.1
  have h2 := hx.2
  omega_only [h1, h2, r0, big2]

omit [XHostV] in
/-- What `from_elem`'s writes miss at a call from the frame: inside the window, data memory at the entry. -/
theorem feX_in {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {st : MachineData}
    (hsp : rspOf st = B0 m) (hdi : reg st .rdi = F m + 600#64) (hk : Kept m.dmem st.dmem) {q : BitVec 64}
    (hx : feX st q) : (InRange (B0 m) 752 q ∨ InRange (W D m) (wN D) q) ∨ InRange base size q ∨
      m.dmem.get? q = none := by
  rcases hx with hx | hx | hx | hx
  · exact .inl (.inl (outIn h hdi hx))
  · exact .inr (.inl hx)
  · exact .inl (.inr (wIn h hsp hx))
  · refine .inr (.inr ?_)
    rcases hm : m.dmem.get? q with _ | x
    · rfl
    · have := hk q (by rw [hm]; rfl)
      rw [hx] at this
      exact absurd this (by decide)

omit [XHostV] in
/-- A buffer's byte is not written by `from_elem`. -/
theorem bufNot {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {st : MachineData}
    (hsp : rspOf st = B0 m) (hdi : reg st .rdi = F m + 600#64) {b : BitVec 64} {n i : Nat}
    (bO : Own m st.dmem b n) (hi : i < n) : ¬feX st (b + BitVec.ofNat 64 i) := by
  obtain ⟨-, -, bm, bnw, bg, bnone⟩ := bO.2 (by omega)
  intro hx
  have fresh : ∀ X : BitVec 64 → Prop, (∀ a, X a → (m.dmem.get? a).isSome) → ¬X (b + BitVec.ofNat 64 i) :=
    fun X hX hx' => by
      have := hX _ hx'
      rw [bnone i hi] at this
      exact absurd this (by decide)
  rcases hx with hx | hx | hx | hx
  · exact fresh _ (fun a ha => mapAt ((reg0 h).1.mono (by decide)) (outIn h hdi ha)) hx
  · exact not_inRange_of_apart bg bnw base_nw hi hx
  · exact fresh _ (fun a ha => mapAt (h.wMap.mono (by omega)) (wIn h hsp ha)) hx
  · have := bm i hi
    rw [hx] at this
    exact absurd this (by decide)

omit [XHostV] in
/-- A frame word's byte is not written by `from_elem`. -/
theorem frameFE {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {st : MachineData}
    (hsp : rspOf st = B0 m) (hdi : reg st .rdi = F m + 600#64) (hk : Kept m.dmem st.dmem) {o j : Nat}
    (ho : 16 ≤ o ∧ (o + 8 ≤ 600 ∨ 624 ≤ o) ∧ o ≤ 744) (hj : j < 8) :
    ¬feX st (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  have hN := nums h
  have r0 := hN.r0
  have top := hN.top
  have big := hN.big
  have hb := hN.b0
  have hf := hN.f
  have big2 : stack + 1048 ≤ wN D := by unfold wN; omega
  obtain ⟨hs, hg, -⟩ := frameByteR h ⟨ho.1, ho.2.2⟩ hj
  have ho2 := ho.2.2
  have e1 : (F m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 744 + o := by
    rw [toNat_add_ofNat _ _ (by rw [hf]; omega_only [r0, big, top, ho2]), hf]
  have e : (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 744 + o + j := by
    rw [toNat_add_ofNat _ _ (by rw [e1]; omega_only [r0, big, top, ho2, hj]), e1]
  intro hx
  rcases hx with hx | hx | hx | hx
  · have hx' := outIn h hdi hx
    have eO : FromElemF64.outOf st = B0 m + BitVec.ofNat 64 608 := by
      unfold FromElemF64.outOf; rw [hdi, f_b0]
    have e2 : (B0 m + BitVec.ofNat 64 608).toNat = (rspOf m).toNat - 752 + 608 := by
      rw [toNat_add_ofNat _ _ (by rw [hb]; omega_only [r0, big, top]), hb]
    rw [eO, inRange_iff (by rw [e2]; omega_only [r0, big, top]), e2, e] at hx
    have h1 := hx.1
    have h2 := hx.2
    have h3 := ho.2.1
    have h4 := ho.1
    omega_only [h1, h2, h3, h4, hj, r0, big]
  · exact hg hx
  · have hx' := wIn h hsp hx
    have eW : (FromElemF64.W st).toNat = (rspOf m).toNat - 752 - (stack + 296) := by
      unfold FromElemF64.W
      rw [hsp, toNat_below (by rw [hb]; omega_only [r0, big2]), hb]
    rw [inRange_iff (by rw [eW]; omega_only [r0, big2, top]), eW, e] at hx
    have h2 := hx.2
    have h4 := ho.1
    omega_only [h2, h4, r0, big2]
  · have := hk _ hs
    rw [hx] at this
    exact absurd this (by decide)

end

end

end X86.Pilot.LayoutBuild

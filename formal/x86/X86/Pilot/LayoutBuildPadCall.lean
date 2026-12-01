module

public import X86.Pilot.LayoutBuildPadHead

/-!
# `cpu::layout::build`: `Table::padding`'s call

Its writes at the call from the frame (`padX`: its result at the frame's 392 to 416, its stack below the frame, the
registry, bytes fresh at the call), which the frame's other words, the buffers and the entry's data bytes miss; its
precondition at the call (`padPre`).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ExtKit
open X86.Pilot.KeccakF (tbl rcL rcBytes)

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- `Table::padding`'s writes at a call from the frame. -/
def padX (st : MachineData) (q : BitVec 64) : Prop :=
  InRange (Padding.outOf st) 24 q ∨ InRange base size q ∨ InRange (Padding.W st) (stack + 1192) q ∨
    st.dmem.get? q = none

omit [XHostV] in
theorem outInP {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {st : MachineData}
    (hdi : reg st .rdi = F m + 392#64) {q : BitVec 64} (hx : InRange (Padding.outOf st) 24 q) :
    InRange (B0 m) 752 q := by
  have e : Padding.outOf st = B0 m + BitVec.ofNat 64 400 := by
    unfold Padding.outOf; rw [hdi, f_b0]
  rw [e] at hx
  exact inSub ((reg0 h).2.1.mono (by decide)) (by decide) hx

omit [XHostV] in
theorem wInP {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {st : MachineData}
    (hsp : rspOf st = B0 m) {q : BitVec 64} (hx : InRange (Padding.W st) (stack + 1192) q) :
    InRange (W D m) (wN D) q := by
  have hN := nums h
  have r0 := hN.r0
  have top := hN.top
  have hb := hN.b0
  have hw := hN.w
  have big2 : stack + 1944 ≤ wN D := by unfold wN; omega
  have e : (Padding.W st).toNat = (rspOf m).toNat - 752 - (stack + 1192) := by
    unfold Padding.W
    rw [hsp, toNat_below (by rw [hb]; omega_only [r0, big2]), hb]
  rw [inRange_iff (by rw [e]; omega_only [r0, big2, top]), e] at hx
  rw [inRange_iff (by rw [hw]; omega_only [r0, big2, top]), hw]
  have h1 := hx.1
  have h2 := hx.2
  omega_only [h1, h2, r0, big2]

omit [XHostV] in
/-- What `padding`'s writes are, seen from the entry. -/
theorem padX_in {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {st : MachineData}
    (hsp : rspOf st = B0 m) (hdi : reg st .rdi = F m + 392#64) (hk : Kept m.dmem st.dmem) {q : BitVec 64}
    (hx : padX st q) : (InRange (B0 m) 752 q ∨ InRange (W D m) (wN D) q) ∨ InRange base size q ∨
      m.dmem.get? q = none := by
  rcases hx with hx | hx | hx | hx
  · exact .inl (.inl (outInP h hdi hx))
  · exact .inr (.inl hx)
  · exact .inl (.inr (wInP h hsp hx))
  · refine .inr (.inr ?_)
    rcases hm : m.dmem.get? q with _ | x
    · rfl
    · have := hk q (by rw [hm]; rfl)
      rw [hx] at this
      exact absurd this (by decide)

omit [XHostV] in
/-- `padding`'s writes as `Body` sees them. -/
theorem padX_body {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {st : MachineData}
    (hsp : rspOf st = B0 m) (hdi : reg st .rdi = F m + 392#64) : BodyX m st.dmem (padX st) := fun q hx => by
  rcases hx with hx | hx | hx | hx
  · exact .inl (mapAt ((reg0 h).1.mono (by decide)) (outInP h hdi hx))
  · exact .inr (.inl hx)
  · exact .inl (mapAt (h.wMap.mono (by omega)) (wInP h hsp hx))
  · exact .inr (.inr hx)

omit [XHostV] in
/-- A frame word's byte is not written by `padding`. -/
theorem frameP {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) {st : MachineData}
    (hsp : rspOf st = B0 m) (hdi : reg st .rdi = F m + 392#64) (hk : Kept m.dmem st.dmem) {o j : Nat}
    (ho : 16 ≤ o ∧ (o + 8 ≤ 392 ∨ 416 ≤ o) ∧ o ≤ 744) (hj : j < 8) :
    ¬padX st (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := by
  have hN := nums h
  have r0 := hN.r0
  have top := hN.top
  have big := hN.big
  have hb := hN.b0
  have hf := hN.f
  have big2 : stack + 1944 ≤ wN D := by unfold wN; omega
  obtain ⟨hs, hg, -⟩ := frameByteR h ⟨ho.1, ho.2.2⟩ hj
  have ho2 := ho.2.2
  have e1 : (F m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 744 + o := by
    rw [toNat_add_ofNat _ _ (by rw [hf]; omega_only [r0, big, top, ho2]), hf]
  have e : (F m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (rspOf m).toNat - 744 + o + j := by
    rw [toNat_add_ofNat _ _ (by rw [e1]; omega_only [r0, big, top, ho2, hj]), e1]
  intro hx
  rcases hx with hx | hx | hx | hx
  · have eO : Padding.outOf st = B0 m + BitVec.ofNat 64 400 := by
      unfold Padding.outOf; rw [hdi, f_b0]
    have e2 : (B0 m + BitVec.ofNat 64 400).toNat = (rspOf m).toNat - 752 + 400 := by
      rw [toNat_add_ofNat _ _ (by rw [hb]; omega_only [r0, big, top]), hb]
    rw [eO, inRange_iff (by rw [e2]; omega_only [r0, big, top]), e2, e] at hx
    have h1 := hx.1
    have h2 := hx.2
    have h3 := ho.2.1
    have h4 := ho.1
    omega_only [h1, h2, h3, h4, hj, r0, big]
  · exact hg hx
  · have eW : (Padding.W st).toNat = (rspOf m).toNat - 752 - (stack + 1192) := by
      unfold Padding.W
      rw [hsp, toNat_below (by rw [hb]; omega_only [r0, big2]), hb]
    rw [inRange_iff (by rw [eW]; omega_only [r0, big2, top]), eW, e] at hx
    have h2 := hx.2
    have h4 := ho.1
    omega_only [h2, h4, r0, big2]
  · have := hk _ hs
    rw [hx] at this
    exact absurd this (by decide)

/-- A table of `ttabs` apart from `padding`'s stack. -/
theorem tabW {D : Nat} {TP : MachineData → Prop} {m : MachineData} (h : Pre D TP m) (htt : TT D m)
    {st : MachineData} (hsp : rspOf st = B0 m) {x : BitVec 64 × Nat} (hx : x ∈ ttabs) :
    Apart x.1 x.2 (Padding.W st) (stack + 1200) := by
  have hN := nums h
  have r0 := hN.r0
  have top := hN.top
  have hb := hN.b0
  have hw := hN.w
  have big2 : stack + 1944 ≤ wN D := by unfold wN; omega
  have e : (Padding.W st).toNat = (rspOf m).toNat - 752 - (stack + 1192) := by
    unfold Padding.W
    rw [hsp, toNat_below (by rw [hb]; omega_only [r0, big2]), hb]
  have a := htt.win x hx
  unfold Apart at a ⊢
  rw [hw] at a
  rw [e]
  omega_only [a, r0, big2]

/-- **`Table::padding`'s precondition** at the call. -/
theorem padPre {D k : Nat} {TP : MachineData → Prop} {V : Vals} {m : MachineData} (h : Pre D TP m) (htt : TT D m)
    {B : Bufs} {t : Nat} {st : MachineState} (hP : AtPd D V k m B t st) : Padding.Pre st.data := by
  have hN := nums h
  obtain ⟨b0m, b0n, b0g⟩ := reg0 h
  have r0 := hN.r0
  have top := hN.top
  have big := hN.big
  have hb := hN.b0
  have hw := hN.w
  have big2 : stack + 1944 ≤ wN D := by unfold wN; omega
  have hk := hP.bd.cf.kept
  have kp := hP.bd.kp
  have hsp := hP.rsp
  have t6 := hP.t6
  have eW : (Padding.W st.data).toNat = (rspOf m).toNat - 752 - (stack + 1192) := by
    unfold Padding.W
    rw [hsp, toNat_below (by rw [hb]; omega_only [r0, big2]), hb]
  have eO : Padding.outOf st.data = B0 m + BitVec.ofNat 64 400 := by
    unfold Padding.outOf; rw [hP.rdi, f_b0]
  have eO' : (B0 m + BitVec.ofNat 64 400).toNat = (rspOf m).toNat - 752 + 400 := by
    rw [toNat_add_ofNat _ _ (by rw [hb]; omega_only [r0, big, top]), hb]
  have hg := h.wG
  unfold Apart at hg b0g
  rw [hw] at hg
  rw [hb] at b0g
  have al := h.al
  have hn : (tbl Padding.nL, 48) ∈ ttabs := by simp [ttabs]
  have hr : (tbl rcL, 192) ∈ ttabs := by simp [ttabs]
  have rcAt : BytesAt st.data.dmem (tbl rcL) rcBytes := fun i hi => by
    have hi' : i < 192 := KeccakF.rcBytes_length ▸ hi
    rw [tabByte h htt kp hr hi']
    exact htt.rcAt i hi
  refine ⟨?_, by rw [hsp, hb]; omega_only [r0, big2], by rw [hsp, hb]; omega_only [al, r0, big2], ?_,
    by unfold NoWrap; rw [eW]; omega_only [r0, big2, top], by unfold Apart; rw [eW]; omega_only [hg, r0, big2],
    hP.bd.cf.df.trans h.df,
    by rw [eO]; exact (b0m.shift (o := 400) (n' := 24) (by decide)).of_kept hk,
    by rw [eO]; unfold NoWrap; rw [eO']; omega_only [r0, big, top],
    by rw [eO]; unfold Apart; rw [eO', eW]; omega_only [r0, big2],
    by rw [eO]; unfold Apart; rw [eO']; omega_only [b0g, r0, big],
    (htt.map _ hn).of_kept hk, htt.nw _ hn, tabW h htt hsp hn, fun t' ht' => ?_, rcAt, htt.nw _ hr,
    tabW h htt hsp hr⟩
  · unfold Padding.tOf
    rw [hP.rsi, BitVec.toNat_ofNat]
    omega
  · exact (mapped_sub h.wMap h.wNw (by rw [eW, hw]; omega_only [r0, big2])
      (by rw [eW, hw]; omega_only [r0, big2])).of_kept hk
  · rw [tabWord h htt kp hn (o := 8 * t') (by omega), htt.nAt t' ht']
    rfl

end

end

end X86.Pilot.LayoutBuild

module

public import X86.Pilot.LayoutOfTurnGrow

/-!
# `cpu::layout::layout_of`: after a flush's `grow_one`

`growPost`: the loop's state after the walk and `grow_one` together (a change `L` below the frame, `grow_one`'s `X`),
from the old block `O` (the full buffer), the new block `(p', nc)` with the old elements copied.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The loop's state after a flush's `grow_one`** on the vector at frame `hv`. -/
theorem growPost {m : MachineData} {t : Nat} {d0 : DataMem} {ip iq : Nat} {st st2 : MachineState}
    (h : FS m t d0 ip iq st) {hv : Nat} (hhv : hv = 104 ∨ hv = 32)
    (hfull : lenAt st.data.dmem (F m + BitVec.ofNat 64 hv) = capAt st.data.dmem (F m + BitVec.ofNat 64 hv))
    {d1 : DataMem} (hkw : Kept st.data.dmem d1) {L X O : BitVec 64 → Prop}
    (f12 : SameOutside st.data.dmem st2.data.dmem fun a => L a ∨ X a)
    (hmissL : ∀ a, d0.get? a = none → ¬L a)
    (hmissX : ∀ a, d0.get? a = none → ¬InRange base size a → (st.data.dmem.get? a).isSome → ¬O a → ¬X a)
    (hX12f : ∀ o < 944, (o < hv ∨ hv + 16 ≤ o) → ¬(L (F m + BitVec.ofNat 64 o) ∨ X (F m + BitVec.ofNat 64 o)))
    (hold' : ∀ a, O a → capAt st.data.dmem (F m + BitVec.ofNat 64 hv) ≠ 0 ∧
      InRange (ptrAt st.data.dmem (F m + BitVec.ofNat 64 hv)) (capAt st.data.dmem (F m + BitVec.ofNat 64 hv) * 24) a)
    {p' : BitVec 64} {nc : Nat} (hnc : nc * 24 ≤ 2 ^ 63 - 8)
    (hncge : capAt st.data.dmem (F m + BitVec.ofNat 64 hv) ≤ nc)
    (hncgt : capAt st.data.dmem (F m + BitVec.ofNat 64 hv) < nc)
    (hcap2 : capAt st2.data.dmem (F m + BitVec.ofNat 64 hv) = nc)
    (hptr2 : ptrAt st2.data.dmem (F m + BitVec.ofNat 64 hv) = p')
    (hown : p' ≠ 0 ∧ live st2.data.dmem p' = some (nc * 24) ∧ Mapped st2.data.dmem p' (nc * 24) ∧
      NoWrap p' (nc * 24) ∧ Apart p' (nc * 24) base size ∧ ∀ i < nc * 24, d0.get? (p' + BitVec.ofNat 64 i) = none)
    (hcp : ∀ j < capAt st.data.dmem (F m + BitVec.ofNat 64 hv) * 24, st2.data.dmem.get? (p' + BitVec.ofNat 64 j) =
      st.data.dmem.get? (ptrAt st.data.dmem (F m + BitVec.ofNat 64 hv) + BitVec.ofNat 64 j))
    (hnb : ∀ x, (d1.get? x).isSome → ¬O x → ¬InRange p' (nc * 24) x)
    (hlvx : ∀ x, (d1.get? x).isSome → ¬O x → live st2.data.dmem x = live st.data.dmem x)
    (kb2 : ∀ o < 944, (o < hv ∨ hv + 16 ≤ o) →
      st2.data.dmem.get? (F m + BitVec.ofNat 64 o) = st.data.dmem.get? (F m + BitVec.ofNat 64 o))
    (hfx2 : TFix m t d0 st2) (hrsp2 : rspOf st2.data = F m) (h13 : reg st2.data .r13 = F m + 160#64) :
    FS m t d0 ip iq st2 ∧
      lenAt st2.data.dmem (F m + BitVec.ofNat 64 hv) < capAt st2.data.dmem (F m + BitVec.ofNat 64 hv) ∧
      ∀ cs, VCAt m d0 st.data.dmem (hs0 m) (F m + 80#64) cs → VCAt m d0 st2.data.dmem (hs0 m) (F m + 80#64) cs := by
  have hhv' : hv + 24 ≤ 128 := by omega
  have wk2 : ∀ o, o + 8 ≤ 944 → (o + 8 ≤ hv ∨ hv + 16 ≤ o) →
      word st2.data.dmem (F m + BitVec.ofNat 64 o) = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho hoo => word_congr fun j hj => by rw [off2]; exact kb2 _ (by omega) (by omega)
  obtain ⟨cv, hvv, hcv1, hcv2⟩ : ∃ css, VVAt m d0 st.data.dmem (hs0 m) (F m + BitVec.ofNat 64 hv) css ∧
      (hv = 104 → css = pushCs m t ip) ∧ (hv = 32 → css = pullCs m t iq) := by
    rcases hhv with rfl | rfl
    · exact ⟨_, h.push, fun _ => rfl, fun e => absurd e (by decide)⟩
    · exact ⟨_, h.pull, fun e => absurd e (by decide), fun _ => rfl⟩
  obtain ⟨cw, hvw, hcw1, hcw2⟩ : ∃ css, VVAt m d0 st.data.dmem (hs0 m) (F m + BitVec.ofNat 64 (136 - hv)) css ∧
      (hv = 104 → css = pullCs m t iq) ∧ (hv = 32 → css = pushCs m t ip) := by
    rcases hhv with rfl | rfl
    · exact ⟨_, h.pull, fun _ => rfl, fun e => absurd e (by decide)⟩
    · exact ⟨_, h.push, fun e => absurd e (by decide), fun _ => rfl⟩
  have hin := hs0_in (m := m) hhv
  have hap : capAt st.data.dmem (F m + BitVec.ofNat 64 hv) ≠ 0 →
      capAt st.data.dmem (F m + BitVec.ofNat 64 (136 - hv)) ≠ 0 →
      Apart (ptrAt st.data.dmem (F m + BitVec.ofNat 64 hv)) (capAt st.data.dmem (F m + BitVec.ofNat 64 hv) * 24)
        (ptrAt st.data.dmem (F m + BitVec.ofNat 64 (136 - hv)))
        (capAt st.data.dmem (F m + BitVec.ofNat 64 (136 - hv)) * 24) := by
    rcases hhv with rfl | rfl
    · exact h.ap
    · exact fun a b => (h.ap b a).symm
  have hYo : ∀ a, Yn m d0 st.data.dmem (hs0 m) a → ¬O a :=
    fun a ha ho => by obtain ⟨hc0, ho'⟩ := hold' a ho; exact ha.2.2.2.2 _ hin.1 hc0 ho'
  have hYX : ∀ a, Yn m d0 st.data.dmem (hs0 m) a → ¬(L a ∨ X a) := fun a ha hx =>
    hx.elim (hmissL a ha.1) (hmissX a ha.1 ha.2.2.1 ha.2.1 (hYo a ha))
  -- The headers after the call.
  have hlv2v : lenAt st2.data.dmem (F m + BitVec.ofNat 64 hv) = lenAt st.data.dmem (F m + BitVec.ofNat 64 hv) := by
    unfold lenAt; rw [off2, wk2 _ (by omega) (by omega)]
  have hcw : capAt st2.data.dmem (F m + BitVec.ofNat 64 (136 - hv)) =
      capAt st.data.dmem (F m + BitVec.ofNat 64 (136 - hv)) := by
    unfold capAt; rw [wk2 _ (by omega) (by omega)]
  have hpw : ptrAt st2.data.dmem (F m + BitVec.ofNat 64 (136 - hv)) =
      ptrAt st.data.dmem (F m + BitVec.ofNat 64 (136 - hv)) := by
    unfold PushKit.ptrAt; rw [off2]; exact wk2 _ (by omega) (by omega)
  have hlw : lenAt st2.data.dmem (F m + BitVec.ofNat 64 (136 - hv)) =
      lenAt st.data.dmem (F m + BitVec.ofNat 64 (136 - hv)) := by
    unfold lenAt; rw [off2, wk2 _ (by omega) (by omega)]
  have hrp2 : rowP m st2.data.dmem = rowP m st.data.dmem := by unfold rowP; exact wk2 352 (by omega) (by omega)
  have hrc2 : rowC m st2.data.dmem = rowC m st.data.dmem := by unfold rowC; rw [wk2 344 (by omega) (by omega)]
  have hY : ∀ a, Yn m d0 st.data.dmem (hs0 m) a → Yn m d0 st2.data.dmem (hs0 m) a := fun a ha =>
    ha.keepB f12 hrp2 hrc2 (hYX a ha) fun v hv' hc0 => by
      rcases hs0_mem hhv v hv' with rfl | rfl
      · rw [hcap2, hptr2]
        exact hnb a (hkw a ha.2.1) (hYo a ha)
      · rw [hcw] at hc0
        rw [hcw, hpw]
        exact ha.2.2.2.2 _ hin.2 hc0
  -- The grown vector.
  have hvv2 : VVAt m d0 st2.data.dmem (hs0 m) (F m + BitVec.ofNat 64 hv) cv :=
    hvv.growG f12 hYX hY (by rw [hcap2]; exact hncge) hlv2v (by rw [hcap2]; omega)
      (fun z => absurd z (by rw [hcap2]; omega)) (fun _ => by rw [hcap2, hptr2]; exact hown)
      (fun j hj => by rw [hptr2]; exact hcp j (by rw [← hfull]; omega))
  -- The other vector.
  have hwmiss : ∀ hc0 : capAt st.data.dmem (F m + BitVec.ofNat 64 (136 - hv)) ≠ 0,
      ∀ j < capAt st.data.dmem (F m + BitVec.ofNat 64 (136 - hv)) * 24,
      ¬O
        (ptrAt st.data.dmem (F m + BitVec.ofNat 64 (136 - hv)) + BitVec.ofNat 64 j) := by
    intro hc0 j hj ho
    obtain ⟨hcv0, ho'⟩ := hold' _ ho
    obtain ⟨-, -, -, o4, -⟩ := hvw.own hc0
    obtain ⟨-, -, -, o4', -⟩ := hvv.own hcv0
    exact not_inRange_of_apart (hap hcv0 hc0).symm o4 o4' hj ho'
  have hwX : ∀ hc0 : capAt st.data.dmem (F m + BitVec.ofNat 64 (136 - hv)) ≠ 0,
      ∀ j < capAt st.data.dmem (F m + BitVec.ofNat 64 (136 - hv)) * 24,
      ¬(L (ptrAt st.data.dmem (F m + BitVec.ofNat 64 (136 - hv)) + BitVec.ofNat 64 j) ∨
        X (ptrAt st.data.dmem (F m + BitVec.ofNat 64 (136 - hv)) + BitVec.ofNat 64 j)) := by
    intro hc0 j hj hx
    obtain ⟨-, -, o3, o4, o5, o6⟩ := hvw.own hc0
    exact hx.elim (hmissL _ (o6 j hj)) (hmissX _ (o6 j hj) (not_inRange_of_apart o5 o4 AllocModel.base_nw hj)
      (o3 j hj) (hwmiss hc0 j hj))
  have hvw2 : VVAt m d0 st2.data.dmem (hs0 m) (F m + BitVec.ofNat 64 (136 - hv)) cw := by
    refine hvw.keepM f12 hYX hY hcw hpw hlw (fun j hj => ?_) (fun hc0 i hi => ?_) (fun hc0 => ?_)
    · have := hvw.le
      have := hvw.len
      have hc0 : capAt st.data.dmem (F m + BitVec.ofNat 64 (136 - hv)) ≠ 0 := by omega
      exact hwX hc0 j (by omega)
    · obtain ⟨-, -, o3, -⟩ := hvw.own hc0
      rw [f12 _ (hwX hc0 i hi)]; exact o3 i hi
    · obtain ⟨-, -, o3, -⟩ := hvw.own hc0
      have h0 := hwX hc0 0 (by omega)
      have h1 := hwmiss hc0 0 (by omega)
      have h2 := o3 0 (by omega)
      rw [BitVec.add_zero] at h0 h1 h2
      exact hlvx _ (hkw _ h2) h1
  -- The row.
  have hrow := h.row
  have hrold : ∀ i < rowC m st.data.dmem * 8, ¬O
      (rowP m st.data.dmem + BitVec.ofNat 64 i) := fun i hi ho => by
    obtain ⟨hcv0, ho'⟩ := hold' _ ho
    obtain ⟨-, -, -, o4', -⟩ := hvv.own hcv0
    exact not_inRange_of_apart (h.rp _ hin.1 hcv0).symm hrow.nw o4' hi ho'
  have hrX : ∀ i < rowC m st.data.dmem * 8, ¬(L (rowP m st.data.dmem + BitVec.ofNat 64 i) ∨
      X (rowP m st.data.dmem + BitVec.ofNat 64 i)) := fun i hi hx =>
    hx.elim (hmissL _ (hrow.f0 i hi)) (hmissX _ (hrow.f0 i hi)
      (not_inRange_of_apart hrow.rg hrow.nw AllocModel.base_nw hi) (hrow.map i hi) (hrold i hi))
  have hr0 : 0 < rowC m st.data.dmem * 8 := by have := hrow.cap; have := widths_pos h.t6; omega
  have hrow2 : RowAt m t d0 st2.data.dmem := by
    refine hrow.keepG f12 (fun j hj => ?_) hrX ?_
    · rw [show (344#64 : BitVec 64) = BitVec.ofNat 64 344 from rfl, off2]
      exact hX12f _ (by omega) (by omega)
    · have h1 := hrold 0 hr0
      have h2 := hrow.map 0 hr0
      rw [BitVec.add_zero] at h1 h2
      exact hlvx _ (hkw _ h2) h1
  -- A block of `d1`'s data off the old block is apart from the new one.
  have hapNew : ∀ {q : BitVec 64} {n : Nat}, 0 < n → NoWrap q n →
      (∀ i < n, (d1.get? (q + BitVec.ofNat 64 i)).isSome ∧
        ¬O (q + BitVec.ofNat 64 i)) →
      Apart p' (nc * 24) q n := fun hn hqn hq =>
    (LeafCoord.apart_of_notIn hn (by omega) hqn fun i hi hin => hnb _ (hq i hi).1 (hq i hi).2 hin).symm
  have hapw : capAt st.data.dmem (F m + BitVec.ofNat 64 (136 - hv)) ≠ 0 →
      Apart p' (nc * 24) (ptrAt st.data.dmem (F m + BitVec.ofNat 64 (136 - hv)))
        (capAt st.data.dmem (F m + BitVec.ofNat 64 (136 - hv)) * 24) := fun hc0 => by
    obtain ⟨-, -, o3, o4, -⟩ := hvw.own hc0
    exact hapNew (by omega) o4 fun i hi => ⟨hkw _ (o3 i hi), hwmiss hc0 i hi⟩
  have hapr : Apart p' (nc * 24) (rowP m st.data.dmem) (rowC m st.data.dmem * 8) :=
    hapNew hr0 hrow.nw fun i hi => ⟨hkw _ (hrow.map i hi), hrold i hi⟩
  have htw : WordsAt st2.data.dmem (F m) (twS t) := h.tw.keep f12 fun p hp' j hj => by
    simp only [twS, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rw [off2]
    rcases hp' with rfl | rfl | rfl | rfl <;> exact hX12f _ (by omega) (by omega)
  have hrp' : ∀ v ∈ hs0 m, capAt st2.data.dmem v ≠ 0 →
      Apart (ptrAt st2.data.dmem v) (capAt st2.data.dmem v * 24) (rowP m st2.data.dmem) (rowC m st2.data.dmem * 8) := by
    intro v hv' hc0
    rw [hrp2, hrc2]
    rcases hs0_mem hhv v hv' with rfl | rfl
    · rw [hcap2, hptr2]; exact hapr
    · rw [hcw] at hc0; rw [hcw, hpw]; exact h.rp _ hin.2 hc0
  have hVC : ∀ cs, VCAt m d0 st.data.dmem (hs0 m) (F m + 80#64) cs →
      VCAt m d0 st2.data.dmem (hs0 m) (F m + 80#64) cs := fun cs hc =>
    hc.moveG f12 hYX hY (wk2 80 (by omega) (by omega)) (by rw [off2]; exact wk2 88 (by omega) (by omega))
      (by rw [off2]; exact wk2 96 (by omega) (by omega))
  have hlen2 : lenAt st2.data.dmem (F m + BitVec.ofNat 64 hv) < capAt st2.data.dmem (F m + BitVec.ofNat 64 hv) := by
    rw [hlv2v, hcap2, hfull]; exact hncgt
  refine ⟨?_, hlen2, hVC⟩
  rcases hhv with rfl | rfl
  · have e : (136 - 104 : Nat) = 32 := rfl
    rw [e] at hcw hpw hvw2 hapw
    rw [hcv1 rfl] at hvv2
    rw [hcw1 rfl] at hvw2
    exact ⟨h.t6, hrsp2, hfx2, hrow2, h13, htw, hvv2, hvw2, fun _ hc0 => by
      rw [hcw] at hc0; rw [hcap2, hptr2, hcw, hpw]; exact hapw hc0, hrp'⟩
  · have e : (136 - 32 : Nat) = 104 := rfl
    rw [e] at hcw hpw hvw2 hapw
    rw [hcv2 rfl] at hvv2
    rw [hcw2 rfl] at hvw2
    exact ⟨h.t6, hrsp2, hfx2, hrow2, h13, htw, hvw2, hvv2, fun hc0 _ => by
      rw [hcw] at hc0; rw [hcap2, hptr2, hcw, hpw]; exact (hapw hc0).symm, hrp'⟩

end

end X86.Pilot.LayoutOf

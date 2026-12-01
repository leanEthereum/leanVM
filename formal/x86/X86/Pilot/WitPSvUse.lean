module

public import X86.Pilot.WitPSvPost

/-!
# `Witness::prove`'s `sample_vec` calls: what the cut after keeps of the cut before

Through the walk to a call site and `sample_vec`: a frame word above the walk's bytes and outside the result slot
(`sv_word`), a frame vector whose block the call allocated (`sv_vecKeep`).
-/

namespace X86.Pilot.WitPChal

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' vecE)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **A frame word** above the walk's bytes and outside the result slot, through the walk and the call. -/
theorem sv_word {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} {o L n : Nat} (h : SvAt K m o L n st st1) (so : SvOut K m o n st st1 st2) {x : Nat}
    (h1 : 24 + L ≤ x) (h2 : x + 8 ≤ 87936) (h3 : x + 8 ≤ o ∨ o + 24 ≤ x) :
    word st2.data.dmem (G m + BitVec.ofNat 64 x) = word st.data.dmem (G m + BitVec.ofNat 64 x) := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hL8 := h.L8
  rw [so.kw x (by omega) h2 h3]
  refine h.f1.word fun j hj hx => ?_
  have e24 : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [e24]; omega), e24,
    toNat_add_ofNat _ _ (by omega)] at hx
  omega

/-- **A frame word** by its offset from the body's RSP. -/
theorem sv_fw {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} {o L n : Nat} (h : SvAt K m o L n st st1) (so : SvOut K m o n st st1 st2) {x : Nat}
    (h1 : 24 + L ≤ 32 + x) (h2 : 32 + x + 8 ≤ 87936) (h3 : 32 + x + 8 ≤ o ∨ o + 24 ≤ 32 + x) :
    fw m st2.data.dmem x = fw m st.data.dmem x := by
  unfold fw
  rw [aG]
  exact sv_word hK hpre h so h1 h2 h3

/-- **A frame vector whose block the call allocated** (header above the walk's bytes, outside the result slot),
through the walk and the call. -/
theorem sv_vecKeep {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 st2 : MachineState} {o L n : Nat} (h : SvAt K m o L n st st1)
    (so : SvOut K m o n st st1 st2) {v : Nat} (hv1 : 24 + L ≤ v) (hv2 : v + 24 ≤ 87936)
    (hv3 : v + 24 ≤ o ∨ o + 24 ≤ v) {xs : List V} (hV : VecAt st.data.dmem (G m + BitVec.ofNat 64 v) 16)
    (hE : vecE st.data.dmem (G m + BitVec.ofNat 64 v) = xs) (hF : FreshV m st.data.dmem (G m + BitVec.ofNat 64 v)) :
    VecAt st2.data.dmem (G m + BitVec.ofNat 64 v) 16 ∧ vecE st2.data.dmem (G m + BitVec.ofNat 64 v) = xs ∧
      FreshV m st2.data.dmem (G m + BitVec.ofNat 64 v) := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hL8 := h.L8
  have hk02 : Kept st.data.dmem st2.data.dmem := h.k1.trans so.k12
  have hw : ∀ x, x ≤ 16 → word st2.data.dmem (G m + BitVec.ofNat 64 v + BitVec.ofNat 64 x) =
      word st.data.dmem (G m + BitVec.ofNat 64 v + BitVec.ofNat 64 x) := fun x hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact sv_word hK hpre h so (by omega) (by omega) (by omega)
  have hc : word st2.data.dmem (G m + BitVec.ofNat 64 v) = word st.data.dmem (G m + BitVec.ofNat 64 v) := by
    have := hw 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hcap : capAt st2.data.dmem (G m + BitVec.ofNat 64 v) = capAt st.data.dmem (G m + BitVec.ofNat 64 v) := by
    unfold capAt; rw [hc]
  have hp : ptrAt st2.data.dmem (G m + BitVec.ofNat 64 v) = ptrAt st.data.dmem (G m + BitVec.ofNat 64 v) :=
    hw 8 (by decide)
  have hl : lenAt st2.data.dmem (G m + BitVec.ofNat 64 v) = lenAt st.data.dmem (G m + BitVec.ofNat 64 v) := by
    unfold lenAt; rw [hw 16 (by decide)]
  -- the block's bytes
  have hb : ∀ i < capAt st.data.dmem (G m + BitVec.ofNat 64 v) * 16,
      st2.data.dmem.get? (ptrAt st.data.dmem (G m + BitVec.ofNat 64 v) + BitVec.ofNat 64 i) =
        st.data.dmem.get? (ptrAt st.data.dmem (G m + BitVec.ofNat 64 v) + BitVec.ofNat 64 i) := fun i hi => by
    have hc0 : capAt st.data.dmem (G m + BitVec.ofNat 64 v) ≠ 0 := fun h0 => by rw [h0] at hi; omega
    obtain ⟨-, -, oM, -, oG, -⟩ := hV.own hc0
    have hmn := hF hc0 i hi
    have hs := oM i hi
    have hs1 := h.k1 _ hs
    have hnb : ¬InRange base size (ptrAt st.data.dmem (G m + BitVec.ofNat 64 v) + BitVec.ofNat 64 i) :=
      not_inRange_of_apart oG (hV.own hc0).2.2.2.1 base_nw hi
    rw [so.kf _ hs1 hmn hnb]
    refine h.f1 _ fun hx => ?_
    have e24 : (G m + BitVec.ofNat 64 24).toNat = (G m).toNat + 24 := toNat_add_ofNat _ _ (by omega)
    obtain ⟨sM, -, -⟩ := stackPart hpre (b := G m + BitVec.ofNat 64 24) (n := L) (by rw [e24]; omega)
      (by rw [e24]; omega)
    rcases hmn with h0 | h0
    · have := mapped_get sM hx
      rw [h0] at this
      exact absurd this (by decide)
    · exact hpre.stkB _ (stack_in hpre (by omega) (by rw [e24]; omega) (by rw [e24]; omega) hx) h0
  refine ⟨StackOpenHead.vecAt_keep hV hc hp hl (fun hc0 => ?_) hk02, ?_, fun hc0 i hi => ?_⟩
  · obtain ⟨-, -, oM, -, -, -⟩ := hV.own hc0
    have hs := oM 0 (Nat.mul_pos (Nat.pos_of_ne_zero hc0) (by decide))
    rw [BitVec.add_zero] at hs
    rw [so.lv _ (h.k1 _ hs), svWalkLive hK hpre h]
  · rw [← hE]
    unfold vecE
    rw [hp, hl]
    refine StackOpenHead.esAt_congr fun x hx => word_congr fun j hj => ?_
    have hle := hV.le
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hb (x + j) (by omega)
  · rw [hcap] at hc0 hi
    rw [hp]
    exact hF hc0 i hi

end

end

end X86.Pilot.WitPChal

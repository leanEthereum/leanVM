module

public import X86.Pilot.DRdS167G

/-!
# `round` from 167: back from `grow_one`

`XG`: what `grow_one` may change; `Ctx.gp`: its postcondition at the header; `Ctx.keep`: a range of the layout
apart from the stack is as before the walk; `Ctx.keepF`: so is a frame word from 24.
-/

namespace X86.Pilot.DRd.F3

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel X86.Pilot.GrowKit
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)

@[expose] public section

section
variable [XHostV] [AllocModel] {K : Nat} {m : MachineData}

/-- The new capacity's bytes. -/
abbrev n2 (m : MachineData) : Nat := ncap 16 (capAt m.dmem (csOf m)) * 16

/-- What `grow_one` may change. -/
def XG (m d1 d2 : MachineData) (q : BitVec 64) : Prop :=
  InRange (csOf m) 16 q ∨ InRange (xB m).1 (xB m).2 q ∨ InRange (ptrAt d2.dmem (csOf m)) (n2 m) q ∨
    InRange base size q ∨ InRange (GrowOne.W d1) (stack + 216) q

variable {k : Nat} {st st1 st2 : MachineState}

omit [XHostV] [AllocModel] in
theorem n2_pos (m : MachineData) : 64 ≤ n2 m := by
  unfold n2 ncap; rw [minNZ16]; omega

/-- **`grow_one`'s postcondition** at `challenges`. -/
theorem Ctx.gp (hpre : Pre K m) (h : Ctx k K m st st1) (hG : Apart (csOf m) 24 base size)
    (hq : GrowOne.Post 8 16 st1.data st2.data) :
    VecAt st2.data.dmem (csOf m) 16 ∧ capAt st2.data.dmem (csOf m) = ncap 16 (capAt m.dmem (csOf m)) ∧
      lenAt st2.data.dmem (csOf m) = lenAt m.dmem (csOf m) ∧
      Moved st1.data.dmem st2.data.dmem (xB m).1 (xB m).2 (ptrAt st2.data.dmem (csOf m)) (n2 m) 8 ∧
      SameOutside st1.data.dmem st2.data.dmem (XG m st1.data st2.data) ∧
      SavedOut st1.data st2.data (InRange (xB m).1 (xB m).2) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hL1 := h.lay1 hpre
  obtain ⟨hw0, hp1, hl1, hc1, hx1⟩ := h.words hpre
  obtain ⟨hs1, hGW⟩ := h.gw hpre
  have hfxW := hL1.fx (W K m, stack + K + 8) (by simp [Fx])
  have hfxc := hL1.fx (csOf m, 24) (by simp [Fx])
  dsimp only at hfxW hfxc
  have hWN := hfxW.2
  have hcN := hfxc.2
  unfold NoWrap at hWN hcN
  have a25 : SepR (csOf m, 24) (W K m, stack + K + 8) := Lay.ap hL1 (i := 2) (j := 5) (by decide) (by simp)
  have a25' := a25 (by simp) (by simp)
  dsimp only at a25'
  unfold Apart at a25'
  have hfit := hpre.rd.fit.2
  have hfull : lenAt st1.data.dmem (csOf m) = capAt st1.data.dmem (csOf m) := by
    rw [hl1, hc1]; unfold lenAt capAt; rw [h.full]
  obtain ⟨-, gN⟩ := part_ok hfxW.1 hfxW.2 (Kept.refl _) (b := GrowOne.W st1.data) (n := stack + 224)
    (by omega) (by omega)
  have gN' := gN
  unfold NoWrap at gN'
  have hvW : Apart (csOf m) 24 (GrowOne.W st1.data) (stack + 224) := by unfold Apart; omega
  have hf : ncap 16 (capAt st1.data.dmem (csOf m)) * 16 ≤ 2 ^ 63 - 8 := by
    have hcl : capAt m.dmem (csOf m) = lenAt m.dmem (csOf m) := by rw [← hc1, ← hfull, hl1]
    rw [hc1]; unfold ncap; rw [minNZ16]; omega
  obtain ⟨hV2, hcap2, hlen2, -, hM, hF, hS⟩ := growPost h.di (h.vec hpre) hfull hf (by decide)
    (show 16 = 8 * 2 from rfl) (by decide) hfxc.1 hfxc.2 hG hvW gN hq
  have e1 : ptrAt st1.data.dmem (csOf m) = (xB m).1 := by rw [← hx1]; rfl
  have e2 : blkAt st1.data.dmem (csOf m) 16 = (xB m).2 := by rw [← hx1]; rfl
  rw [e1, e2, hc1] at hM
  rw [e1, e2, hc1] at hF
  rw [e1, e2] at hS
  rw [hc1] at hcap2
  exact ⟨hV2, hcap2, hlen2.trans hl1, hM, hF, hS⟩

/-- **A range apart from the header, the stack, the registry and the old block** is as before the walk. -/
theorem Ctx.keep (hpre : Pre K m) (h : Ctx k K m st st1)
    (hM : Moved st1.data.dmem st2.data.dmem (xB m).1 (xB m).2 (ptrAt st2.data.dmem (csOf m)) (n2 m) 8)
    (hF : SameOutside st1.data.dmem st2.data.dmem (XG m st1.data st2.data)) {a : BitVec 64} {n : Nat}
    (hn : NoWrap a n) (hm : Mapped st1.data.dmem a n) (s1 : SepR (a, n) (csOf m, 24))
    (s2 : SepR (a, n) (W K m, stack + K + 8)) (s3 : SepR (a, n) (base, size)) (s4 : SepR (a, n) (xB m)) :
    ∀ i < n, st2.data.dmem.get? (a + BitVec.ofNat 64 i) = st.data.dmem.get? (a + BitVec.ofNat 64 i) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hL1 := h.lay1 hpre
  obtain ⟨hs1, hGW⟩ := h.gw hpre
  have hWN := (hL1.fx (W K m, stack + K + 8) (by simp [Fx])).2
  have hcN := (hL1.fx (csOf m, 24) (by simp [Fx])).2
  have hxN := (hL1.map (xB m) List.mem_cons_self).2
  dsimp only at hWN hcN
  have hWN' := hWN
  unfold NoWrap at hWN'
  have hB8 : (B m + BitVec.ofNat 64 8).toNat = (B m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have o1 := out_sub (out_sep s1 hn hcN) hcN (c := csOf m) (n'' := 16) (hcN.mono (by decide)) (Nat.le_refl _)
    (by omega)
  have o2 := out_sep s2 hn hWN
  have o3 := out_sep s3 hn base_nw
  have o4 := out_sep (b := (xB m).1) (n' := (xB m).2) s4 hn hxN
  have o5 := out_new hM hm o4
  have o6 := out_sub o2 hWN (c := GrowOne.W st1.data) (n'' := stack + 216) (by unfold NoWrap; omega) (by omega)
    (by omega)
  have o7 := out_sub o2 hWN (c := B m + BitVec.ofNat 64 8) (n'' := 8) (by unfold NoWrap; omega) (by omega)
    (by omega)
  intro i hi
  refine (hF _ ?_).trans (h.f1 _ (o7 i hi))
  rintro (hq | hq | hq | hq | hq)
  · exact o1 i hi hq
  · exact o4 i hi hq
  · exact o5 i hi hq
  · exact o3 i hi hq
  · exact o6 i hi hq

/-- **A frame word from 24** is as before the walk. -/
theorem Ctx.keepF (hpre : Pre K m) (h : Ctx k K m st st1)
    (hM : Moved st1.data.dmem st2.data.dmem (xB m).1 (xB m).2 (ptrAt st2.data.dmem (csOf m)) (n2 m) 8)
    (hF : SameOutside st1.data.dmem st2.data.dmem (XG m st1.data st2.data)) {o : Nat} (ho1 : 24 ≤ o)
    (ho2 : o + 8 ≤ 160) :
    word st2.data.dmem (B m + BitVec.ofNat 64 o) = word st.data.dmem (B m + BitVec.ofNat 64 o) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hL1 := h.lay1 hpre
  obtain ⟨hs1, hGW⟩ := h.gw hpre
  have hfxW := hL1.fx (W K m, stack + K + 8) (by simp [Fx])
  have hcN := (hL1.fx (csOf m, 24) (by simp [Fx])).2
  have hxN := (hL1.map (xB m) List.mem_cons_self).2
  dsimp only at hfxW hcN
  have hWN := hfxW.2
  unfold NoWrap at hWN hcN hxN
  have a25 : SepR (csOf m, 24) (W K m, stack + K + 8) := Lay.ap hL1 (i := 2) (j := 5) (by decide) (by simp)
  have a57 : SepR (W K m, stack + K + 8) (xB m) := Lay.ap hL1 (i := 5) (j := 7) (by decide) (by simp)
  have a25' := a25 (by simp) (by simp)
  dsimp only at a25'
  unfold Apart at a25'
  have wG := hpre.rd.stk.wG
  unfold Apart at wG
  have hb := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hb
  have ha : (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hB8 : (B m + BitVec.ofNat 64 8).toNat = (B m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have nx : ∀ q : BitVec 64, (B m).toNat ≤ q.toNat → q.toNat < (B m).toNat + 160 →
      ¬InRange (xB m).1 (xB m).2 q := by
    intro q hq1 hq2 hx
    by_cases h0 : (xB m).2 = 0
    · unfold InRange at hx; omega
    · have a := a57 (by omega) h0
      dsimp only at a
      unfold Apart at a
      rw [inRange_iff hxN] at hx
      omega
  rw [keepW hF (by omega) fun q hq => ?_, keepW h.f1 (by omega) fun q hq => ?_]
  · rw [inRange_iff (by omega), hB8] at hq; omega
  · refine Classical.byContradiction fun hn => ?_
    have hq1 : (B m).toNat + o ≤ q.toNat ∧ q.toNat < (B m).toNat + o + 8 := by omega
    rcases hq with hq | hq | hq | hq | hq
    · rw [inRange_iff (by omega)] at hq; omega
    · exact nx q (by omega) (by omega) hq
    · have hin : InRange (W K m) (stack + K + 8) q := by rw [inRange_iff hWN]; omega
      exact hM.not_new (inRange_get hfxW.1 hin) (nx q (by omega) (by omega)) hq
    · rw [inRange_iff hb] at hq; omega
    · rw [inRange_iff (by omega), hGW] at hq; omega

end

end

end X86.Pilot.DRd.F3

module

public import X86.Pilot.DRdS167P

/-!
# `round` from 167: `grow_one` returned, at 173

`Ctx.post`: from `grow_one`'s postcondition, the cut `A173`: the challenges' block moved to the end of the layout,
every other range kept.
-/

namespace X86.Pilot.DRd.F3

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel X86.Pilot.GrowKit
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)

@[expose] public section

section
variable [XHostV] [AllocModel] {K : Nat} {m : MachineData} {k : Nat} {st st1 st2 : MachineState}

theorem Ctx.k_self (hpre : Pre K m) (h : Ctx k K m st st1)
    (hM : Moved st1.data.dmem st2.data.dmem (xB m).1 (xB m).2 (ptrAt st2.data.dmem (csOf m)) (n2 m) 8)
    (hF : SameOutside st1.data.dmem st2.data.dmem (XG m st1.data st2.data)) :
    ∀ i < (selfOf m, 232).2, st2.data.dmem.get? ((selfOf m, 232).1 + BitVec.ofNat 64 i) =
      st.data.dmem.get? ((selfOf m, 232).1 + BitVec.ofNat 64 i) := by
  have hL1 := h.lay1 hpre
  have f := hL1.fx (selfOf m, 232) (by simp [Fx])
  exact h.keep hpre hM hF f.2 f.1
    (Lay.ap hL1 (i := 0) (j := 2) (by decide) (by simp))
    (Lay.ap hL1 (i := 0) (j := 5) (by decide) (by simp))
    (Lay.ap hL1 (i := 0) (j := 6) (by decide) (by simp))
    (Lay.ap hL1 (i := 0) (j := 7) (by decide) (by simp))

theorem Ctx.k_msH (hpre : Pre K m) (h : Ctx k K m st st1)
    (hM : Moved st1.data.dmem st2.data.dmem (xB m).1 (xB m).2 (ptrAt st2.data.dmem (csOf m)) (n2 m) 8)
    (hF : SameOutside st1.data.dmem st2.data.dmem (XG m st1.data st2.data)) :
    ∀ i < (msOf m, 24).2, st2.data.dmem.get? ((msOf m, 24).1 + BitVec.ofNat 64 i) =
      st.data.dmem.get? ((msOf m, 24).1 + BitVec.ofNat 64 i) := by
  have hL1 := h.lay1 hpre
  have f := hL1.fx (msOf m, 24) (by simp [Fx])
  exact h.keep hpre hM hF f.2 f.1
    (Lay.ap hL1 (i := 1) (j := 2) (by decide) (by simp))
    (Lay.ap hL1 (i := 1) (j := 5) (by decide) (by simp))
    (Lay.ap hL1 (i := 1) (j := 6) (by decide) (by simp))
    (Lay.ap hL1 (i := 1) (j := 7) (by decide) (by simp))

theorem Ctx.k_uH (hpre : Pre K m) (h : Ctx k K m st st1)
    (hM : Moved st1.data.dmem st2.data.dmem (xB m).1 (xB m).2 (ptrAt st2.data.dmem (csOf m)) (n2 m) 8)
    (hF : SameOutside st1.data.dmem st2.data.dmem (XG m st1.data st2.data)) :
    ∀ i < (uOf m, 24).2, st2.data.dmem.get? ((uOf m, 24).1 + BitVec.ofNat 64 i) =
      st.data.dmem.get? ((uOf m, 24).1 + BitVec.ofNat 64 i) := by
  have hL1 := h.lay1 hpre
  have f := hL1.fx (uOf m, 24) (by simp [Fx])
  exact h.keep hpre hM hF f.2 f.1
    (sepR_symm (Lay.ap hL1 (i := 2) (j := 3) (by decide) (by simp)))
    (Lay.ap hL1 (i := 3) (j := 5) (by decide) (by simp))
    (Lay.ap hL1 (i := 3) (j := 6) (by decide) (by simp))
    (Lay.ap hL1 (i := 3) (j := 7) (by decide) (by simp))

theorem Ctx.k_mH (hpre : Pre K m) (h : Ctx k K m st st1)
    (hM : Moved st1.data.dmem st2.data.dmem (xB m).1 (xB m).2 (ptrAt st2.data.dmem (csOf m)) (n2 m) 8)
    (hF : SameOutside st1.data.dmem st2.data.dmem (XG m st1.data st2.data)) :
    ∀ i < (mOf m, 24).2, st2.data.dmem.get? ((mOf m, 24).1 + BitVec.ofNat 64 i) =
      st.data.dmem.get? ((mOf m, 24).1 + BitVec.ofNat 64 i) := by
  have hL1 := h.lay1 hpre
  have f := hL1.fx (mOf m, 24) (by simp [Fx])
  exact h.keep hpre hM hF f.2 f.1
    (sepR_symm (Lay.ap hL1 (i := 2) (j := 4) (by decide) (by simp)))
    (Lay.ap hL1 (i := 4) (j := 5) (by decide) (by simp))
    (Lay.ap hL1 (i := 4) (j := 6) (by decide) (by simp))
    (Lay.ap hL1 (i := 4) (j := 7) (by decide) (by simp))

theorem Ctx.k_uB (hpre : Pre K m) (h : Ctx k K m st st1)
    (hM : Moved st1.data.dmem st2.data.dmem (xB m).1 (xB m).2 (ptrAt st2.data.dmem (csOf m)) (n2 m) 8)
    (hF : SameOutside st1.data.dmem st2.data.dmem (XG m st1.data st2.data)) :
    ∀ i < (blkR m.dmem (uOf m) 16).2, st2.data.dmem.get? ((blkR m.dmem (uOf m) 16).1 + BitVec.ofNat 64 i) =
      st.data.dmem.get? ((blkR m.dmem (uOf m) 16).1 + BitVec.ofNat 64 i) := by
  have hL1 := h.lay1 hpre
  have f := hL1.map (blkR m.dmem (uOf m) 16) (by simp)
  exact h.keep hpre hM hF f.2 f.1
    (sepR_symm (Lay.ap hL1 (i := 2) (j := 8) (by decide) (by simp)))
    (sepR_symm (Lay.ap hL1 (i := 5) (j := 8) (by decide) (by simp)))
    (sepR_symm (Lay.ap hL1 (i := 6) (j := 8) (by decide) (by simp)))
    (sepR_symm (Lay.ap hL1 (i := 7) (j := 8) (by decide) (by simp)))

theorem Ctx.k_mB (hpre : Pre K m) (h : Ctx k K m st st1)
    (hM : Moved st1.data.dmem st2.data.dmem (xB m).1 (xB m).2 (ptrAt st2.data.dmem (csOf m)) (n2 m) 8)
    (hF : SameOutside st1.data.dmem st2.data.dmem (XG m st1.data st2.data)) :
    ∀ i < (blkR m.dmem (mOf m) 16).2, st2.data.dmem.get? ((blkR m.dmem (mOf m) 16).1 + BitVec.ofNat 64 i) =
      st.data.dmem.get? ((blkR m.dmem (mOf m) 16).1 + BitVec.ofNat 64 i) := by
  have hL1 := h.lay1 hpre
  have f := hL1.map (blkR m.dmem (mOf m) 16) (by simp)
  exact h.keep hpre hM hF f.2 f.1
    (sepR_symm (Lay.ap hL1 (i := 2) (j := 9) (by decide) (by simp)))
    (sepR_symm (Lay.ap hL1 (i := 5) (j := 9) (by decide) (by simp)))
    (sepR_symm (Lay.ap hL1 (i := 6) (j := 9) (by decide) (by simp)))
    (sepR_symm (Lay.ap hL1 (i := 7) (j := 9) (by decide) (by simp)))

theorem Ctx.k_msB (hpre : Pre K m) (h : Ctx k K m st st1)
    (hM : Moved st1.data.dmem st2.data.dmem (xB m).1 (xB m).2 (ptrAt st2.data.dmem (csOf m)) (n2 m) 8)
    (hF : SameOutside st1.data.dmem st2.data.dmem (XG m st1.data st2.data)) :
    ∀ i < (blkR st.data.dmem (msOf m) 16).2,
      st2.data.dmem.get? ((blkR st.data.dmem (msOf m) 16).1 + BitVec.ofNat 64 i) =
      st.data.dmem.get? ((blkR st.data.dmem (msOf m) 16).1 + BitVec.ofNat 64 i) := by
  have hL1 := h.lay1 hpre
  have f := hL1.map (blkR st.data.dmem (msOf m) 16) (by simp)
  exact h.keep hpre hM hF f.2 f.1
    (sepR_symm (Lay.ap hL1 (i := 2) (j := 10) (by decide) (by simp)))
    (sepR_symm (Lay.ap hL1 (i := 5) (j := 10) (by decide) (by simp)))
    (sepR_symm (Lay.ap hL1 (i := 6) (j := 10) (by decide) (by simp)))
    (sepR_symm (Lay.ap hL1 (i := 7) (j := 10) (by decide) (by simp)))

/-- **Back from `grow_one`**: `A173`. -/
theorem Ctx.post (hpre : Pre K m) (h : Ctx k K m st st1) (hG : Apart (csOf m) 24 base size)
    (hpc2 : st2.pc = Host.addrOf (k + 173)) (hsp2 : rspOf st2.data = rspOf st1.data + 8#64)
    (hq : GrowOne.Post 8 16 st1.data st2.data) : A173 k K m st2 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hL1 := h.lay1 hpre
  obtain ⟨hw0, hp1, hl1, hc1, hx1⟩ := h.words hpre
  obtain ⟨hV2, hcap2, hlen2, hM, hF, hS⟩ := h.gp hpre hG hq
  have k_self := h.k_self hpre hM hF
  have k_msH := h.k_msH hpre hM hF
  have k_uH := h.k_uH hpre hM hF
  have k_mH := h.k_mH hpre hM hF
  have k_uB := h.k_uB hpre hM hF
  have k_mB := h.k_mB hpre hM hF
  have k_msB := h.k_msB hpre hM hF
  have hfit := hpre.rd.fit.2
  have hcl : capAt m.dmem (csOf m) = lenAt m.dmem (csOf m) := by unfold lenAt capAt; rw [h.full]
  -- The layout.
  have hlay := hL1.swap (r := (ptrAt st2.data.dmem (csOf m), n2 m))
    (fun q hq hs => h.k1 q (h.hA.h2.cf.kept q hq hs)) (by have := n2_pos m; omega)
    hM.2.1 hM.2.2.1 hM.2.2.2.1
    (fun i hi => (Classical.em (InRange (xB m).1 (xB m).2 (ptrAt st2.data.dmem (csOf m) + BitVec.ofNat 64 i))).elim
      .inl fun hn => .inr (hM.2.2.2.2.2.2.1 i hi hn)) hS.2.1 (Realloc.of_moved hM).2.2 hM.2.2.2.2.2.2.2.2.1
  have wms : ∀ o, o + 8 ≤ 24 → word st2.data.dmem (msOf m + BitVec.ofNat 64 o) =
      word st.data.dmem (msOf m + BitVec.ofNat 64 o) := fun o ho => word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact k_msH _ (by omega)
  have wms0 := wms 0 (by decide)
  rw [BitVec.add_zero] at wms0
  have pms : ptrAt st2.data.dmem (msOf m) = ptrAt st.data.dmem (msOf m) := wms 8 (by decide)
  have lms : lenAt st2.data.dmem (msOf m) = lenAt st.data.dmem (msOf m) := by unfold lenAt; rw [wms 16 (by decide)]
  have cms : capAt st2.data.dmem (msOf m) = capAt st.data.dmem (msOf m) := by unfold capAt; rw [wms0]
  have ems : blkR st2.data.dmem (msOf m) 16 = blkR st.data.dmem (msOf m) 16 := by
    unfold blkR blkAt; rw [pms, cms]
  have ecs : blkR st2.data.dmem (csOf m) 16 = (ptrAt st2.data.dmem (csOf m), n2 m) := by
    unfold blkR blkAt; rw [hcap2, ite_eq_right (by have := n2_pos m; unfold n2 at this; omega)]
  have hlay2 : Lay K m st2.data.dmem [blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16,
      blkR st2.data.dmem (msOf m) 16, blkR st2.data.dmem (csOf m) 16] := by
    rw [ems, ecs]; exact hlay
  have hrsp : rspOf st2.data = B m + BitVec.ofNat 64 16 := by rw [hsp2, h.sp, ← add_ofNat_add]
  have hcw : word st2.data.dmem (B m + BitVec.ofNat 64 24) = ADModel.hi (smp m).2 :=
    (h.keepF hpre hM hF (o := 24) (by decide) (by decide)).trans h.hA.h2.cw
  have hfs : fsOf st2.data.dmem (selfOf m) = (smp m).1 := (fsOf_congr k_self).trans h.hA.h2.fs
  have h13 : reg st2.data .r13 = ADModel.lo (smp m).2 := (hS.1 .r13 rfl).trans (h.r13.trans h.hA.h2.r13)
  have h14 : reg st2.data .r14 = csOf m := (hS.1 .r14 rfl).trans h.r14
  have hbx : reg st2.data .rbx = word m.dmem (csOf m + BitVec.ofNat 64 16) := (hS.1 .rbx rfl).trans h.bx
  have hcf : CallFrameOut m (B m) (ws m) (InAny (blks m)) st2.data := by
    refine ⟨fun p hp => ?_, ?_, fun q hq hs => ?_⟩
    · have ho : 32 ≤ p.1 ∧ p.1 ≤ 152 := by
        simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      exact (h.keepF hpre hM hF (by omega) (by omega)).trans (h.hA.h2.cf.words p hp)
    · rw [hS.2.2, h.df1]; exact h.hA.h2.cf.df
    · exact hS.2.1 q (fun hx => hq ⟨xB m, by simp [blks, hdrs], hx⟩) (h.k1 q (h.hA.h2.cf.kept q hq hs))
  -- What may differ.
  obtain ⟨hs1, hGW⟩ := h.gw hpre
  have hWN := (hL1.fx (W K m, stack + K + 8) (by simp [Fx])).2
  have hcN := (hL1.fx (csOf m, 24) (by simp [Fx])).2
  have hxN := (hL1.map (xB m) List.mem_cons_self).2
  dsimp only at hWN hcN
  have hWN' := hWN
  unfold NoWrap at hWN'
  have hB8 : (B m + BitVec.ofNat 64 8).toNat = (B m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have hxm : xB m ∈ blks m := by simp [blks, hdrs, xB]
  have hdty : SameOutside m.dmem st2.data.dmem (Dty K m) := by
    refine ((h.hA.h2.dty.trans h.f1).trans hF).mono fun q hq => ?_
    rcases hq with (hq | hq) | hq
    · exact hq
    · right; right; right; right; left
      rw [inRange_iff (by omega), hB8] at hq
      rw [inRange_iff (by omega)]
      omega
    · rcases hq with hq | hq | hq | hq | hq
      · right; left
        refine ⟨(csOf m, 24), by simp [hdrs], ?_⟩
        show InRange (csOf m) 24 q
        unfold NoWrap at hcN
        rw [inRange_iff (by omega)] at hq
        rw [inRange_iff hcN]
        omega
      · right; right; left; exact ⟨xB m, hxm, hq⟩
      · by_cases hb : InAny (blks m) q
        · right; right; left; exact hb
        · by_cases hs : (m.dmem.get? q).isSome
          · exact absurd hq (hM.not_new (h.k1 q (h.hA.h2.cf.kept q hb hs)) fun hx => hb ⟨xB m, hxm, hx⟩)
          · right; right; right; right; right; exact Option.not_isSome_iff_eq_none.mp hs
      · right; right; right; left; exact hq
      · right; right; right; right; left
        rw [inRange_iff (by omega), hGW] at hq
        rw [inRange_iff (by omega)]
        omega
  -- The messages.
  obtain ⟨hmsV, hmsE⟩ := h.hA.ms
  have hmsV2 : VecAt st2.data.dmem (msOf m) 16 := by
    refine vecAt_of hmsV wms0 pms lms fun h0 => ?_
    have e : blkR st.data.dmem (msOf m) 16 = (ptrAt st.data.dmem (msOf m), capAt st.data.dmem (msOf m) * 16) := by
      unfold blkR blkAt; rw [ite_eq_right h0]
    have hm := hlay2.map (blkR st2.data.dmem (msOf m) 16) (by simp)
    have hl := hlay2.lv (blkR st2.data.dmem (msOf m) 16) (by simp)
    rw [ems, e] at hm hl
    exact ⟨hl (Nat.mul_ne_zero h0 (by decide)), hm.1⟩
  have hmsE2 : vecV st2.data.dmem (msOf m) = vecV st.data.dmem (msOf m) := by
    unfold vecV
    rw [pms, lms]
    refine elV_shift fun i hi => k_msB i ?_
    show i < blkAt st.data.dmem (msOf m) 16
    have := hmsV.le
    unfold blkAt
    split <;> omega
  -- The challenges' elements.
  have hels : elV st2.data.dmem (ptrAt st2.data.dmem (csOf m)) (lenAt st2.data.dmem (csOf m)) =
      vecV m.dmem (csOf m) := by
    rw [hlen2]
    unfold vecV
    refine elV_shift fun i hi => ?_
    have hc0 : capAt m.dmem (csOf m) ≠ 0 := by omega
    have ex : xB m = (ptrAt m.dmem (csOf m), capAt m.dmem (csOf m) * 16) := by
      unfold xB blkR blkAt; rw [ite_eq_right hc0]
    have hi' : i < (xB m).2 := by rw [ex]; omega
    have hn2 : capAt m.dmem (csOf m) * 16 + 16 ≤ n2 m := by unfold n2 ncap; omega
    have hmin : i < min (xB m).2 (n2 m) := by rw [ex]; dsimp only; omega
    have a57 : SepR (W K m, stack + K + 8) (xB m) := Lay.ap hL1 (i := 5) (j := 7) (by decide) (by simp)
    have o := out_sub (out_sep (sepR_symm a57) hxN hWN) hWN (c := B m + BitVec.ofNat 64 8) (n'' := 8)
      (by unfold NoWrap; omega) (by omega) (by omega)
    exact (hM.2.2.2.2.2.1 i hmin).trans ((h.f1 _ (o i hi')).trans (h.hA.ut (xB m) (by simp [xB]) i hi'))
  have hut : UT m st2.data.dmem [(uOf m, 24), (mOf m, 24), blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16] := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact fun i hi => (k_uH i hi).trans (h.hA.ut _ (by simp) i hi)
    · exact fun i hi => (k_mH i hi).trans (h.hA.ut _ (by simp) i hi)
    · exact fun i hi => (k_uB i hi).trans (h.hA.ut _ (by simp) i hi)
    · exact fun i hi => (k_mB i hi).trans (h.hA.ut _ (by simp) i hi)
  exact ⟨hpc2, ⟨hrsp, hcf, hdty, hlay2, hfs, h13, hcw, g0_congr k_self h.hA.h2.g0⟩, h14, hbx,
    ⟨hmsV2, by rw [hmsE2]; exact hmsE⟩,
    ⟨hV2, hlen2, by rw [hlen2, hcap2, ← hcl]; unfold ncap; omega, hels⟩, hut⟩

end

end

end X86.Pilot.DRd.F3

module

public import X86.Pilot.DRdS167Kit

/-!
# `round` from 167: `challenges` full, `grow_one`

`ctx`: the facts at the call (the layout, the header as at the entry, the windows as numbers); `pre_of`:
`grow_one`'s precondition.
-/

namespace X86.Pilot.DRd.F3

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)

@[expose] public section

theorem minNZ16 : GrowAmortized.minNZ 16 = 4 := by decide

section
variable [XHostV] [AllocModel] {K : Nat} {m : MachineData}

/-- The challenges' old block. -/
abbrev xB (m : MachineData) : BitVec 64 × Nat := blkR m.dmem (csOf m) 16

/-- What the call to `grow_one` starts from. -/
structure Ctx (k K : Nat) (m : MachineData) (st st1 : MachineState) : Prop where
  hA : A167 k K m st
  sp : rspOf st1.data = B m + BitVec.ofNat 64 8
  di : reg st1.data .rdi = csOf m
  f1 : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 8) 8)
  k1 : Kept st.data.dmem st1.data.dmem
  df1 : st1.data.df = st.data.df
  r13 : reg st1.data .r13 = reg st.data .r13
  bx : reg st1.data .rbx = word m.dmem (csOf m + BitVec.ofNat 64 16)
  r14 : reg st1.data .r14 = csOf m
  full : word m.dmem (csOf m + BitVec.ofNat 64 16) = word m.dmem (csOf m)

variable {k : Nat} {st st1 : MachineState}

theorem Ctx.lay1 (hpre : Pre K m) (h : Ctx k K m st st1) :
    Lay K m st1.data.dmem [xB m, blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16,
      blkR st.data.dmem (msOf m) 16] := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hL := h.hA.h2.lay
  have hWN := (hL.fx (W K m, stack + K + 8) (by simp [Fx])).2
  have a56 : SepR (W K m, stack + K + 8) (base, size) := Lay.ap hL (i := 5) (j := 6) (by decide) (by simp)
  have hB8 : (B m + BitVec.ofNat 64 8).toNat = (B m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have o := out_sep (sepR_symm a56) base_nw hWN
  refine hL.keep h.k1 (live_eq h.f1 fun i hi => out_sub o hWN (by unfold NoWrap; omega) ?_ ?_ i hi)
  · rw [hB8]; omega
  · rw [hB8]; omega

/-- The header as at the entry. -/
theorem Ctx.hdr (hpre : Pre K m) (h : Ctx k K m st st1) :
    ∀ i < 24, st1.data.dmem.get? (csOf m + BitVec.ofNat 64 i) = m.dmem.get? (csOf m + BitVec.ofNat 64 i) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hL := h.hA.h2.lay
  have hWN := (hL.fx (W K m, stack + K + 8) (by simp [Fx])).2
  have hcN := (hL.fx (csOf m, 24) (by simp [Fx])).2
  have a25 : SepR (csOf m, 24) (W K m, stack + K + 8) := Lay.ap hL (i := 2) (j := 5) (by decide) (by simp)
  have hB8 : (B m + BitVec.ofNat 64 8).toNat = (B m).toNat + 8 := toNat_add_ofNat _ _ (by omega)
  have o := out_sub (out_sep a25 hcN hWN) hWN (c := B m + BitVec.ofNat 64 8) (n'' := 8) (by unfold NoWrap; omega)
    (by rw [hB8]; omega) (by rw [hB8]; omega)
  intro i hi
  exact (h.f1 _ (o i hi)).trans (h.hA.ut (csOf m, 24) List.mem_cons_self i hi)

theorem Ctx.words (hpre : Pre K m) (h : Ctx k K m st st1) :
    word st1.data.dmem (csOf m) = word m.dmem (csOf m) ∧ ptrAt st1.data.dmem (csOf m) = ptrAt m.dmem (csOf m) ∧
      lenAt st1.data.dmem (csOf m) = lenAt m.dmem (csOf m) ∧ capAt st1.data.dmem (csOf m) = capAt m.dmem (csOf m) ∧
      blkR st1.data.dmem (csOf m) 16 = xB m := by
  have hh := h.hdr hpre
  have w : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (csOf m + BitVec.ofNat 64 o) =
      word m.dmem (csOf m + BitVec.ofNat 64 o) := fun o ho => word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hh _ (by omega)
  have w0 := w 0 (by decide)
  rw [BitVec.add_zero] at w0
  have hp : ptrAt st1.data.dmem (csOf m) = ptrAt m.dmem (csOf m) := w 8 (by decide)
  have hc : capAt st1.data.dmem (csOf m) = capAt m.dmem (csOf m) := by unfold capAt; rw [w0]
  refine ⟨w0, hp, by unfold lenAt; rw [w 16 (by decide)], hc, ?_⟩
  unfold xB blkR blkAt
  rw [hp, hc]

/-- The old block, live and data memory at the call. -/
theorem Ctx.xblk (hpre : Pre K m) (h : Ctx k K m st st1) (h0 : capAt m.dmem (csOf m) ≠ 0) :
    live st1.data.dmem (ptrAt m.dmem (csOf m)) = some (capAt m.dmem (csOf m) * 16) ∧
      Mapped st1.data.dmem (ptrAt m.dmem (csOf m)) (capAt m.dmem (csOf m) * 16) := by
  have hL1 := h.lay1 hpre
  have e : xB m = (ptrAt m.dmem (csOf m), capAt m.dmem (csOf m) * 16) := by
    unfold xB blkR blkAt; rw [ite_eq_right h0]
  have hm := hL1.map (xB m) List.mem_cons_self
  have hl := hL1.lv (xB m) List.mem_cons_self
  rw [e] at hm hl
  exact ⟨hl (by have := (hpre.rd.vec (csOf m) (by simp [hdrs])).capOk; omega), hm.1⟩

/-- `challenges` at the call. -/
theorem Ctx.vec (hpre : Pre K m) (h : Ctx k K m st st1) : VecAt st1.data.dmem (csOf m) 16 := by
  obtain ⟨hw0, hp1, hl1, -, -⟩ := h.words hpre
  exact vecAt_of (hpre.rd.vec (csOf m) (by simp [hdrs])) hw0 hp1 hl1 (h.xblk hpre)

/-- `grow_one`'s window as a number. -/
theorem Ctx.gw (hpre : Pre K m) (h : Ctx k K m st st1) :
    (rspOf st1.data).toNat = (B m).toNat + 8 ∧
      (GrowOne.W st1.data).toNat = (B m).toNat + 8 - (stack + 216) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hs : (rspOf st1.data).toNat = (B m).toNat + 8 := by rw [h.sp, toNat_add_ofNat _ _ (by omega)]
  refine ⟨hs, ?_⟩
  unfold GrowOne.W
  rw [toNat_below (by omega), hs]

/-- **`grow_one`'s precondition**, the header apart from the registry. -/
theorem Ctx.pre (hpre : Pre K m) (h : Ctx k K m st st1) (hG : Apart (csOf m) 24 base size) :
    GrowOne.PreNN 8 16 st1.data := by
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
  have a57 : SepR (W K m, stack + K + 8) (xB m) := Lay.ap hL1 (i := 5) (j := 7) (by decide) (by simp)
  have a25' := a25 (by simp) (by simp)
  dsimp only at a25'
  unfold Apart at a25'
  have wG := hpre.rd.stk.wG
  unfold Apart at wG
  have hb := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hb
  have hfit := hpre.rd.fit.2
  have hfull : lenAt m.dmem (csOf m) = capAt m.dmem (csOf m) := by unfold lenAt capAt; rw [h.full]
  obtain ⟨gM, gN⟩ := part_ok hfxW.1 hfxW.2 (Kept.refl _) (b := GrowOne.W st1.data) (n := stack + 224)
    (by omega) (by omega)
  have gN' := gN
  unfold NoWrap at gN'
  refine growPre h.di (h.vec hpre) ?_ (by omega) ?_ gM gN ?_ hfxc.1 hfxc.2 hG ?_ (fun h0 => ?_) ?_
  · rw [hc1]; unfold ncap; rw [minNZ16]; omega
  · rw [hs1]; have := hpre.rd.al; omega
  · unfold Apart; omega
  · unfold Apart; omega
  · rw [hc1] at h0 ⊢
    rw [hp1]
    have e : xB m = (ptrAt m.dmem (csOf m), capAt m.dmem (csOf m) * 16) := by
      unfold xB blkR blkAt; rw [ite_eq_right h0]
    have hxN := (hL1.map (xB m) List.mem_cons_self).2
    have a := a57 (by omega) (by rw [e]; have := (hpre.rd.vec (csOf m) (by simp [hdrs])).capOk; omega)
    rw [e] at a hxN
    dsimp only at a hxN
    unfold Apart at a ⊢
    unfold NoWrap at hxN
    omega
  · rw [h.df1, h.hA.h2.cf.df]; exact hpre.rd.stk.df

end

end

end X86.Pilot.DRd.F3

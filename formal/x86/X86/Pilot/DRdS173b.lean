module

public import X86.Pilot.DRdS173a

/-!
# `round`: from 173 to `fold(u)`'s call

`notWS`: a range apart from the stack window and `challenges`' header and block misses the walk's writes. `pre`: at
the call, the registry, the frame, `Dty`, the layout and `u`'s block as at 173.
-/

namespace X86.Pilot.DRd.F2

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)

@[expose] public section

section
variable [XHostV] [AllocModel] {K : Nat} {m : MachineData}

/-- A range apart from the stack window and `challenges`' header and block misses the walk's writes. -/
theorem notWS (hpre : Pre K m) {k : Nat} {st : MachineState} (hA : A173 k K m st) {a : BitVec 64} {n : Nat}
    (hn : NoWrap a n) (h5 : SepR (a, n) (W K m, stack + K + 8)) (h2 : SepR (a, n) (csOf m, 24))
    (h10 : SepR (a, n) (blkR st.data.dmem (csOf m) 16)) : ∀ i < n, ¬WS m st.data.dmem (a + BitVec.ofNat 64 i) := by
  intro i hi hx
  obtain ⟨hr, hcn, hcb, -, -, -, -, -⟩ := nums hA
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  rw [hcb] at h10
  have hn0 : n ≠ 0 := by omega
  unfold NoWrap at hn
  have hq : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat _ _ (by omega)
  have a5 := h5 hn0 (by show stack + K + 8 ≠ 0; omega)
  have a2 := h2 hn0 (by show (24 : Nat) ≠ 0; decide)
  have a10 := h10 hn0 (by show capAt st.data.dmem (csOf m) * 16 ≠ 0; omega)
  unfold Apart at a5 a2 a10
  dsimp only at a5 a2 a10
  unfold WS slotN at hx
  rw [hq] at hx
  omega

/-- **At `fold(u)`'s call**: the registry, the frame, `Dty`, the layout and `u`'s block as at 173. -/
theorem pre (hpre : Pre K m) {k : Nat} {st : MachineState} (hA : A173 k K m st) {d' : MachineData}
    (hk' : Kept st.data.dmem d'.dmem) (hdf' : d'.df = st.data.df)
    (hwr : SameOutside st.data.dmem d'.dmem (WS m st.data.dmem)) :
    live d'.dmem = live st.data.dmem ∧ CallFrameOut m (B m) (ws m) (InAny (blks m)) d' ∧
      SameOutside m.dmem d'.dmem (Dty K m) ∧
      Lay K m d'.dmem [blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16, blkR st.data.dmem (msOf m) 16,
        blkR st.data.dmem (csOf m) 16] ∧ UT m d'.dmem [blkR m.dmem (uOf m) 16] := by
  obtain ⟨hr, hcn, hcb, hcm, a25, a5c, a2c, abase⟩ := nums hA
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hL := hA.h2.lay
  have hWn := hpre.rd.stk.wNw
  unfold NoWrap at hWn
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have hcsN := (hpre.rd.hMap (csOf m) (by simp [hdrs])).2
  unfold NoWrap at hcsN
  have a25' := a25
  have a5c' := a5c
  have a2c' := a2c
  unfold Apart at a25' a5c' a2c'
  have hlive : live d'.dmem = live st.data.dmem := AllocModel.live_congr fun i hi => hwr _ fun hx => by
    obtain ⟨ab1, ab2, ab3⟩ := abase (by omega)
    unfold Apart at ab1 ab2 ab3
    have hq : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
    unfold WS slotN at hx
    rw [hq] at hx
    omega
  have hU := blk_eq hpre (v := uOf m) (by simp [hdrs]) hpre.u2
  have hUm := hL.map (blkR m.dmem (uOf m) 16) (by simp)
  rw [hU] at hUm
  refine ⟨hlive, ⟨hA.h2.cf.words.keep hwr fun p hp j hj hx => ?_, hdf'.trans hA.h2.cf.df,
    fun q h1 h2 => hk' q (hA.h2.cf.kept q h1 h2)⟩, (hA.h2.dty.trans hwr).mono fun q hq => ?_,
    hL.keep hk' fun q => congrFun hlive q, fun r hr' i hi => ?_⟩
  · have ho : 32 ≤ p.1 ∧ p.1 ≤ 152 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have ha : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + p.1 + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    unfold WS slotN at hx
    rw [ha] at hx
    omega
  · rcases hq with hq | hq
    · exact hq
    unfold WS slotN at hq
    rcases hq with hq | hq | hq
    · refine .inr (.inr (.inr (.inr (.inl ?_))))
      rw [inRange_iff (by omega)]
      omega
    · exact .inr (.inl ⟨(csOf m, 24), by simp [hdrs], by rw [inRange_iff hcsN]; omega⟩)
    · have hnb := hL.nb (blkR st.data.dmem (csOf m) 16) (by simp)
      rw [hcb] at hnb
      have e : ptrAt st.data.dmem (csOf m) + BitVec.ofNat 64 (q - ptrAt st.data.dmem (csOf m)).toNat = q := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      have hlt : (q - ptrAt st.data.dmem (csOf m)).toNat < capAt st.data.dmem (csOf m) * 16 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega))]
        omega
      rcases hnb _ hlt with h | h
      · rw [e] at h; exact .inr (.inr (.inl h))
      · rw [e] at h; exact .inr (.inr (.inr (.inr (.inr h))))
  · rw [List.mem_singleton] at hr'
    subst hr'
    refine (hwr _ ?_).trans (hA.ut _ (by simp) i hi)
    rw [hU] at hi ⊢
    refine notWS hpre hA hUm.2 ?_ ?_ ?_ i hi
    · have := sepR_symm (lap hL 5 7 (by decide) (by simp) rfl rfl)
      rw [hU] at this; exact this
    · have := sepR_symm (lap hL 2 7 (by decide) (by simp) rfl rfl)
      rw [hU] at this; exact this
    · have := lap hL 7 10 (by decide) (by simp) rfl rfl
      rw [hU] at this; exact this

end

end

end X86.Pilot.DRd.F2

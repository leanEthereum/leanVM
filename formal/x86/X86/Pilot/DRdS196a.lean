module

public import X86.Pilot.DRdS173d
public import X86.Pilot.DRdWalks
public import X86.Code.F.Deferred_round_58de4d22
public import X86.Sym

/-!
# `round`: `u`'s new header stored (196), before `fold(m)`

From `A196` the walk writes the return address and `u`'s header (`WS6`). `kr6`: a range apart from the stack window,
the registry and `u`'s header keeps its bytes through the walk and `fold`. `pre6`: the registry, the frame, `Dty`,
the layout and `m`'s block as at 196, at the call.
-/

namespace X86.Pilot.DRd.F2

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)

@[expose] public section

section
variable [XHostV] [AllocModel] {K : Nat} {m : MachineData}

/-- What the walk from 196 writes. -/
def WS6 (m : MachineData) (q : BitVec 64) : Prop :=
  ((B m).toNat + 8 ≤ q.toNat ∧ q.toNat < (B m).toNat + 16) ∨
    ((uOf m).toNat ≤ q.toNat ∧ q.toNat < (uOf m).toNat + 24)

/-- A range apart from the stack window, the registry and `u`'s header keeps its bytes. -/
theorem kr6 {d d2 : DataMem} (hpre : Pre K m)
    (kq : ∀ q, (d.get? q).isSome → ¬InRange base size q → ¬((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 16) →
      ¬InRange (B m + BitVec.ofNat 64 80) 24 q → ¬InRange (uOf m) 24 q → d2.get? q = d.get? q)
    {a : BitVec 64} {n : Nat} (hn : NoWrap a n) (hm : Mapped d a n)
    (h5 : SepR (a, n) (W K m, stack + K + 8)) (h6 : SepR (a, n) (base, size)) (h3 : SepR (a, n) (uOf m, 24)) :
    ∀ i < n, d2.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) := by
  intro i hi
  have hn0 : n ≠ 0 := by omega
  unfold NoWrap at hn
  have hq : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := toNat_add_ofNat _ _ (by omega)
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have hu := (hpre.rd.hMap (uOf m) (by simp [hdrs])).2
  unfold NoWrap at hu
  have a5 := h5 hn0 (by show stack + K + 8 ≠ 0; omega)
  have a3 := h3 hn0 (by show (24 : Nat) ≠ 0; decide)
  unfold Apart at a5 a3
  dsimp only at a5 a3
  refine kq _ (hm i hi) (fun hb => ?_) (by rw [hq]; omega) ?_ (by rw [inRange_iff hu, hq]; omega)
  · have hs0 : size ≠ 0 := by intro e; unfold InRange at hb; rw [e] at hb; omega
    have a6 := h6 hn0 hs0
    unfold Apart at a6
    dsimp only at a6
    rw [inRange_iff b0, hq] at hb
    omega
  · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega), hq]
    omega

/-- **At `fold(m)`'s call**: the registry, the frame, `Dty`, the layout and `m`'s block as at 196. -/
theorem pre6 (hpre : Pre K m) {k : Nat} {st : MachineState} (hA : A196 k K m st) {d' : MachineData}
    (hk' : Kept st.data.dmem d'.dmem) (hdf' : d'.df = st.data.df) (hwr : SameOutside st.data.dmem d'.dmem (WS6 m)) :
    CallFrameOut m (B m) (ws m) (InAny (blks m)) d' ∧ SameOutside m.dmem d'.dmem (Dty K m) ∧
      Lay K m d'.dmem [blkR m.dmem (mOf m) 16, blkR st.data.dmem (msOf m) 16, blkR st.data.dmem (csOf m) 16,
        outB m st.data.dmem (uOf m)] ∧ UT m d'.dmem [blkR m.dmem (mOf m) 16] := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hL := hA.h2.lay
  have hWn := hpre.rd.stk.wNw
  unfold NoWrap at hWn
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have huN := (hpre.rd.hMap (uOf m) (by simp [hdrs])).2
  unfold NoWrap at huN
  have h24 : (24 : Nat) ≠ 0 := by decide
  have hW0 : stack + K + 8 ≠ 0 := by omega
  have a35 := lap hL 3 5 (by decide) (by simp) rfl rfl h24 hW0
  unfold Apart at a35
  dsimp only at a35
  have hlive : live d'.dmem = live st.data.dmem := AllocModel.live_congr fun i hi => hwr _ fun hx => by
    have a36 := lap hL 3 6 (by decide) (by simp) rfl rfl h24 (by omega)
    have a56 := lap hL 5 6 (by decide) (by simp) rfl rfl hW0 (by omega)
    unfold Apart at a36 a56
    dsimp only at a36 a56
    have hq : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := toNat_add_ofNat _ _ (by omega)
    unfold WS6 at hx
    rw [hq] at hx
    omega
  have hm2 : 2 ≤ lenAt m.dmem (mOf m) := by have := hpre.rd.len; have := hpre.u2; omega
  have hM := blk_eq hpre (v := mOf m) (by simp [hdrs]) hm2
  have hMm := hL.map (blkR m.dmem (mOf m) 16) (by simp)
  rw [hM] at hMm
  dsimp only at hMm
  refine ⟨⟨hA.h2.cf.words.keep hwr fun p hp j hj hx => ?_, hdf'.trans hA.h2.cf.df,
    fun q h1 h2 => hk' q (hA.h2.cf.kept q h1 h2)⟩, (hA.h2.dty.trans hwr).mono fun q hq => ?_,
    hL.keep hk' fun q => congrFun hlive q, fun r hr' i hi => ?_⟩
  · have ho : 32 ≤ p.1 ∧ p.1 ≤ 152 := by
      simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    have ha : (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j).toNat = (B m).toNat + p.1 + j := by
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
    unfold WS6 at hx
    rw [ha] at hx
    omega
  · rcases hq with hq | hq
    · exact hq
    unfold WS6 at hq
    rcases hq with hq | hq
    · refine .inr (.inr (.inr (.inr (.inl ?_))))
      rw [inRange_iff (by omega)]
      omega
    · exact .inr (.inl ⟨(uOf m, 24), by simp [hdrs], by rw [inRange_iff huN]; omega⟩)
  · rw [List.mem_singleton] at hr'
    subst hr'
    refine (hwr _ ?_).trans (hA.ut _ (by simp) i hi)
    rw [hM] at hi ⊢
    dsimp only at hi ⊢
    have a57 := lap hL 5 7 (by decide) (by simp) rfl rfl hW0 (by rw [hM]; dsimp only; omega)
    have a37 := lap hL 3 7 (by decide) (by simp) rfl rfl h24 (by rw [hM]; dsimp only; omega)
    rw [hM] at a57 a37
    unfold Apart at a57 a37
    dsimp only at a57 a37
    have hMn := hMm.2
    unfold NoWrap at hMn
    have hq : (ptrAt m.dmem (mOf m) + BitVec.ofNat 64 i).toNat = (ptrAt m.dmem (mOf m)).toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    unfold WS6
    rw [hq]
    omega

end

end

end X86.Pilot.DRd.F2

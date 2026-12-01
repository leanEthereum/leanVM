module

public import X86.Pilot.DRdS173c

/-!
# `round`: back from `fold(u)` (at 191), the cut's facts

`post`: from the walk's writes at 173 (the length word one more, the slot the challenge) and `fold`'s kept bytes, the
messages and the challenge pushed, the state, the frame's challenge word, the entry ranges, the two blocks as at 173.
-/

namespace X86.Pilot.DRd.F2

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)

@[expose] public section

section
variable [XHostV] [AllocModel] {K : Nat} {m : MachineData}

/-- **What 173 to 191 leaves.** -/
theorem post (hpre : Pre K m) {k : Nat} {st : MachineState} (hA : A173 k K m st) {d' d2 : DataMem}
    (hk' : Kept st.data.dmem d') (hwr : SameOutside st.data.dmem d' (WS m st.data.dmem))
    (hlen' : word d' (csOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenAt st.data.dmem (csOf m) + 1))
    (hs0 : word d' (ptrAt st.data.dmem (csOf m) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (csOf m))) =
      ADModel.lo (smp m).2)
    (hs8 : word d' (ptrAt st.data.dmem (csOf m) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (csOf m) + 8)) =
      ADModel.hi (smp m).2)
    {ps : List (BitVec 64 × Nat)} (hlay2 : Lay K m d2 ps) (hms : blkR st.data.dmem (msOf m) 16 ∈ ps)
    (hcs : blkR st.data.dmem (csOf m) 16 ∈ ps)
    (hkb : ∀ q, (d'.get? q).isSome → ¬InRange base size q → ¬InRange (B m + BitVec.ofNat 64 80) 24 q →
      ¬((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 16) → d2.get? q = d'.get? q) (hk2 : Kept d' d2) :
    MsDone m d2 ∧ CsDone m d2 ∧ UT m d2 [(uOf m, 24), (mOf m, 24), blkR m.dmem (uOf m) 16, blkR m.dmem (mOf m) 16] ∧
      fsOf d2 (selfOf m) = (smp m).1 ∧ word d2 (selfOf m) = 0 ∧
      word d2 (B m + BitVec.ofNat 64 24) = ADModel.hi (smp m).2 ∧
      blkR d2 (msOf m) 16 = blkR st.data.dmem (msOf m) 16 ∧ blkR d2 (csOf m) 16 = blkR st.data.dmem (csOf m) 16 := by
  obtain ⟨hr, hcn, hcb, hcm, a25, a5c, a2c, abase⟩ := nums hA
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  have hL := hA.h2.lay
  have hWn := hpre.rd.stk.wNw
  unfold NoWrap at hWn
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at b0
  have hcsN := (hpre.rd.hMap (csOf m) (by simp [hdrs])).2
  unfold NoWrap at hcsN
  unfold Apart at a25 a5c a2c
  have hWm := hL.fx (W K m, stack + K + 8) (by simp [Fx])
  have hcH := hL.fx (csOf m, 24) (by simp [Fx])
  dsimp only at hWm hcH
  have hk02 := hk'.trans hk2
  -- A byte the walk does not write and `fold` keeps.
  have kqf : ∀ q, (st.data.dmem.get? q).isSome → ¬InRange base size q →
      ¬((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 16) → ¬InRange (B m + BitVec.ofNat 64 80) 24 q →
      ¬WS m st.data.dmem q → d2.get? q = st.data.dmem.get? q := fun q h1 h2 h3 h4 h5 =>
    (hkb q (by rw [hwr q h5]; exact h1) h2 h4 h3).trans (hwr q h5)
  have kqc : ∀ q, (st.data.dmem.get? q).isSome → ¬InRange base size q →
      ¬((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 16) → ¬InRange (B m + BitVec.ofNat 64 80) 24 q →
      ¬InRange (csOf m) 24 q → ¬InRange (ptrAt st.data.dmem (csOf m)) (capAt st.data.dmem (csOf m) * 16) q →
      d2.get? q = st.data.dmem.get? q := fun q h1 h2 h3 h4 h5 h6 => kqf q h1 h2 h3 h4 fun hx => by
    unfold WS slotN at hx
    rcases hx with hx | hx | hx
    · exact h3 ⟨by omega, hx.2⟩
    · exact h5 (by rw [inRange_iff hcsN]; omega)
    · exact h6 (by rw [inRange_iff hcn]; omega)
  obtain ⟨kS, kMs, kMB, hut⟩ := post_ranges hpre hA kqc
  have hO : (B m + BitVec.ofNat 64 80).toNat = (B m).toNat + 80 := toNat_add_ofNat _ _ (by omega)
  -- The frame's challenge word.
  have hcw : word d2 (B m + BitVec.ofNat 64 24) = word st.data.dmem (B m + BitVec.ofNat 64 24) :=
    word_congr fun i hi => by
      have hq : (B m + BitVec.ofNat 64 24 + BitVec.ofNat 64 i).toNat = (B m).toNat + 24 + i := by
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      refine kqf _ (inRange_get hWm.1 (by rw [inRange_iff hWn, hq]; omega)) (fun hb => ?_) (by rw [hq]; omega)
        (by rw [inRange_iff (by rw [hO]; omega), hO, hq]; omega) (by unfold WS slotN; rw [hq]; omega)
      have hs0 : size ≠ 0 := by intro e; unfold InRange at hb; rw [e] at hb; omega
      have := (abase hs0).2.2
      unfold Apart at this
      rw [inRange_iff b0, hq] at hb
      omega
  -- The messages.
  have hmsK := vec_keep hA.ms.1 kMs (fun i hi => kMB i (by rw [blk_snd _ _ (by omega)]; exact hi))
    (fun h0 => by
      have e := blk_snd st.data.dmem (msOf m) h0
      have l2 := hlay2.lv _ hms (by rw [e]; omega)
      have l1 := hL.lv (blkR st.data.dmem (msOf m) 16) (by simp) (by rw [e]; omega)
      exact l2.trans l1.symm) hk02
  -- `challenges`' header words 0 to 16.
  have hcB : ∀ i < 16, d2.get? (csOf m + BitVec.ofNat 64 i) = st.data.dmem.get? (csOf m + BitVec.ofNat 64 i) :=
    fun i hi => by
      have hq : (csOf m + BitVec.ofNat 64 i).toNat = (csOf m).toNat + i := toNat_add_ofNat _ _ (by omega)
      refine kqf _ (hcH.1 i (by omega)) (fun hb => ?_) (by rw [hq]; omega)
        (by rw [inRange_iff (by rw [hO]; omega), hO, hq]; omega) (by unfold WS slotN; rw [hq]; omega)
      have hs0 : size ≠ 0 := by intro e; unfold InRange at hb; rw [e] at hb; omega
      have := (abase hs0).1
      unfold Apart at this
      rw [inRange_iff b0, hq] at hb
      omega
  have hw0 : word d2 (csOf m) = word st.data.dmem (csOf m) := word_congr fun i hi => hcB i (by omega)
  have hp0 : ptrAt d2 (csOf m) = ptrAt st.data.dmem (csOf m) := word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcB _ (by omega)
  -- A byte of `challenges`' block, from the walk's state.
  have kcb : ∀ o < capAt st.data.dmem (csOf m) * 16,
      d2.get? (ptrAt st.data.dmem (csOf m) + BitVec.ofNat 64 o) = d'.get? (ptrAt st.data.dmem (csOf m) +
        BitVec.ofNat 64 o) := fun o ho => by
    have hq : (ptrAt st.data.dmem (csOf m) + BitVec.ofNat 64 o).toNat = (ptrAt st.data.dmem (csOf m)).toNat + o :=
      toNat_add_ofNat _ _ (by omega)
    refine hkb _ (hk' _ (hcm o ho)) (fun hb => ?_) (by rw [inRange_iff (by rw [hO]; omega), hO, hq]; omega)
      (by rw [hq]; omega)
    have hs0 : size ≠ 0 := by intro e; unfold InRange at hb; rw [e] at hb; omega
    have := (abase hs0).2.1
    unfold Apart at this
    rw [inRange_iff b0, hq] at hb
    omega
  have hl2 : lenAt d2 (csOf m) = lenAt st.data.dmem (csOf m) + 1 := by
    have : word d2 (csOf m + BitVec.ofNat 64 16) = word d' (csOf m + BitVec.ofNat 64 16) :=
      word_congr fun i hi => by
        have hq : (csOf m + BitVec.ofNat 64 16 + BitVec.ofNat 64 i).toNat = (csOf m).toNat + 16 + i := by
          rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
        refine hkb _ (hk' _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hcH.1 _ (by omega))) (fun hb => ?_)
          (by rw [inRange_iff (by rw [hO]; omega), hO, hq]; omega) (by rw [hq]; omega)
        have hs0 : size ≠ 0 := by intro e; unfold InRange at hb; rw [e] at hb; omega
        have := (abase hs0).1
        unfold Apart at this
        rw [inRange_iff b0, hq] at hb
        omega
    have hco := hA.cs.vec.capOk
    unfold lenAt
    rw [this, hlen', BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hcap : capAt d2 (csOf m) = capAt st.data.dmem (csOf m) := by unfold capAt; rw [hw0]
  have hvc : VecAt d2 (csOf m) 16 := by
    refine ⟨by rw [hl2, hcap]; exact hr, by rw [hcap]; exact hA.cs.vec.capOk, fun h0 => ?_⟩
    rw [hcap] at h0 ⊢
    rw [hp0]
    obtain ⟨o1, -, o3, o4, o5, o6⟩ := hA.cs.vec.own h0
    have l2 := hlay2.lv _ hcs (by rw [hcb]; show capAt st.data.dmem (csOf m) * 16 ≠ 0; omega)
    rw [hcb] at l2
    exact ⟨o1, l2, o3.of_kept hk02, o4, o5, o6⟩
  have hold : elV d2 (ptrAt st.data.dmem (csOf m)) (lenAt st.data.dmem (csOf m)) =
      elV st.data.dmem (ptrAt st.data.dmem (csOf m)) (lenAt st.data.dmem (csOf m)) := elV_keep fun i hi => by
    have hq : (ptrAt st.data.dmem (csOf m) + BitVec.ofNat 64 i).toNat = (ptrAt st.data.dmem (csOf m)).toNat + i :=
      toNat_add_ofNat _ _ (by omega)
    refine (kcb i (by omega)).trans (hwr _ ?_)
    unfold WS slotN
    rw [hq]
    omega
  have hslot : word128 d2 (ptrAt st.data.dmem (csOf m) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (csOf m))) =
      (smp m).2 := by
    rw [word128_pair, w8]
    have e0 : word d2 (ptrAt st.data.dmem (csOf m) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (csOf m))) =
        ADModel.lo (smp m).2 := (word_congr fun i hi => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact kcb _ (by omega)).trans hs0
    have e8 : word d2 (ptrAt st.data.dmem (csOf m) + BitVec.ofNat 64 (16 * lenAt st.data.dmem (csOf m) + 8)) =
        ADModel.hi (smp m).2 := (word_congr fun i hi => by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact kcb _ (by omega)).trans hs8
    rw [e0, e8, pair_hl]
  refine ⟨⟨hmsK.1, hmsK.2.trans hA.ms.2⟩, ⟨hvc, ?_⟩, hut, (fsOf_congr kS).trans hA.h2.fs,
    g0_congr kS hA.h2.g0, hcw.trans hA.h2.cw,
    blkR_keep kMs, by unfold blkR blkAt capAt; rw [hw0, hp0]⟩
  unfold vecV
  rw [hp0, hl2, elV_snoc, hold, hslot, hA.cs.els]
  rfl

end

end

end X86.Pilot.DRd.F2

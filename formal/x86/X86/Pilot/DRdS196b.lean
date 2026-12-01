module

public import X86.Pilot.DRdS196a

/-!
# `round`: back from `fold(m)` (at 209), what 196 kept

`post6`: through the walk from 196 (`u`'s header from the frame's 80) and `fold(m)`, the messages, the challenges,
the state, the frame's challenge word and `m`'s entry ranges kept; `u` the folded table in its new block.
-/

namespace X86.Pilot.DRd.F2

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.SampleVecModel
open X86.Pilot.ADCallees.RoundAD (selfOf msOf csOf uOf mOf hdrs blks msg smp)

@[expose] public section

section
variable [XHostV] [AllocModel] {K : Nat} {m : MachineData}

/-- The entry's ranges through the walk from 196 and `fold`, given the bytes they keep. -/
theorem post6_ranges (hpre : Pre K m) {k : Nat} {st : MachineState} (hA : A196 k K m st) {d2 : DataMem}
    (kq : ∀ q, (st.data.dmem.get? q).isSome → ¬InRange base size q →
      ¬((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 16) → ¬InRange (B m + BitVec.ofNat 64 80) 24 q →
      ¬InRange (uOf m) 24 q → d2.get? q = st.data.dmem.get? q) :
    (∀ i < 232, d2.get? (selfOf m + BitVec.ofNat 64 i) = st.data.dmem.get? (selfOf m + BitVec.ofNat 64 i)) ∧
    (∀ i < 24, d2.get? (msOf m + BitVec.ofNat 64 i) = st.data.dmem.get? (msOf m + BitVec.ofNat 64 i)) ∧
    (∀ i < 24, d2.get? (csOf m + BitVec.ofNat 64 i) = st.data.dmem.get? (csOf m + BitVec.ofNat 64 i)) ∧
    (∀ i < (blkR st.data.dmem (msOf m) 16).2, d2.get? ((blkR st.data.dmem (msOf m) 16).1 + BitVec.ofNat 64 i) =
      st.data.dmem.get? ((blkR st.data.dmem (msOf m) 16).1 + BitVec.ofNat 64 i)) ∧
    (∀ i < (blkR st.data.dmem (csOf m) 16).2, d2.get? ((blkR st.data.dmem (csOf m) 16).1 + BitVec.ofNat 64 i) =
      st.data.dmem.get? ((blkR st.data.dmem (csOf m) 16).1 + BitVec.ofNat 64 i)) ∧
    (∀ i < (outB m st.data.dmem (uOf m)).2, d2.get? ((outB m st.data.dmem (uOf m)).1 + BitVec.ofNat 64 i) =
      st.data.dmem.get? ((outB m st.data.dmem (uOf m)).1 + BitVec.ofNat 64 i)) ∧
    UT m d2 [(mOf m, 24), blkR m.dmem (mOf m) 16] := by
  have hL := hA.h2.lay
  have k3 : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → Mapped st.data.dmem a n →
      SepR (a, n) (W K m, stack + K + 8) → SepR (a, n) (base, size) → SepR (a, n) (uOf m, 24) →
      ∀ i < n, d2.get? (a + BitVec.ofNat 64 i) = st.data.dmem.get? (a + BitVec.ofNat 64 i) :=
    fun hn hm h5 h6 h3 => kr6 hpre kq hn hm h5 h6 h3
  have fx : ∀ r ∈ Fx K m, Mapped st.data.dmem r.1 r.2 ∧ NoWrap r.1 r.2 := hL.fx
  have hM := hL.map (blkR m.dmem (mOf m) 16) (by simp)
  have hMS := hL.map (blkR st.data.dmem (msOf m) 16) (by simp)
  have hCS := hL.map (blkR st.data.dmem (csOf m) 16) (by simp)
  have hOU := hL.map (outB m st.data.dmem (uOf m)) (by simp)
  have hmm := fx (mOf m, 24) (by simp [Fx])
  refine ⟨k3 (fx (selfOf m, 232) (by simp [Fx])).2 (fx (selfOf m, 232) (by simp [Fx])).1
      (lap hL 0 5 (by decide) (by simp) rfl rfl) (lap hL 0 6 (by decide) (by simp) rfl rfl)
      (lap hL 0 3 (by decide) (by simp) rfl rfl),
    k3 (fx (msOf m, 24) (by simp [Fx])).2 (fx (msOf m, 24) (by simp [Fx])).1
      (lap hL 1 5 (by decide) (by simp) rfl rfl) (lap hL 1 6 (by decide) (by simp) rfl rfl)
      (lap hL 1 3 (by decide) (by simp) rfl rfl),
    k3 (fx (csOf m, 24) (by simp [Fx])).2 (fx (csOf m, 24) (by simp [Fx])).1
      (lap hL 2 5 (by decide) (by simp) rfl rfl) (lap hL 2 6 (by decide) (by simp) rfl rfl)
      (lap hL 2 3 (by decide) (by simp) rfl rfl),
    k3 hMS.2 hMS.1 (sepR_symm (lap hL 5 8 (by decide) (by simp) rfl rfl))
      (sepR_symm (lap hL 6 8 (by decide) (by simp) rfl rfl)) (sepR_symm (lap hL 3 8 (by decide) (by simp) rfl rfl)),
    k3 hCS.2 hCS.1 (sepR_symm (lap hL 5 9 (by decide) (by simp) rfl rfl))
      (sepR_symm (lap hL 6 9 (by decide) (by simp) rfl rfl)) (sepR_symm (lap hL 3 9 (by decide) (by simp) rfl rfl)),
    k3 hOU.2 hOU.1 (sepR_symm (lap hL 5 10 (by decide) (by simp) rfl rfl))
      (sepR_symm (lap hL 6 10 (by decide) (by simp) rfl rfl)) (sepR_symm (lap hL 3 10 (by decide) (by simp) rfl rfl)),
    fun r hr' i hi => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
  rcases hr' with rfl | rfl
  · refine (k3 hmm.2 hmm.1 (lap hL 4 5 (by decide) (by simp) rfl rfl) (lap hL 4 6 (by decide) (by simp) rfl rfl)
      (sepR_symm (lap hL 3 4 (by decide) (by simp) rfl rfl)) i hi).trans (hA.ut _ (by simp) i hi)
  · refine (k3 hM.2 hM.1 (sepR_symm (lap hL 5 7 (by decide) (by simp) rfl rfl))
      (sepR_symm (lap hL 6 7 (by decide) (by simp) rfl rfl)) (sepR_symm (lap hL 3 7 (by decide) (by simp) rfl rfl))
      i hi).trans (hA.ut _ (by simp) i hi)

/-- **What 196 to 209 leaves.** -/
theorem post6 (hpre : Pre K m) {k : Nat} {st : MachineState} (hA : A196 k K m st) {d' d2 : DataMem}
    (hk' : Kept st.data.dmem d') (hwr : SameOutside st.data.dmem d' (WS6 m))
    (hu0 : word d' (uOf m) = word st.data.dmem (B m + BitVec.ofNat 64 80))
    (hu8 : word d' (uOf m + BitVec.ofNat 64 8) = word st.data.dmem (B m + BitVec.ofNat 64 88))
    (hu16 : word d' (uOf m + BitVec.ofNat 64 16) = word st.data.dmem (B m + BitVec.ofNat 64 96))
    {ps : List (BitVec 64 × Nat)} (hlay2 : Lay K m d2 ps) (hms : blkR st.data.dmem (msOf m) 16 ∈ ps)
    (hcs : blkR st.data.dmem (csOf m) 16 ∈ ps) (hou : outB m st.data.dmem (uOf m) ∈ ps)
    (hkb : ∀ q, (d'.get? q).isSome → ¬InRange base size q → ¬InRange (B m + BitVec.ofNat 64 80) 24 q →
      ¬((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 16) → d2.get? q = d'.get? q) (hk2 : Kept d' d2) :
    MsDone m d2 ∧ CsDone m d2 ∧ UT m d2 [(mOf m, 24), blkR m.dmem (mOf m) 16] ∧
      fsOf d2 (selfOf m) = (smp m).1 ∧ word d2 (selfOf m) = 0 ∧
      word d2 (B m + BitVec.ofNat 64 24) = ADModel.hi (smp m).2 ∧
      blkR d2 (msOf m) 16 = blkR st.data.dmem (msOf m) 16 ∧ blkR d2 (csOf m) 16 = blkR st.data.dmem (csOf m) 16 ∧
      blkR d2 (uOf m) 16 = outB m st.data.dmem (uOf m) ∧ FDone m d2 (uOf m) := by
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
  have hWm := hL.fx (W K m, stack + K + 8) (by simp [Fx])
  have huH := hL.fx (uOf m, 24) (by simp [Fx])
  dsimp only at hWm huH
  have hk02 := hk'.trans hk2
  have hO : (B m + BitVec.ofNat 64 80).toNat = (B m).toNat + 80 := toNat_add_ofNat _ _ (by omega)
  have kqf : ∀ q, (st.data.dmem.get? q).isSome → ¬InRange base size q →
      ¬((W K m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 16) → ¬InRange (B m + BitVec.ofNat 64 80) 24 q →
      ¬InRange (uOf m) 24 q → d2.get? q = st.data.dmem.get? q := fun q h1 h2 h3 h4 h5 => by
    have hw : ¬WS6 m q := fun hx => by
      unfold WS6 at hx
      rcases hx with hx | hx
      · exact h3 ⟨by omega, hx.2⟩
      · exact h5 (by rw [inRange_iff huN]; omega)
    exact (hkb q (by rw [hwr q hw]; exact h1) h2 h4 h3).trans (hwr q hw)
  obtain ⟨kS, kMs, kCs, kMB, kCB, kOU, hut⟩ := post6_ranges hpre hA kqf
  have hcw : word d2 (B m + BitVec.ofNat 64 24) = word st.data.dmem (B m + BitVec.ofNat 64 24) :=
    word_congr fun i hi => by
      have hq : (B m + BitVec.ofNat 64 24 + BitVec.ofNat 64 i).toNat = (B m).toNat + 24 + i := by
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      refine kqf _ (inRange_get hWm.1 (by rw [inRange_iff hWn, hq]; omega)) (fun hb => ?_) (by rw [hq]; omega)
        (by rw [inRange_iff (by rw [hO]; omega), hO, hq]; omega) (by rw [inRange_iff huN, hq]; omega)
      have hs0 : size ≠ 0 := by intro e; unfold InRange at hb; rw [e] at hb; omega
      have := lap hL 5 6 (by decide) (by simp) rfl rfl hW0 hs0
      unfold Apart at this
      dsimp only at this
      rw [inRange_iff b0, hq] at hb
      omega
  have hlv : ∀ v r, r ∈ [blkR m.dmem (mOf m) 16, blkR st.data.dmem (msOf m) 16, blkR st.data.dmem (csOf m) 16,
      outB m st.data.dmem (uOf m)] → r ∈ ps → r.1 = ptrAt st.data.dmem v → r.2 = capAt st.data.dmem v * 16 →
      capAt st.data.dmem v ≠ 0 → live d2 (ptrAt st.data.dmem v) = live st.data.dmem (ptrAt st.data.dmem v) :=
    fun v r h1 h2 e1 e2 h0 => by
      rw [← e1]
      exact (hlay2.lv r h2 (by rw [e2]; omega)).trans (hL.lv r h1 (by rw [e2]; omega)).symm
  have hmsK := vec_keep hA.ms.1 kMs (fun i hi => kMB i (by rw [blk_snd _ _ (by omega)]; exact hi))
    (fun h0 => hlv (msOf m) _ (by simp) hms rfl (blk_snd _ _ h0) h0) hk02
  have hcsK := vec_keep hA.cs.1 kCs (fun i hi => kCB i (by rw [blk_snd _ _ (by omega)]; exact hi))
    (fun h0 => hlv (csOf m) _ (by simp) hcs rfl (blk_snd _ _ h0) h0) hk02
  -- `u`'s new header.
  have kU : ∀ o, o + 8 ≤ 24 → word d2 (uOf m + BitVec.ofNat 64 o) = word d' (uOf m + BitVec.ofNat 64 o) :=
    fun o ho => word_congr fun i hi => by
      have hq : (uOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = (uOf m).toNat + o + i := by
        rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
      refine hkb _ (hk' _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact huH.1 _ (by omega))) (fun hb => ?_)
        (by rw [inRange_iff (by rw [hO]; omega), hO, hq]; omega) (by rw [hq]; omega)
      have hs0 : size ≠ 0 := by intro e; unfold InRange at hb; rw [e] at hb; omega
      have := lap hL 3 6 (by decide) (by simp) rfl rfl h24 hs0
      unfold Apart at this
      dsimp only at this
      rw [inRange_iff b0, hq] at hb
      omega
  have hu0' : word d2 (uOf m) = BitVec.ofNat 64 (lenAt m.dmem (uOf m) / 2) := by
    have := kU 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this, hu0]
    exact hA.out.1
  have hu8' : ptrAt d2 (uOf m) = word st.data.dmem (B m + BitVec.ofNat 64 88) := (kU 8 (by decide)).trans hu8
  have hu16' : word d2 (uOf m + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenAt m.dmem (uOf m) / 2) :=
    (kU 16 (by decide)).trans (hu16.trans hA.out.2.1)
  have hVu := hpre.rd.vec (uOf m) (by simp [hdrs])
  have hle := hVu.le
  have hco := hVu.capOk
  have hn2 := hpre.u2
  have hcap : capAt d2 (uOf m) = lenAt m.dmem (uOf m) / 2 := by
    unfold capAt; rw [hu0', BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hlen : lenAt d2 (uOf m) = lenAt m.dmem (uOf m) / 2 := by
    unfold lenAt; rw [hu16', BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hbu : blkR d2 (uOf m) 16 = outB m st.data.dmem (uOf m) := by
    unfold blkR blkAt
    rw [hcap, hu8', ite_eq_right (show ¬lenAt m.dmem (uOf m) / 2 = 0 by omega)]
    rfl
  have hOU := hL.map (outB m st.data.dmem (uOf m)) (by simp)
  have hvu : VecAt d2 (uOf m) 16 := by
    refine ⟨by rw [hlen, hcap]; exact Nat.le_refl _, by rw [hcap]; omega, fun _ => ?_⟩
    rw [hcap, hu8']
    have l2 := hlay2.lv _ hou (by show lenAt m.dmem (uOf m) / 2 * 16 ≠ 0; omega)
    have a310 := lap hL 3 10 (by decide) (by simp) rfl rfl h24 (by show lenAt m.dmem (uOf m) / 2 * 16 ≠ 0; omega)
    exact ⟨hA.out.2.2.1, l2, hOU.1.of_kept hk02, hOU.2, hA.out.2.2.2.2, a310.symm⟩
  refine ⟨⟨hmsK.1, hmsK.2.trans hA.ms.2⟩, ⟨hcsK.1, hcsK.2.trans hA.cs.2⟩, hut,
    (fsOf_congr kS).trans hA.h2.fs, g0_congr kS hA.h2.g0,
    hcw.trans hA.h2.cw, blkR_keep kMs, blkR_keep kCs, hbu, hvu, ?_⟩
  show elV d2 (ptrAt d2 (uOf m)) (lenAt d2 (uOf m)) = _
  rw [hu8', hlen]
  exact (elV_keep fun i hi => kOU i (by show i < lenAt m.dmem (uOf m) / 2 * 16; omega)).trans hA.out.2.2.2.1

end

end

end X86.Pilot.DRd.F2

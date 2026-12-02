module

public import X86.Auto.ADS458Heap

/-!
# `aggregate_deferred_claims`, step `c458`: what `round` leaves alone

`sums` and the low weights: their headers and elements are outside every range `round` may write.
-/

namespace X86.Auto.ADS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs
  X86.Pilot.ADCuts X86.Pilot.SampleVecModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg X86.Auto.Split
open X86.Sym
open X86.Pilot.ADKit (wsep wr_nw geo win_map win_part ro_win)
open X86.Pilot.ADHigh (sep_split sep_symm img_win img_new blk_nw sep4 off_eq apart_newb)
open X86.Pilot.ADGrind (heap_fix fixL fix_map blk_map elem_ok vecV_keep)

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc : Nat} {m : MachineData}

/-- **What `round` may write**, as numbers: the state, a header, the window below the frame (`R - 792 + o`), an old
block, the registry, bytes not data memory. -/
theorem dty_cases (hpre : Pre K Kc m) {d : MachineData} (hsp : rspOf d = rspOf m - 800#64)
    (eS : RoundAD.selfOf d = fa m 512) (eH : RoundAD.hdrs d = hdS m) {q : BitVec 64}
    (h : X86.Pilot.ADRound.Dty Kc d q) :
    ((rspOf m).toNat - 792 + 512 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 792 + 744) ∨
    (∃ o, (o = 184 ∨ o = 72 ∨ o = 144 ∨ o = 96) ∧
      (rspOf m).toNat - 792 + o ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 792 + o + 24) ∨
    InAny ((hdS m).map (blkR d.dmem · 16)) q ∨ InRange base size q ∨
      ((rspOf m).toNat - 800 - (stack + Kc) ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 800) ∨
      d.dmem.get? q = none := by
  obtain ⟨h1, h2, h3, hw, -⟩ := geo hpre
  have hW : (MallocKit.W Kc d).toNat = (rspOf m).toNat - 800 - (stack + Kc) := by
    unfold MallocKit.W
    have e8 := rsp800 hpre
    rw [hsp, toNat_below (by rw [e8]; omega_only [h1, h2, h3]), e8]
  have e8 := rsp800 hpre
  rcases h with h | ⟨r, hr', hin⟩ | h | h | h | h
  · rw [eS] at h
    have := fa_nat hpre (o := 512) (by decide)
    rw [inRange_iff (by omega_only [this, h1, h3]), this] at h
    exact .inl ⟨by omega_only [h], by omega_only [h]⟩
  · rw [eH] at hr'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr'
    have hin' : InRange v 24 q := hin
    simp only [hdS, List.mem_cons, List.not_mem_nil, or_false] at hv
    have e : ∀ o, o + 24 ≤ 744 → InRange (fa m o) 24 q → (rspOf m).toNat - 792 + o ≤ q.toNat ∧
        q.toNat < (rspOf m).toNat - 792 + o + 24 := fun o ho hq => by
      have := fa_nat hpre (o := o) (by omega)
      rw [inRange_iff (by omega_only [this, h1, h3, ho]), this] at hq
      exact hq
    rcases hv with hv | hv | hv | hv <;> rw [hv] at hin'
    · exact .inr (.inl ⟨184, .inl rfl, e 184 (by decide) hin'⟩)
    · exact .inr (.inl ⟨72, .inr (.inl rfl), e 72 (by decide) hin'⟩)
    · exact .inr (.inl ⟨144, .inr (.inr (.inl rfl)), e 144 (by decide) hin'⟩)
    · exact .inr (.inl ⟨96, .inr (.inr (.inr rfl)), e 96 (by decide) hin'⟩)
  · unfold RoundAD.blks at h; rw [eH] at h; exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · rw [inRange_iff (by omega_only [hW, h1, h2, h3])] at h
    exact .inr (.inr (.inr (.inr (.inl ⟨by omega_only [h, hW, h1, h2], by omega_only [h, hW, h1, h2]⟩))))
  · exact .inr (.inr (.inr (.inr (.inr h))))

omit [XHostV] in
/-- **The others' blocks miss the four vectors' blocks.** -/
theorem oth_out458 {d : DataMem} (hH : Heap K m d (hsHi m) []) :
    ∀ v ∈ othS m, ∀ i < (blkR d v 16).2,
      ¬InAny ((hdS m).map (blkR d · 16)) ((blkR d v 16).1 + BitVec.ofNat 64 i) := by
  have hsep0 := hH.sep
  simp only [hsHi, hsLo, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil] at hsep0
  unfold ADCallees.Sep at hsep0
  have hP := (perm6 (blkR d (sv m) 16) (blkR d (fa m 184) 16) (blkR d (fa m 72) 16) (blkR d (fa m 120) 16)
    (blkR d (fa m 144) 16) (blkR d (fa m 96) 16)
    [(outOf m, 64), (W K m, stack + K + 8), (rspOf m + 8#64, 16), (sv m, 24), (base, size)]).pairwise_iff
    (fun {_ _} h => sep_symm h) |>.mp hsep0
  obtain ⟨-, -, hX⟩ := (List.pairwise_append (l₁ := (hdS m).map (blkR d · 16))
    (l₂ := [blkR d (sv m) 16, blkR d (fa m 120) 16, (outOf m, 64), (W K m, stack + K + 8),
      (rspOf m + 8#64, 16), (sv m, 24), (base, size)])).mp hP
  have hBn : ∀ b ∈ (hdS m).map (blkR d · 16), NoWrap b.1 b.2 := fun b hb => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact blk_nw (hH.vec v (hsHi_hdS hv))
  intro v hv i hi ⟨b, hb, hin⟩
  have hmO : blkR d v 16 ∈ [blkR d (sv m) 16, blkR d (fa m 120) 16,
      (outOf m, 64), (W K m, stack + K + 8), (rspOf m + 8#64, 16), (sv m, 24), (base, size)] := by
    simp only [othS, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp
  have hb0 : b.2 ≠ 0 := fun h0 => by unfold InRange at hin; omega
  exact not_inRange_of_apart (hX b hb _ hmO hb0 (by omega)).symm (blk_nw (hH.vec v (othS_sub hv))) (hBn b hb) hi hin

/-- **An old block's byte of the four vectors is apart from the window.** -/
theorem blk_win458 (hpre : Pre K Kc m) {d : DataMem} (hH : Heap K m d (hsHi m) []) {q : BitVec 64}
    (h : InAny ((hdS m).map (blkR d · 16)) q) : q.toNat < (W K m).toNat ∨ (rspOf m).toNat + 8 ≤ q.toNat := by
  obtain ⟨b, hb, hin⟩ := h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
  have hb0 : (blkR d v 16).2 ≠ 0 := fun h0 => by unfold InRange at hin; omega
  obtain ⟨h1, h2, h3, hw, -⟩ := geo hpre
  have aW := heap_fix hH (hsHi_hdS hv) (r := (W K m, stack + K + 8)) (by simp [fixL]) hb0
    (by show stack + K + 8 ≠ 0; omega)
  have hn := blk_nw (hH.vec v (hsHi_hdS hv))
  dsimp only at aW
  unfold Apart at aW
  unfold NoWrap at hn
  rw [inRange_iff hn] at hin
  omega

/-- **`sums` and the low weights through `round`**: their headers' words and their elements. -/
theorem oth_keep458 (hpre : Pre K Kc m) {d d' : MachineData} (hH : Heap K m d.dmem (hsHi m) [])
    (hko : KeptOut m.dmem d.dmem (InRange (sBlk m).1 (sBlk m).2)) (hsp : rspOf d = rspOf m - 800#64)
    (eS : RoundAD.selfOf d = fa m 512) (eH : RoundAD.hdrs d = hdS m)
    (hso : SameOutside d.dmem d'.dmem (X86.Pilot.ADRound.Dty Kc d)) :
    (∀ v ∈ othS m, ∀ o, o ≤ 16 →
      word d'.dmem (v + BitVec.ofNat 64 o) = word d.dmem (v + BitVec.ofNat 64 o)) ∧
      ∀ v ∈ othS m, vecV d'.dmem v = vecV d.dmem v := by
  obtain ⟨h1, h2, h3, hw, -⟩ := geo hpre
  have hvn := hpre.sNw
  unfold NoWrap at hvn
  have aSW : Apart (W K m) (stack + K + 8) (sv m) 24 := X86.Pilot.ADKit.Sep.ap hpre.wSep (i := 1) (j := 3)
    (by decide) (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
  unfold Apart at aSW
  have g := hpre.stk.wG
  unfold Apart at g
  have hsvb : (sv m, 24) ≠ (base, size) := fun he => by
    have h0 : size ≠ 0 := by have := hpre.szPos; omega
    have ab : Apart (sv m) 24 base size :=
      X86.Pilot.ADKit.Sep.ap hpre.wSep (i := 3) (j := 5) (by decide) (by simp [wrL]) (by simp [wrL]) h0
    simp only [Prod.mk.injEq] at he
    obtain ⟨e1, e2⟩ := he
    unfold Apart at ab
    rw [e1] at ab
    omega
  have hhd : ∀ v ∈ othS m, ∀ i < 24, ¬X86.Pilot.ADRound.Dty Kc d (v + BitVec.ofNat 64 i) := fun v hv i hi h => by
    have hc := dty_cases hpre hsp eS eH h
    simp only [othS, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · have e : (sv m + BitVec.ofNat 64 i).toNat = (sv m).toNat + i := toNat_add_ofNat _ _ (by omega)
      rcases hc with hc | ⟨o, ho, hc⟩ | ⟨b, hb, hin⟩ | hc | hc | hc
      · omega_only [hc, e, aSW, hw, h1, h2, h3, hi]
      · rcases ho with rfl | rfl | rfl | rfl <;> omega_only [hc, e, aSW, hw, h1, h2, h3, hi]
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
        have hb0 : (blkR d.dmem u 16).2 ≠ 0 := fun h0 => by unfold InRange at hin; omega
        have aS := heap_fix hH (hsHi_hdS hu) (r := (sv m, 24)) (by simp [fixL]) hb0 (by simp)
        exact not_inRange_of_apart aS.symm hpre.sNw (blk_nw (hH.vec u (hsHi_hdS hu))) hi hin
      · have ab : Apart (sv m) 24 base size :=
          X86.Pilot.ADKit.Sep.ap hpre.wSep (i := 3) (j := 5) (by decide) (by simp [wrL]) (by simp [wrL])
            (show size ≠ 0 by have := hpre.szPos; omega)
        have bn := AllocModel.base_nw
        unfold Apart at ab
        unfold NoWrap at bn
        rw [inRange_iff bn, e] at hc
        omega
      · omega_only [hc, e, aSW, hw, h1, h2, h3, hi]
      · have := fix_map hpre hko (sv m, 24) (by simp [fixL]) hsvb i hi
        rw [hc] at this
        exact absurd this (by decide)
    · have f120 := fa_nat hpre (o := 120) (by decide)
      have e : (fa m 120 + BitVec.ofNat 64 i).toNat = (fa m 120).toNat + i := toNat_add_ofNat _ _ (by omega)
      obtain ⟨fw1, fw2⟩ := fa_win hpre (o := 120) (n := 24) (by decide)
      rcases hc with hc | ⟨o, ho, hc⟩ | hc | hc | hc | hc
      · omega_only [hc, e, f120, hi]
      · rcases ho with rfl | rfl | rfl | rfl <;> omega_only [hc, e, f120, hi]
      · rcases blk_win458 hpre hH hc with h | h <;> omega_only [h, e, f120, hi, fw1, fw2, hw, h1]
      · have bn := AllocModel.base_nw
        unfold NoWrap at bn
        rw [inRange_iff bn] at hc
        omega_only [hc, e, f120, hi, g, fw1, fw2, hw, h1]
      · omega_only [hc, e, f120, hi, h1, h2]
      · have := (win_part hpre (win_map hpre hko) fw1 fw2).1 i hi
        rw [hc] at this
        exact absurd this (by decide)
  have hel : ∀ v ∈ othS m, ∀ i < 16 * lenAt d.dmem v,
      ¬X86.Pilot.ADRound.Dty Kc d (ptrAt d.dmem v + BitVec.ofNat 64 i) := fun v hv i hi h => by
    obtain ⟨hm1, nb, hout⟩ := elem_ok hpre hH (othS_sub hv) hi
    have hV := hH.vec v (othS_sub hv)
    have hle := hV.le
    have hc : capAt d.dmem v ≠ 0 := by omega
    have eb : blkR d.dmem v 16 = (ptrAt d.dmem v, capAt d.dmem v * 16) := by
      unfold blkR blkAt; rw [ite_eq_right hc]
    rcases dty_cases hpre hsp eS eH h with hc' | ⟨o, ho, hc'⟩ | hc' | hc' | hc' | hc'
    · omega_only [hc', hout, hw, h1, h2, h3]
    · rcases ho with rfl | rfl | rfl | rfl <;> omega_only [hc', hout, hw, h1, h2, h3]
    · have := oth_out458 hH v hv i (by rw [eb]; dsimp only; omega)
      rw [eb] at this
      exact this hc'
    · exact nb hc'
    · omega_only [hc', hout, hw, h1, h2, h3]
    · rw [hc'] at hm1; exact absurd hm1 (by decide)
  have hw2 : ∀ v ∈ othS m, ∀ o, o ≤ 16 →
      word d'.dmem (v + BitVec.ofNat 64 o) = word d.dmem (v + BitVec.ofNat 64 o) := fun v hv o ho =>
    hso.word fun i hi hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx; exact hhd v hv _ (by omega) hx
  exact ⟨hw2, fun v hv => vecV_keep hso (fun i hi hx => hhd v hv i hi hx) fun i hi hx => hel v hv i hi hx⟩

end

end

end X86.Auto.ADS

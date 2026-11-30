module

public import X86.Pilot.ADX7

/-!
# `aggregate_deferred_claims`'s exit: `Hints::push`'s precondition

`heap_perm`: the vectors reordered; `heap_z`: an empty extra block inserted; `heap_wr`: the vectors through writes that
miss their headers and the registry. `push_pre`: `Hints::push(hints at 184, name, entry at frame offset o)`'s
precondition, the entry's block and the hints' blocks extra blocks of `Heap`.
-/

namespace X86.Pilot.ADX

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh

@[expose] public section

section
variable [XHost] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHost] in
/-- **The vectors reordered.** -/
theorem heap_perm {d : DataMem} {hs hs' : List (BitVec 64)} {ex : List (BitVec 64 × Nat)} (hH : Heap K m d hs ex)
    (hp : hs.Perm hs') : Heap K m d hs' ex := by
  have hP : (hs.map (blkR d · 16) ++ ex).Perm (hs'.map (blkR d · 16) ++ ex) := (hp.map _).append_right ex
  refine ⟨fun v hv => hH.vec v (hp.mem_iff.mpr hv), ?_, fun r hr => hH.new r (hP.mem_iff.mpr hr), hH.exLive⟩
  have h0 := hH.sep
  unfold ADCallees.Sep at h0 ⊢
  exact ((hP.append_right _).pairwise_iff (fun {_ _} h => sep_symm h)).mp h0

omit [XHost] in
/-- **An empty extra block inserted.** -/
theorem heap_z {d : DataMem} {hs : List (BitVec 64)} {L L' : List (BitVec 64 × Nat)} (hH : Heap K m d hs (L ++ L'))
    {z : BitVec 64 × Nat} (hz : z.2 = 0) : Heap K m d hs (L ++ z :: L') := by
  refine ⟨hH.vec, ?_, fun r hr => ?_, fun r hr h0 => ?_⟩
  · have h0 := hH.sep
    have e1 : hs.map (blkR d · 16) ++ (L ++ L') ++ fixL K m = (hs.map (blkR d · 16) ++ L) ++ (L' ++ fixL K m) := by
      simp only [List.append_assoc]
    have e2 : hs.map (blkR d · 16) ++ (L ++ z :: L') ++ fixL K m =
        (hs.map (blkR d · 16) ++ L) ++ z :: (L' ++ fixL K m) := by
      simp only [List.append_assoc, List.cons_append]
    show ADCallees.Sep (hs.map (blkR d · 16) ++ (L ++ z :: L') ++ fixL K m)
    rw [e2]
    exact sep_insert (by rw [← e1]; exact h0) fun _ _ h => absurd hz h
  · simp only [List.mem_append, List.mem_cons] at hr
    rcases hr with hr | hr | rfl | hr
    · exact hH.new r (List.mem_append_left _ hr)
    · exact hH.new r (List.mem_append_right _ (List.mem_append_left _ hr))
    · intro i hi; rw [hz] at hi; omega
    · exact hH.new r (List.mem_append_right _ (List.mem_append_right _ hr))
  · simp only [List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · exact hH.exLive r (List.mem_append_left _ hr) h0
    · exact absurd hz h0
    · exact hH.exLive r (List.mem_append_right _ hr) h0

omit [XHost] in
/-- **The vectors through writes** that miss their headers and keep the registry. -/
theorem heap_wr {d d' : DataMem} {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)}
    (hH : Heap K m d hs ex) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hlive : ∀ q, live d' q = live d q)
    (hh : ∀ v ∈ hs, ∀ i < 24, ¬X (v + BitVec.ofNat 64 i)) (hk : Kept d d') : Heap K m d' hs ex := by
  have hw : ∀ v ∈ hs, ∀ o, o ≤ 16 → word d' (v + BitVec.ofNat 64 o) = word d (v + BitVec.ofNat 64 o) :=
    fun v hv o ho => hf.word fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hh v hv (o + i) (by omega)
  have hw0 : ∀ v ∈ hs, word d' v = word d v := fun v hv => by
    have := hw v hv 0 (by decide)
    rwa [BitVec.add_zero] at this
  have hblk : ∀ v ∈ hs, blkR d' v 16 = blkR d v 16 := fun v hv => by
    unfold blkR blkAt capAt ptrAt
    rw [hw0 v hv, hw v hv 8 (by decide)]
  have hmap : hs.map (blkR d' · 16) = hs.map (blkR d · 16) := List.map_congr_left hblk
  refine ⟨fun v hv => ?_, by rw [hmap]; exact hH.sep, by rw [hmap]; exact hH.new,
    fun r hr h0 => by rw [hlive]; exact hH.exLive r hr h0⟩
  exact (hH.vec v hv).keep (hw0 v hv) (hw v hv 8 (by decide)) (by unfold lenAt; rw [hw v hv 16 (by decide)]) hlive hk

/-- The headers' facts the exit's vectors keep. -/
def HdOk (m : MachineData) (hs : List (BitVec 64)) : Prop :=
  ∀ v ∈ hs, v = sv m ∨ ∃ o, v = fa m o ∧ 40 ≤ o ∧ o + 24 ≤ 1000

/-- **`Hints::push`'s precondition**: the hints at 184, the name a read-only range, the entry at frame offset `o`,
its block and the hints' blocks the first extra blocks. -/
theorem push_pre (hpre : Pre K Kc m) {d : MachineData} (hE : Env0 K m d) (hsp : rspOf d = R0 m)
    {hs : List (BitVec 64)} {Hs : List Strm} {C : List (BitVec 64 × Nat)} {o : Nat} (ho : 208 ≤ o) (ho' : o + 24 ≤ 1000)
    (hH : Heap K m d.dmem hs (blkR d.dmem (fa m o) 16 :: hBlksOf d.dmem (fa m 184) Hs ++ C))
    (hh : HintsAt d.dmem (fa m 184) Hs) (hev : VecAt d.dmem (fa m o) 16)
    {nm : BitVec 64} {L : Nat} (hnm : (nm, L) ∈ roL m)
    (hdi : reg d .rdi = fa m 184) (hsi : reg d .rsi = nm) (hdx : (reg d .rdx).toNat = L) (hcx : reg d .rcx = fa m o)
    (hfit : L < 2 ^ 32 ∧ Hs.length < 2 ^ 32 ∧ ∀ s ∈ Hs, s.2.length < 2 ^ 32) : HPush.Pre Kc Hs d := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  have hW : (MallocKit.W Kc d).toNat = (R0 m).toNat - (stack + Kc) := by
    unfold MallocKit.W; rw [hsp, toNat_below (by omega)]
  have g := hpre.stk.wG
  unfold Apart at g
  have e1 : (W K m).toNat ≤ (MallocKit.W Kc d).toNat := by omega_only [hW, hw4, hw, h1, h2, hr0, h4]
  have e2 : (MallocKit.W Kc d).toNat + (stack + Kc + 8) ≤ (rspOf m).toNat + 8 := by
    omega_only [hW, hr0, h1, h2, h3, h4]
  have hWp := win_part hpre hE.win e1 e2
  obtain ⟨f0, f1, f2⟩ := fa_win hpre (o := 184) (n := 24) (by decide)
  obtain ⟨o0, o1, o2⟩ := fa_win hpre (o := o) (n := 24) ho'
  have eH : HPush.hOf d = fa m 184 := hdi
  have eE : HPush.eOf d = fa m o := hcx
  have eN : HPush.nmOf d = nm := hsi
  have eL : HPush.nlOf d = L := hdx
  refine ⟨⟨by rw [hsp]; omega_only [hr0, h1, h2, h4], hWp.1, hWp.2,
    by unfold Apart; omega_only [hW, hw4, hw, h1, h2, h4, hr0, g], hE.df⟩, by rw [hsp]; exact hal, by rw [eH]; exact hh,
    ?_, by rw [eH]; exact win_part hpre hE.win f1 f2, by rw [eE]; exact win_part hpre hE.win o1 o2,
    by rw [eN, eL]; exact ⟨hE.map hpre hnm, ro_nw hpre hnm⟩, by rw [eE]; exact hev, by rw [eL]; exact hfit⟩
  rw [eH, eE, eN, eL]
  -- The frame's part and the callee's window inside the window; the others apart from it.
  have hBl : ADCallees.Sep (blkR d.dmem (fa m o) 16 :: hBlksOf d.dmem (fa m 184) Hs ++ [(base, size)]) := by
    have h := hH.sep
    unfold ADCallees.Sep at h ⊢
    refine h.sublist (List.Sublist.append ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _))
      (List.singleton_sublist.mpr (by simp)))
  have hmemB : ∀ b ∈ blkR d.dmem (fa m o) 16 :: hBlksOf d.dmem (fa m 184) Hs,
      b ∈ blkR d.dmem (fa m o) 16 :: hBlksOf d.dmem (fa m 184) Hs ++ C := fun b hb =>
    List.mem_append_left _ hb
  have hA : ADCallees.Sep ([(fa m 184, 24), (fa m o, 24), (MallocKit.W Kc d, stack + Kc + 8)] ++
      ((nm, L) :: (blkR d.dmem (fa m o) 16 :: hBlksOf d.dmem (fa m 184) Hs ++ [(base, size)]))) := by
    refine sep_split (w := W K m) (N := stack + K + 8) ?_ ?_ ?_ ?_
    · unfold ADCallees.Sep
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, List.pairwise_cons.mpr ⟨fun y hy => ?_,
        List.pairwise_singleton _ _⟩⟩ <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy <;> (try rcases hy with rfl | rfl) <;>
        (try subst hy) <;> intro _ _ <;> unfold Apart <;> dsimp only <;>
        omega_only [f0, o0, ho, ho', hW, hr0, h4, h1, h2]
    · unfold ADCallees.Sep at hBl ⊢
      refine List.pairwise_cons.mpr ⟨fun b hb hn0 hb0 => ?_, hBl⟩
      rcases List.mem_append.mp hb with hb | hb
      · have hN := hH.new b (List.mem_append_right _ (hmemB b hb))
        have hbn : NoWrap b.1 b.2 := by
          by_cases h0 : b.2 = 0
          · rw [h0]; unfold NoWrap; have := b.1.isLt; omega
          · rcases List.mem_cons.mp hb with rfl | hb
            · exact blk_nw hev
            · exact (STHLv.blks_live hh b hb h0).1
        refine (X86.Pilot.ADWt.nb_ro hpre (p := b.1) (n := b.2) (fun j hj => ?_) hbn hnm (Nat.le_refl _)
          (Nat.le_refl _) hb0
          hn0).symm
        by_cases hs : InRange (sBlk m).1 (sBlk m).2 (b.1 + BitVec.ofNat 64 j)
        · exact .inl ⟨sBlk m, List.mem_singleton_self _, hs⟩
        · exact .inr (hN j hj hs)
      · rw [List.mem_singleton] at hb
        subst hb
        exact hpre.roSep _ hnm (base, size) (by simp [wrL]) hn0 hb0
    · intro a ha
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl
      · dsimp only; omega
      · dsimp only; omega
      · exact ⟨e1, by dsimp only; omega_only [e2, hw, h1]⟩
    · intro b hb hb0
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ro_win hpre hnm hb0
      rcases List.mem_append.mp hb with hb | hb
      · exact ex_fix hH (hmemB b hb) (r := (W K m, stack + K + 8)) (by simp [fixL]) hb0
          (by show stack + K + 8 ≠ 0; omega)
      · rw [List.mem_singleton] at hb
        subst hb
        exact hpre.stk.wG.symm
  have hP : List.Perm ([(fa m 184, 24), (fa m o, 24), (MallocKit.W Kc d, stack + Kc + 8)] ++
      ((nm, L) :: (blkR d.dmem (fa m o) 16 :: hBlksOf d.dmem (fa m 184) Hs ++ [(base, size)])))
      ((fa m 184, 24) :: (fa m o, 24) :: (nm, L) :: blkR d.dmem (fa m o) 16 :: hBlksOf d.dmem (fa m 184) Hs ++
        [(MallocKit.W Kc d, stack + Kc + 8), (base, size)]) := by
    have := (List.perm_middle (l₁ := (nm, L) :: blkR d.dmem (fa m o) 16 :: hBlksOf d.dmem (fa m 184) Hs)
      (a := (MallocKit.W Kc d, stack + Kc + 8)) (l₂ := [(base, size)])).symm
    simp only [List.cons_append, List.nil_append] at this ⊢
    exact .cons _ (.cons _ this)
  unfold ADCallees.Sep at hA ⊢
  exact (hP.pairwise_iff (fun {_ _} h => sep_symm h)).mp hA

end

end

end X86.Pilot.ADX

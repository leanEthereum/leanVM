module

public import X86.Auto.ADS458RdPre

/-!
# `aggregate_deferred_claims`, step `c458`: the vectors' blocks after `round`

`round` replaces the blocks of the messages, challenges, rows and weights; `sums` and the low weights are left.
`Heap` for the new blocks, from `round`'s post.
-/

namespace X86.Auto.ADS

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs
  X86.Pilot.ADCuts X86.Pilot.SampleVecModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg X86.Auto.Split
open X86.Sym
open X86.Pilot.ADKit (wsep wr_nw geo win_map win_part ro_win)
open X86.Pilot.ADHigh (sep_split sep_symm img_win img_new blk_nw sep4 off_eq apart_newb)
open X86.Pilot.ADGrind (heap_fix fixL fix_map blk_map)

@[expose] public section

/-- The vectors `round` leaves. -/
def othS (m : MachineData) : List (BitVec 64) := [sv m, fa m 120]

theorem perm6 {α : Type} (a x1 x2 b x3 x4 : α) (F : List α) :
    List.Perm (a :: x1 :: x2 :: b :: x3 :: x4 :: F) (x1 :: x2 :: x3 :: x4 :: a :: b :: F) :=
  (List.perm_middle (l₁ := [a]) (a := x1) (l₂ := x2 :: b :: x3 :: x4 :: F)).trans
    (.cons x1 ((List.perm_middle (l₁ := [a]) (a := x2) (l₂ := b :: x3 :: x4 :: F)).trans
      (.cons x2 ((List.perm_middle (l₁ := [a, b]) (a := x3) (l₂ := x4 :: F)).trans
        (.cons x3 (List.perm_middle (l₁ := [a, b]) (a := x4) (l₂ := F)))))))

section
variable [XHostV] [AllocModel] {K Kc : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
theorem othS_sub {v : BitVec 64} (hv : v ∈ othS m) : v ∈ hsHi m := by
  simp only [othS, List.mem_cons, List.not_mem_nil, or_false] at hv
  simp only [hsHi, hsLo, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
  rcases hv with rfl | rfl <;> simp

/-- **The vectors' blocks after `round`.** -/
theorem heap_rd458 (hpre : Pre K Kc m) {d d' : DataMem} (hH : Heap K m d (hsHi m) [])
    (hko : KeptOut m.dmem d (InRange (sBlk m).1 (sBlk m).2))
    (hnv : ∀ v ∈ hdS m, VecAt d' v 16 ∧ ∀ i < (blkR d' v 16).2,
      InAny ((hdS m).map (blkR d · 16)) ((blkR d' v 16).1 + BitVec.ofNat 64 i) ∨
        d.get? ((blkR d' v 16).1 + BitVec.ofNat 64 i) = none)
    (hsN : ADCallees.Sep ((hdS m).map (blkR d' · 16) ++ [(base, size)]))
    (hw : ∀ v ∈ othS m, ∀ o, o ≤ 16 → word d' (v + BitVec.ofNat 64 o) = word d (v + BitVec.ofNat 64 o))
    (hlv : ∀ q, (d.get? q).isSome → ¬InAny ((hdS m).map (blkR d · 16)) q → live d' q = live d q)
    (hkp : KeptOut d d' (InAny ((hdS m).map (blkR d · 16)))) :
    Heap K m d' (hsHi m) [] ∧ ∀ v ∈ othS m, blkR d' v 16 = blkR d v 16 := by
  have hsep0 := hH.sep
  simp only [hsHi, hsLo, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil] at hsep0
  unfold ADCallees.Sep at hsep0
  have hP := (perm6 (blkR d (sv m) 16) (blkR d (fa m 184) 16) (blkR d (fa m 72) 16) (blkR d (fa m 120) 16)
    (blkR d (fa m 144) 16) (blkR d (fa m 96) 16)
    [(outOf m, 64), (W K m, stack + K + 8), (rspOf m + 8#64, 16), (sv m, 24), (base, size)]).pairwise_iff
    (fun {_ _} h => sep_symm h) |>.mp hsep0
  obtain ⟨-, hO, hX⟩ := (List.pairwise_append (l₁ := (hdS m).map (blkR d · 16))
    (l₂ := [blkR d (sv m) 16, blkR d (fa m 120) 16, (outOf m, 64), (W K m, stack + K + 8),
      (rspOf m + 8#64, 16), (sv m, 24), (base, size)])).mp hP
  have hBn : ∀ b ∈ (hdS m).map (blkR d · 16), NoWrap b.1 b.2 := fun b hb => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact blk_nw (hH.vec v (hsHi_hdS hv))
  have hmO : ∀ v ∈ othS m, blkR d v 16 ∈ [blkR d (sv m) 16, blkR d (fa m 120) 16,
      (outOf m, 64), (W K m, stack + K + 8), (rspOf m + 8#64, 16), (sv m, 24), (base, size)] := fun v hv => by
    simp only [othS, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> simp
  have hnot : ∀ v ∈ othS m, ∀ i < (blkR d v 16).2,
      ¬InAny ((hdS m).map (blkR d · 16)) ((blkR d v 16).1 + BitVec.ofNat 64 i) := fun v hv i hi ⟨b, hb, hin⟩ => by
    have hb0 : b.2 ≠ 0 := fun h0 => by unfold InRange at hin; omega
    exact not_inRange_of_apart (hX b hb _ (hmO v hv) hb0 (by omega)).symm
      (blk_nw (hH.vec v (othS_sub hv))) (hBn b hb) hi hin
  have hob : ∀ v ∈ othS m, blkR d' v 16 = blkR d v 16 := fun v hv => by
    have h0 : word d' v = word d v := by have := hw v hv 0 (by decide); rwa [BitVec.add_zero] at this
    unfold blkR blkAt capAt ptrAt
    rw [h0, hw v hv 8 (by decide)]
  have hov : ∀ v ∈ othS m, VecAt d' v 16 := fun v hv => by
    have hV := hH.vec v (othS_sub hv)
    have h0 : word d' v = word d v := by have := hw v hv 0 (by decide); rwa [BitVec.add_zero] at this
    have hc : capAt d' v = capAt d v := by unfold capAt; rw [h0]
    have hp : ptrAt d' v = ptrAt d v := hw v hv 8 (by decide)
    have hn : lenAt d' v = lenAt d v := by unfold lenAt; rw [hw v hv 16 (by decide)]
    refine ⟨by rw [hn, hc]; exact hV.le, by rw [hc]; exact hV.capOk, fun hc0 => ?_⟩
    rw [hc] at hc0 ⊢
    rw [hp]
    obtain ⟨a, b, c, e, f, g⟩ := hV.own hc0
    have eb : blkR d v 16 = (ptrAt d v, capAt d v * 16) := by unfold blkR blkAt; rw [ite_eq_right hc0]
    have hn' : ∀ i < capAt d v * 16, ¬InAny ((hdS m).map (blkR d · 16)) (ptrAt d v + BitVec.ofNat 64 i) :=
      fun i hi => by have := hnot v hv i (by rw [eb]; exact hi); rwa [eb] at this
    refine ⟨a, ?_, fun i hi => hkp _ (hn' i hi) (c i hi), e, f, g⟩
    rw [hlv _ (by have := c 0 (by omega); rwa [BitVec.add_zero] at this)
      (by have := hn' 0 (by omega); rwa [BitVec.add_zero] at this)]
    exact b
  refine ⟨⟨fun v hv => ?_, ?_, fun r hr => ?_, fun r hr => by simp at hr⟩, hob⟩
  · simp only [hsHi, hsLo, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hov _ (by simp [othS])
    · exact (hnv _ (by simp [hdS])).1
    · exact (hnv _ (by simp [hdS])).1
    · exact hov _ (by simp [othS])
    · exact (hnv _ (by simp [hdS])).1
    · exact (hnv _ (by simp [hdS])).1
  · simp only [hsHi, hsLo, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
      hob _ (show sv m ∈ othS m by simp [othS]), hob _ (show fa m 120 ∈ othS m by simp [othS])]
    unfold ADCallees.Sep
    refine ((perm6 _ _ _ _ _ _ _).pairwise_iff (fun {_ _} h => sep_symm h)).mpr (sep4 ?_ hO ?_)
    · exact List.Pairwise.sublist (List.sublist_append_left _ _) hsN
    · obtain ⟨-, -, hNB⟩ := List.pairwise_append.mp hsN
      intro x hx y hy hx0 hy0
      obtain ⟨v, hv, rfl⟩ : ∃ v ∈ hdS m, blkR d' v 16 = x := List.mem_map.mp hx
      by_cases hyb : y = (base, size)
      · subst hyb; exact hNB _ hx _ (List.mem_singleton_self _) hx0 hy0
      have hyn : NoWrap y.1 y.2 ∧ Mapped d y.1 y.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨blk_nw (hH.vec (sv m) (othS_sub (by simp [othS]))),
            (blk_map (hH.vec (sv m) (othS_sub (by simp [othS]))) hy0).1⟩
        · exact ⟨blk_nw (hH.vec (fa m 120) (othS_sub (by simp [othS]))),
            (blk_map (hH.vec (fa m 120) (othS_sub (by simp [othS]))) hy0).1⟩
        · exact ⟨hpre.oNw, fix_map hpre hko _ (by simp [fixL]) hyb⟩
        · exact ⟨hpre.stk.wNw, fix_map hpre hko _ (by simp [fixL]) hyb⟩
        · exact ⟨hpre.aNw, fix_map hpre hko _ (by simp [fixL]) hyb⟩
        · exact ⟨hpre.sNw, fix_map hpre hko _ (by simp [fixL]) hyb⟩
        · exact absurd rfl hyb
      exact apart_newb (hnv v hv).2 (blk_nw (hnv v hv).1) hyn.1 hyn.2 (fun b hb => hX b hb y hy) hBn hx0 hy0
  · have hO' : ∀ v ∈ othS m, NewBlk m.dmem (sBlk m).1 (sBlk m).2 (blkR d' v 16) := fun v ho => by
      rw [hob v ho]; exact hH.new _ (List.mem_append_left _ (List.mem_map_of_mem (othS_sub ho)))
    have hN' : ∀ v ∈ hdS m, NewBlk m.dmem (sBlk m).1 (sBlk m).2 (blkR d' v 16) := fun v hh i hi hn => by
      rcases (hnv v hh).2 i hi with ⟨b, hb, hin⟩ | h
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
        have hnew := hH.new _ (List.mem_append_left _ (List.mem_map_of_mem (hsHi_hdS hu)))
        have e := off_eq ((blkR d' v 16).1 + BitVec.ofNat 64 i) (blkR d u 16).1
        have := hnew _ hin (by rw [e]; exact hn)
        rwa [e] at this
      · cases hm : m.dmem.get? ((blkR d' v 16).1 + BitVec.ofNat 64 i) with
        | none => rfl
        | some b => have := hko _ hn (by rw [hm]; rfl); rw [h] at this; cases this
    simp only [List.append_nil] at hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    simp only [hsHi, hsLo, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hO' _ (by simp [othS])
    · exact hN' _ (by simp [hdS])
    · exact hN' _ (by simp [hdS])
    · exact hO' _ (by simp [othS])
    · exact hN' _ (by simp [hdS])
    · exact hN' _ (by simp [hdS])

end

end

end X86.Auto.ADS

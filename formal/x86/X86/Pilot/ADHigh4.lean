module

public import X86.Pilot.ADHigh3

/-!
# `aggregate_deferred_claims`'s high rounds: the vectors after `round` (`heap_rd`)

The four vectors `round` takes (`hdH`: the messages, the challenges, the rows, the weights) get blocks whose bytes
were in their old blocks or not data memory; the three others (`oth`: `sums`, the low weights, the low `eq` table)
keep theirs. `Heap` separates the old blocks from everything else, hence the new ones too.
-/

namespace X86.Pilot.ADHigh

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow

@[expose] public section

/-- The vectors a high round leaves. -/
def oth (m : MachineData) : List (BitVec 64) := [sv m, fa m 104, fa m 208]

theorem sep4 {a b c e : BitVec 64 × Nat} {O : List (BitVec 64 × Nat)} (h1 : ADCallees.Sep [a, b, c, e])
    (h2 : ADCallees.Sep O) (h3 : ∀ x ∈ [a, b, c, e], ∀ y ∈ O, x.2 ≠ 0 → y.2 ≠ 0 → Apart x.1 x.2 y.1 y.2) :
    ADCallees.Sep ([a, b, c, e] ++ O) :=
  List.pairwise_append.mpr ⟨h1, h2, h3⟩

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

omit [XHostV] in
theorem blk_nw {d : DataMem} {v : BitVec 64} (h : VecAt d v 16) : NoWrap (blkR d v 16).1 (blkR d v 16).2 := by
  by_cases h0 : (blkR d v 16).2 = 0
  · rw [h0]; unfold NoWrap; have := (blkR d v 16).1.isLt; omega
  · exact (blk_map h h0).2.1

omit [XHostV] [AllocModel] in
theorem oth_sub {m : MachineData} {v : BitVec 64} (hv : v ∈ oth m) : v ∈ hs5 m := by
  simp only [oth, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl <;> simp [hs5, hs3]


/-- **The high rounds' vectors after `round`.** -/
theorem heap_rd (hpre : Pre K Kc m) {d d' : DataMem} (hH : Heap K m d (hs5 m) [])
    (hko : KeptOut m.dmem d (InRange (sBlk m).1 (sBlk m).2))
    (hnv : ∀ v ∈ hdH m, VecAt d' v 16 ∧ ∀ i < (blkR d' v 16).2,
      InAny ((hdH m).map (blkR d · 16)) ((blkR d' v 16).1 + BitVec.ofNat 64 i) ∨
        d.get? ((blkR d' v 16).1 + BitVec.ofNat 64 i) = none)
    (hsN : ADCallees.Sep ((hdH m).map (blkR d' · 16) ++ [(base, size)]))
    (hw : ∀ v ∈ oth m, ∀ o, o ≤ 16 → word d' (v + BitVec.ofNat 64 o) = word d (v + BitVec.ofNat 64 o))
    (hlv : ∀ q, (d.get? q).isSome → ¬InAny ((hdH m).map (blkR d · 16)) q → live d' q = live d q)
    (hkp : KeptOut d d' (InAny ((hdH m).map (blkR d · 16)))) :
    Heap K m d' (hs5 m) [] ∧ ∀ v ∈ oth m, blkR d' v 16 = blkR d v 16 := by
  -- The old blocks: those `round` replaces apart from the others and the fixed ranges.
  have hsep0 := hH.sep
  simp only [hs5, hs3, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil] at hsep0
  unfold ADCallees.Sep at hsep0
  have hP := (perm7 (blkR d (sv m) 16) (blkR d (fa m 232) 16) (blkR d (fa m 56) 16) (blkR d (fa m 104) 16)
    (blkR d (fa m 128) 16) (blkR d (fa m 208) 16) (blkR d (fa m 80) 16)
    [(outOf m, 64), (W K m, stack + K + 8), (rspOf m + 8#64, 16), (sv m, 24), (base, size)]).pairwise_iff
    (fun {_ _} h => sep_symm h) |>.mp hsep0
  obtain ⟨-, hO, hX⟩ := (List.pairwise_append (l₁ := (hdH m).map (blkR d · 16))
    (l₂ := [blkR d (sv m) 16, blkR d (fa m 104) 16, blkR d (fa m 208) 16, (outOf m, 64), (W K m, stack + K + 8),
      (rspOf m + 8#64, 16), (sv m, 24), (base, size)])).mp hP
  have hBn : ∀ b ∈ (hdH m).map (blkR d · 16), NoWrap b.1 b.2 := fun b hb => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact blk_nw (hH.vec v (hdH_sub hv))
  have hmO : ∀ v ∈ oth m, blkR d v 16 ∈ [blkR d (sv m) 16, blkR d (fa m 104) 16, blkR d (fa m 208) 16,
      (outOf m, 64), (W K m, stack + K + 8), (rspOf m + 8#64, 16), (sv m, 24), (base, size)] := fun v hv => by
    simp only [oth, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> simp
  -- An old block of the others' byte is in no replaced block.
  have hnot : ∀ v ∈ oth m, ∀ i < (blkR d v 16).2,
      ¬InAny ((hdH m).map (blkR d · 16)) ((blkR d v 16).1 + BitVec.ofNat 64 i) := fun v hv i hi ⟨b, hb, hin⟩ => by
    have hb0 : b.2 ≠ 0 := fun h0 => by unfold InRange at hin; omega
    exact not_inRange_of_apart (hX b hb _ (hmO v hv) hb0 (by omega)).symm
      (blk_nw (hH.vec v (oth_sub hv))) (hBn b hb) hi hin
  have hob : ∀ v ∈ oth m, blkR d' v 16 = blkR d v 16 := fun v hv => by
    have h0 : word d' v = word d v := by have := hw v hv 0 (by decide); rwa [BitVec.add_zero] at this
    unfold blkR blkAt capAt ptrAt
    rw [h0, hw v hv 8 (by decide)]
  have hov : ∀ v ∈ oth m, VecAt d' v 16 := fun v hv => by
    have hV := hH.vec v (oth_sub hv)
    have h0 : word d' v = word d v := by have := hw v hv 0 (by decide); rwa [BitVec.add_zero] at this
    have hc : capAt d' v = capAt d v := by unfold capAt; rw [h0]
    have hp : ptrAt d' v = ptrAt d v := hw v hv 8 (by decide)
    have hn : lenAt d' v = lenAt d v := by unfold lenAt; rw [hw v hv 16 (by decide)]
    refine ⟨by rw [hn, hc]; exact hV.le, by rw [hc]; exact hV.capOk, fun hc0 => ?_⟩
    rw [hc] at hc0 ⊢
    rw [hp]
    obtain ⟨a, b, c, e, f, g⟩ := hV.own hc0
    have eb : blkR d v 16 = (ptrAt d v, capAt d v * 16) := by unfold blkR blkAt; rw [ite_eq_right hc0]
    have hn' : ∀ i < capAt d v * 16, ¬InAny ((hdH m).map (blkR d · 16)) (ptrAt d v + BitVec.ofNat 64 i) :=
      fun i hi => by have := hnot v hv i (by rw [eb]; exact hi); rwa [eb] at this
    refine ⟨a, ?_, fun i hi => hkp _ (hn' i hi) (c i hi), e, f, g⟩
    rw [hlv _ (by have := c 0 (by omega); rwa [BitVec.add_zero] at this)
      (by have := hn' 0 (by omega); rwa [BitVec.add_zero] at this)]
    exact b
  refine ⟨⟨fun v hv => ?_, ?_, fun r hr => ?_, fun r hr => by simp at hr⟩, hob⟩
  · simp only [hs5, hs3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hov _ (by simp [oth])
    · exact (hnv _ (by simp [hdH])).1
    · exact (hnv _ (by simp [hdH])).1
    · exact hov _ (by simp [oth])
    · exact (hnv _ (by simp [hdH])).1
    · exact hov _ (by simp [oth])
    · exact (hnv _ (by simp [hdH])).1
  · simp only [hs5, hs3, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil,
      hob _ (show sv m ∈ oth m by simp [oth]), hob _ (show fa m 104 ∈ oth m by simp [oth]),
      hob _ (show fa m 208 ∈ oth m by simp [oth])]
    unfold ADCallees.Sep
    refine ((perm7 _ _ _ _ _ _ _ _).pairwise_iff (fun {_ _} h => sep_symm h)).mpr (sep4 ?_ hO ?_)
    · exact List.Pairwise.sublist (List.sublist_append_left _ _) hsN
    · obtain ⟨-, -, hNB⟩ := List.pairwise_append.mp hsN
      intro x hx y hy hx0 hy0
      obtain ⟨v, hv, rfl⟩ : ∃ v ∈ hdH m, blkR d' v 16 = x := List.mem_map.mp hx
      by_cases hyb : y = (base, size)
      · subst hyb; exact hNB _ hx _ (List.mem_singleton_self _) hx0 hy0
      have hyn : NoWrap y.1 y.2 ∧ Mapped d y.1 y.2 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨blk_nw (hH.vec (sv m) (by simp [hs5, hs3])), (blk_map (hH.vec (sv m) (by simp [hs5, hs3])) hy0).1⟩
        · exact ⟨blk_nw (hH.vec (fa m 104) (by simp [hs5, hs3])),
            (blk_map (hH.vec (fa m 104) (by simp [hs5, hs3])) hy0).1⟩
        · exact ⟨blk_nw (hH.vec (fa m 208) (by simp [hs5, hs3])),
            (blk_map (hH.vec (fa m 208) (by simp [hs5, hs3])) hy0).1⟩
        · exact ⟨hpre.oNw, fix_map hpre hko _ (by simp [fixL]) hyb⟩
        · exact ⟨hpre.stk.wNw, fix_map hpre hko _ (by simp [fixL]) hyb⟩
        · exact ⟨hpre.aNw, fix_map hpre hko _ (by simp [fixL]) hyb⟩
        · exact ⟨hpre.sNw, fix_map hpre hko _ (by simp [fixL]) hyb⟩
        · exact absurd rfl hyb
      exact apart_newb (hnv v hv).2 (blk_nw (hnv v hv).1) hyn.1 hyn.2 (fun b hb => hX b hb y hy) hBn hx0 hy0
  · have hO' : ∀ v ∈ oth m, NewBlk m.dmem (sBlk m).1 (sBlk m).2 (blkR d' v 16) := fun v ho => by
      rw [hob v ho]; exact hH.new _ (List.mem_append_left _ (List.mem_map_of_mem (oth_sub ho)))
    have hN' : ∀ v ∈ hdH m, NewBlk m.dmem (sBlk m).1 (sBlk m).2 (blkR d' v 16) := fun v hh i hi hn => by
      rcases (hnv v hh).2 i hi with ⟨b, hb, hin⟩ | h
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hb
        have hnew := hH.new _ (List.mem_append_left _ (List.mem_map_of_mem (hdH_sub hu)))
        have e := off_eq ((blkR d' v 16).1 + BitVec.ofNat 64 i) (blkR d u 16).1
        have := hnew _ hin (by rw [e]; exact hn)
        rwa [e] at this
      · cases hm : m.dmem.get? ((blkR d' v 16).1 + BitVec.ofNat 64 i) with
        | none => rfl
        | some b => have := hko _ hn (by rw [hm]; rfl); rw [h] at this; cases this
    simp only [List.append_nil] at hr
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr
    simp only [hs5, hs3, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hO' _ (by simp [oth])
    · exact hN' _ (by simp [hdH])
    · exact hN' _ (by simp [hdH])
    · exact hO' _ (by simp [oth])
    · exact hN' _ (by simp [hdH])
    · exact hO' _ (by simp [oth])
    · exact hN' _ (by simp [hdH])

end

end

end X86.Pilot.ADHigh

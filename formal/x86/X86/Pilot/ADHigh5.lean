module

public import X86.Pilot.ADHigh4

/-!
# `aggregate_deferred_claims`'s high rounds: what a high round's `round` may write

`FrH`: region 0's bytes the walk and `round` may write (the return slot, the transcript, the four headers).
`yr_cases`: every byte the walk to `round` and `round` may change is one of `FrH`'s, of an old block of the four
vectors, of the registry, of `round`'s stack, or was not data memory.
-/

namespace X86.Pilot.ADHigh

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- Region 0's bytes a high round writes: the return slot, the transcript, the four headers. -/
def FrH (m : MachineData) (q : BitVec 64) : Prop :=
  ((R0 m).toNat ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8) ∨
    ((R0 m).toNat + 496 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 728) ∨
    ((R0 m).toNat + 64 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 112) ∨
    ((R0 m).toNat + 136 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 160) ∨
    ((R0 m).toNat + 240 ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 264)

/-- **What the walk and `round` may change.** -/
theorem yr_cases (hpre : Pre K Kc m) {d : MachineData} (hsp : rspOf d = R0 m)
    (eS : RoundAD.selfOf d = fa m 488) (eH : RoundAD.hdrs d = hdH m) {q : BitVec 64}
    (h : InLim m [(0, 0, 8)] q ∨ ADRound.Dty Kc d q) :
    FrH m q ∨ InAny ((hdH m).map (blkR d.dmem · 16)) q ∨ InRange base size q ∨
      ((R0 m).toNat - (stack + Kc) ≤ q.toNat ∧ q.toNat < (R0 m).toNat) ∨ d.dmem.get? q = none := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, -, hr, -⟩ := geo hpre
  have hW : (MallocKit.W Kc d).toNat = (R0 m).toNat - (stack + Kc) := by
    unfold MallocKit.W; rw [hsp, toNat_below (by omega)]
  rcases h with ⟨p, hp, a, b⟩ | h | ⟨r, hr', hin⟩ | h | h | h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; dsimp only at a b
    exact .inl (.inl ⟨by omega, by omega⟩)
  · rw [eS] at h
    obtain ⟨f0, -, -⟩ := fa_win hpre (o := 488) (n := 232) (by decide)
    rw [inRange_iff (by omega), f0] at h
    exact .inl (.inr (.inl ⟨by omega, by omega⟩))
  · rw [eH] at hr'
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨o, rfl, -, -⟩ := hdH_fa hv
    simp only [hdH, List.mem_cons, List.not_mem_nil, or_false] at hv
    have hin' : InRange (fa m o) 24 q := hin
    have e : ∀ o', o' + 24 ≤ 1000 → InRange (fa m o') 24 q →
        (R0 m).toNat + 8 + o' ≤ q.toNat ∧ q.toNat < (R0 m).toNat + 8 + o' + 24 := fun o' ho' hq => by
      obtain ⟨f0, -, -⟩ := fa_win hpre (o := o') (n := 24) ho'
      rw [inRange_iff (by omega), f0] at hq
      omega
    rcases hv with hv | hv | hv | hv <;> rw [hv] at hin'
    · have := e 232 (by decide) hin'; exact .inl (.inr (.inr (.inr (.inr ⟨by omega, by omega⟩))))
    · have := e 56 (by decide) hin'; exact .inl (.inr (.inr (.inl ⟨by omega, by omega⟩)))
    · have := e 128 (by decide) hin'; exact .inl (.inr (.inr (.inr (.inl ⟨by omega, by omega⟩))))
    · have := e 80 (by decide) hin'; exact .inl (.inr (.inr (.inl ⟨by omega, by omega⟩)))
  · unfold RoundAD.blks at h; rw [eH] at h; exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · rw [inRange_iff (by omega), hW] at h; exact .inr (.inr (.inr (.inl ⟨by omega, by omega⟩)))
  · exact .inr (.inr (.inr (.inr h)))

omit [XHostV] in
/-- **The others' blocks miss the four vectors' blocks.** -/
theorem oth_out {d : DataMem} (hH : Heap K m d (hs5 m) []) :
    ∀ v ∈ oth m, ∀ i < (blkR d v 16).2, ¬InAny ((hdH m).map (blkR d · 16)) ((blkR d v 16).1 + BitVec.ofNat 64 i) := by
  have hsep0 := hH.sep
  simp only [hs5, hs3, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.append_nil] at hsep0
  unfold ADCallees.Sep at hsep0
  have hP := (perm7 (blkR d (sv m) 16) (blkR d (fa m 232) 16) (blkR d (fa m 56) 16) (blkR d (fa m 104) 16)
    (blkR d (fa m 128) 16) (blkR d (fa m 208) 16) (blkR d (fa m 80) 16)
    [(outOf m, 64), (W K m, stack + K + 8), (rspOf m + 8#64, 16), (sv m, 24), (base, size)]).pairwise_iff
    (fun {_ _} h => sep_symm h) |>.mp hsep0
  obtain ⟨-, -, hX⟩ := (List.pairwise_append (l₁ := (hdH m).map (blkR d · 16))
    (l₂ := [blkR d (sv m) 16, blkR d (fa m 104) 16, blkR d (fa m 208) 16, (outOf m, 64), (W K m, stack + K + 8),
      (rspOf m + 8#64, 16), (sv m, 24), (base, size)])).mp hP
  have hBn : ∀ b ∈ (hdH m).map (blkR d · 16), NoWrap b.1 b.2 := fun b hb => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    exact blk_nw (hH.vec v (hdH_sub hv))
  intro v hv i hi ⟨b, hb, hin⟩
  have hmO : blkR d v 16 ∈ [blkR d (sv m) 16, blkR d (fa m 104) 16, blkR d (fa m 208) 16,
      (outOf m, 64), (W K m, stack + K + 8), (rspOf m + 8#64, 16), (sv m, 24), (base, size)] := by
    simp only [oth, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> simp
  have hb0 : b.2 ≠ 0 := fun h0 => by unfold InRange at hin; omega
  exact not_inRange_of_apart (hX b hb _ hmO hb0 (by omega)).symm (blk_nw (hH.vec v (oth_sub hv))) (hBn b hb) hi hin

/-- **An old block's byte of the four vectors is apart from the window.** -/
theorem blk_win (hpre : Pre K Kc m) {d : DataMem} (hH : Heap K m d (hs5 m) []) {q : BitVec 64}
    (h : InAny ((hdH m).map (blkR d · 16)) q) : q.toNat < (W K m).toNat ∨ (rspOf m).toNat + 8 ≤ q.toNat := by
  obtain ⟨b, hb, hin⟩ := h
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
  have hb0 : (blkR d v 16).2 ≠ 0 := fun h0 => by unfold InRange at hin; omega
  obtain ⟨h1, h2, h3, hw, -⟩ := geo hpre
  have aW := heap_fix hH (hdH_sub hv) (r := (W K m, stack + K + 8)) (by simp [fixL]) hb0
    (by show stack + K + 8 ≠ 0; omega)
  have hn := blk_nw (hH.vec v (hdH_sub hv))
  dsimp only at aW
  unfold Apart at aW
  unfold NoWrap at hn
  rw [inRange_iff hn] at hin
  omega

end

end

end X86.Pilot.ADHigh

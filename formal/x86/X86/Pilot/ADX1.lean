module

public import X86.Pilot.ADX0

/-!
# `aggregate_deferred_claims`'s exit: the vectors through `Hints::push`

`heap_push`: the extra blocks `A` (the moved vector's, the old hints') replaced by `B` (the new hints'), each byte of
which was in `A` or not data memory; the vectors and the other extra blocks `C` kept.
-/

namespace X86.Pilot.ADX

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

theorem fix_nw (hpre : Pre K Kc m) {r : BitVec 64 × Nat} (hr : r ∈ fixL K m) : NoWrap r.1 r.2 :=
  wr_nw hpre r (by
    simp only [fixL, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [wrL])

/-- **The vectors through `Hints::push`.** -/
theorem heap_push (hpre : Pre K Kc m) {d d' : DataMem} {hs : List (BitVec 64)} {A C B : List (BitVec 64 × Nat)}
    (hH : Heap K m d hs (A ++ C)) (hko : KeptOut m.dmem d (InRange (sBlk m).1 (sBlk m).2))
    (hw : ∀ v ∈ hs, ∀ o, o ≤ 16 → word d' (v + BitVec.ofNat 64 o) = word d (v + BitVec.ofNat 64 o))
    (hkA : KeptOut d d' (InAny A)) (hlv : ∀ q, (d.get? q).isSome → ¬InAny A q → live d' q = live d q)
    (hAn : ∀ r ∈ A, NoWrap r.1 r.2) (hC : ∀ r ∈ C, r.2 ≠ 0 → Mapped d r.1 r.2 ∧ NoWrap r.1 r.2)
    (hBn : ∀ r ∈ B, ∀ i < r.2, InAny A (r.1 + BitVec.ofNat 64 i) ∨ d.get? (r.1 + BitVec.ofNat 64 i) = none)
    (hBs : ADCallees.Sep B)
    (hBl : ∀ r ∈ B, r.2 ≠ 0 → NoWrap r.1 r.2 ∧ Apart r.1 r.2 base size ∧ live d' r.1 = some r.2) :
    Heap K m d' hs (B ++ C) ∧ ∀ v ∈ hs, blkR d' v 16 = blkR d v 16 := by
  have hw0 : ∀ v ∈ hs, word d' v = word d v := fun v hv => by
    have := hw v hv 0 (by decide); rwa [BitVec.add_zero] at this
  have hblk : ∀ v ∈ hs, blkR d' v 16 = blkR d v 16 := fun v hv => by
    unfold blkR blkAt capAt ptrAt
    rw [hw0 v hv, hw v hv 8 (by decide)]
  have hmap : hs.map (blkR d' · 16) = hs.map (blkR d · 16) := List.map_congr_left hblk
  have hsep := hH.sep
  unfold ADCallees.Sep at hsep
  have hP0 : List.Perm (hs.map (blkR d · 16) ++ (A ++ C) ++ fixL K m)
      (A ++ (hs.map (blkR d · 16) ++ C ++ fixL K m)) := by
    have := (List.perm_append_comm (l₁ := hs.map (blkR d · 16)) (l₂ := A)).append_right (C ++ fixL K m)
    simpa only [List.append_assoc] using this
  have hO := (hP0.pairwise_iff (fun {_ _} h => sep_symm h)).mp hsep
  obtain ⟨-, hPO, hX⟩ := List.pairwise_append.mp hO
  -- The other ranges: data memory but the registry, not wrapping, missing `A`.
  have hoN : ∀ o ∈ hs.map (blkR d · 16) ++ C ++ fixL K m, o.2 ≠ 0 → NoWrap o.1 o.2 := fun o ho ho0 => by
    rcases List.mem_append.mp ho with ho | ho
    · rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ho
        exact blk_nw (hH.vec v hv)
      · exact (hC o ho ho0).2
    · exact fix_nw hpre ho
  have hoM : ∀ o ∈ hs.map (blkR d · 16) ++ C ++ fixL K m, o.2 ≠ 0 → o ≠ (base, size) → Mapped d o.1 o.2 :=
    fun o ho ho0 hb => by
    rcases List.mem_append.mp ho with ho | ho
    · rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ho
        exact (blk_map (hH.vec v hv) ho0).1
      · exact (hC o ho ho0).1
    · exact fix_map hpre hko o ho hb
  have notA : ∀ o ∈ hs.map (blkR d · 16) ++ C ++ fixL K m, o.2 ≠ 0 → ∀ i < o.2,
      ¬InAny A (o.1 + BitVec.ofNat 64 i) := fun o ho ho0 i hi ⟨a, ha, hin⟩ => by
    have ha0 : a.2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
    exact not_inRange_of_apart (hX a ha o ho ha0 ho0).symm (hoN o ho ho0) (hAn a ha) hi hin
  have hXm : ∀ v ∈ hs, blkR d v 16 ∈ hs.map (blkR d · 16) ++ C ++ fixL K m := fun v hv =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hv))
  have hCm : ∀ r ∈ C, r ∈ hs.map (blkR d · 16) ++ C ++ fixL K m := fun r hr =>
    List.mem_append_left _ (List.mem_append_right _ hr)
  refine ⟨⟨fun v hv => ?_, ?_, fun r hr => ?_, fun r hr h0 => ?_⟩, hblk⟩
  · -- The vectors: headers kept, blocks kept as data memory with their entries.
    have h := hH.vec v hv
    have hc : capAt d' v = capAt d v := by unfold capAt; rw [hw0 v hv]
    have hp : ptrAt d' v = ptrAt d v := hw v hv 8 (by decide)
    have hn : lenAt d' v = lenAt d v := by unfold lenAt; rw [hw v hv 16 (by decide)]
    refine ⟨by rw [hn, hc]; exact h.le, by rw [hc]; exact h.capOk, fun hc0 => ?_⟩
    rw [hc] at hc0 ⊢
    rw [hp]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := h.own hc0
    have eb : blkR d v 16 = (ptrAt d v, capAt d v * 16) := by unfold blkR blkAt; rw [ite_eq_right hc0]
    have hn0 : (blkR d v 16).2 ≠ 0 := by rw [eb]; dsimp only; have := h.capOk; omega
    have hnA : ∀ i < capAt d v * 16, ¬InAny A (ptrAt d v + BitVec.ofNat 64 i) := fun i hi => by
      have := notA _ (hXm v hv) hn0 i (by rw [eb]; exact hi)
      rwa [eb] at this
    have hpos : 0 < capAt d v * 16 := by omega
    refine ⟨o1, ?_, fun i hi => hkA _ (hnA i hi) (o3 i hi), o4, o5, o6⟩
    have h0 := o3 0 hpos
    rw [BitVec.add_zero] at h0
    rw [hlv _ h0 (by have := hnA 0 hpos; rwa [BitVec.add_zero] at this)]
    exact o2
  · -- Apart: the new blocks from the others by `A` or by being new.
    rw [hmap]
    unfold ADCallees.Sep
    have hP1 : List.Perm (B ++ (hs.map (blkR d · 16) ++ C ++ fixL K m))
        (hs.map (blkR d · 16) ++ (B ++ C) ++ fixL K m) := by
      have := (List.perm_append_comm (l₁ := B) (l₂ := hs.map (blkR d · 16))).append_right (C ++ fixL K m)
      simpa only [List.append_assoc] using this
    refine (hP1.pairwise_iff (fun {_ _} h => sep_symm h)).mp (List.pairwise_append.mpr ⟨hBs, hPO, ?_⟩)
    intro b hb o ho hb0 ho0
    by_cases hob : o = (base, size)
    · subst hob; exact (hBl b hb hb0).2.1
    · exact apart_newb (Bs := A) (hBn b hb) (hBl b hb hb0).1 (hoN o ho ho0) (hoM o ho ho0 hob)
        (fun a ha ha0 ho0' => hX a ha o ho ha0 ho0') hAn hb0 ho0
  · -- New since the entry.
    rw [hmap] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hH.new r (List.mem_append_left _ hr)
    rcases List.mem_append.mp hr with hr | hr
    · intro i hi hn
      rcases hBn r hr i hi with ⟨a, ha, hin⟩ | hnone
      · have := hH.new a (List.mem_append_right _ (List.mem_append_left _ ha)) _ hin
          (by rw [off_eq]; exact hn)
        rwa [off_eq] at this
      · cases hm : m.dmem.get? (r.1 + BitVec.ofNat 64 i) with
        | none => rfl
        | some x =>
          have := hko _ hn (by rw [hm]; rfl)
          rw [hnone] at this
          cases this
    · exact hH.new r (List.mem_append_right _ (List.mem_append_right _ hr))
  · -- Live.
    rcases List.mem_append.mp hr with hr | hr
    · exact (hBl r hr h0).2.2
    · have hM := (hC r hr h0).1 0 (by omega)
      rw [BitVec.add_zero] at hM
      have hA := notA r (hCm r hr) h0 0 (by omega)
      rw [BitVec.add_zero] at hA
      rw [hlv _ hM hA]
      exact hH.exLive r (List.mem_append_right _ hr) h0

end

end

end X86.Pilot.ADX

module

public import X86.Pilot.NodeAggChild2

/-!
# `Node::__aggregate_with`: the children's loop, a kit for its walks and calls

`keepC`: `MK`, `VS` and `VSepX` through a `SafeG B` change with `B` inside `MKFree` and missing `VS`'s words.
`frame_safeC`: a `CPre` callee called below the frame, writing a frame slot `[o, o + sz)`, makes a `SafeG` change of
that slot. `cpreC`: `CPre` at such a call after a walk below the saves. `body_call`: `Body` back from it.
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

/-- A frame slot. -/
def Slot (o sz x : Nat) : Prop := o ≤ x ∧ x < o + sz

variable [XHostV] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- **`MK`, `VS` and `VSepX` through a `SafeG B` change**, `B` inside `MKFree` and missing `VS`'s words; their blocks'
ranges kept. -/
theorem keepC (hpre : Pre K Kc F m) {B : Nat → Prop} (hB : ∀ o, B o → MKFree o ∧ ¬VSW o) {d d' : DataMem}
    (hk0 : Kept m.dmem d) {X : BitVec 64 → Prop} (hS : SafeG B m d X) (hf : SameOutside d d' X) (hk : Kept d d')
    (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) {i : Nat} (hi : i ≤ nCh m) (hM : MKw F m d)
    (hV : VS F m d i) {ex ex' : List (BitVec 64 × Nat)} (hex : ex' = ex) (hsep : VSw m d i ex) :
    MKw F m d' ∧ VS F m d' i ∧ VSw m d' i ex' ∧
      mkBlks m d' (word d' (fa m 312)) (word d' (fa m 560)) (word d' (fa m 104)) =
        mkBlks m d (word d (fa m 312)) (word d (fa m 560)) (word d (fa m 104)) ∧ vsBlks m d' i = vsBlks m d i := by
  obtain ⟨M', E1⟩ := mkw_keep hpre (fun o h => (hB o h).1) hM hk0 hS hf hk hlv
  obtain ⟨V', E2⟩ := vs_keepX hV hi (freshOut_safeG hS) hf hk hlv fun o ho =>
    fbyteG hpre hk0 hS (by unfold VSW at ho; omega) fun hb => (hB o hb).2 ho
  refine ⟨M', V', ?_, E1, E2⟩
  have h2 : VSepX m d (word d (fa m 312)) (word d (fa m 560)) (word d (fa m 104)) i ex := hsep
  unfold VSw VSepX
  unfold VSepX at h2
  rw [hex, E2, E1]
  exact h2

/-- **A callee's frame writing the slot `[o, o + sz)`** (called at `G - 8`) is a safe change. -/
theorem frame_safeC (hpre : Pre K Kc F m) {d : MachineData} (hsp : rspOf d = R0 m + BitVec.ofNat 64 24) {o sz : Nat}
    (ho : o + sz ≤ 1376) : SafeG (Slot o sz) m d.dmem (Frame Kc d [(fa m o, sz)]) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  obtain ⟨hsp', hW⟩ := w_kc (Kc := Kc) hpre hsp
  have hfo := fa_nat hpre (o := o) (by omega)
  intro q hx
  rcases hx with ⟨r, hr', hin⟩ | h | h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    subst hr'
    dsimp only at hin
    rw [inRange_iff (by rw [hfo]; omega), hfo] at hin
    refine .inl ⟨win_some hpre (by omega) (by omega), .inr ⟨by omega, ?_⟩⟩
    unfold Slot; omega
  · exact .inr (.inl h)
  · rw [inRange_iff (by omega), hW] at h
    exact .inl ⟨win_some hpre (by omega) (by omega), .inl (by omega)⟩
  · exact .inr (.inr h)

/-- **`CPre` at a call below the frame** after a walk writing below the saves, its writes the frame slot
`[o, o + sz)`. -/
theorem cpreC (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {d : MachineData}
    {lim : List (Nat × Nat × Nat)} (hf1 : SameOutside st.data.dmem d.dmem (InLim m lim))
    (hl : lim.all (fun p => decide (24 ≤ p.2.1) && decide (p.2.2 ≤ 1400)) = true) (hk1 : Kept st.data.dmem d.dmem)
    (hsp : rspOf d = R0 m + BitVec.ofNat 64 24) (hdf : d.df = st.data.df) {A : MachineData → Prop}
    {rd wr : MachineData → List (BitVec 64 × Nat)} {o sz : Nat} (hwr : wr d = [(fa m o, sz)]) (ho : o + sz ≤ 1376)
    (hA : A d) (hrd : ∀ r ∈ rd d, Mapped d.dmem r.1 r.2 ∧ NoWrap r.1 r.2) : CPre Kc A rd wr d := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hal := hpre.al
  have hk0 : Kept m.dmem d.dmem := hB.ko.trans hk1
  obtain ⟨hsp', hW⟩ := w_kc (Kc := Kc) hpre hsp
  have hfo := fa_nat hpre (o := o) (by omega)
  obtain ⟨wM, wN, wG⟩ := win_kept hpre hk0 (b := MallocKit.W Kc d) (n := stack + Kc + 8) (by omega) (by omega)
  obtain ⟨sM, sN, sG⟩ := win_kept hpre hk0 (b := fa m o) (n := sz) (by omega) (by omega)
  have hdf' : d.df = false := hdf.trans (hB.df.trans hpre.df)
  refine ⟨⟨by omega, wM, wN, wG, hdf'⟩, by omega, hdf', ?_, ?_, hpre.x.lab, hA, ?_, ?_⟩
  · refine img_of hpre (hB.fr.trans hf1) fun q h => ?_
    rcases h with h | h
    · exact h
    · have := inLim_le (lo := 24) (hi := 1400) hl h
      exact .inl (r0_win hpre (by omega) (by omega))
  · rintro q hq ⟨r, hr, hin⟩
    rw [hwr] at hr
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> dsimp only at hin
    · exact img_ap hpre hq hin (.inl ⟨by omega, by omega⟩)
    · exact img_ap hpre hq hin (.inl ⟨by omega, by omega⟩)
    · exact img_ap hpre hq hin (.inr ⟨rfl, rfl⟩)
  · intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · exact hrd r hr
    · rw [hwr] at hr
      rw [List.mem_singleton.mp hr]
      exact ⟨sM, sN⟩
  · simp only [ADCallees.Sep, hwr, List.cons_append, List.nil_append]
    refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons (fun _ h => by simp at h)
      List.Pairwise.nil))
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · intro _ _; unfold Apart; dsimp only; omega
      · intro _ _; exact sG
    · intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      subst hb
      intro _ _; exact wG

/-- **`Body` back from a `CPre` callee** called after a walk below the saves, its writes a frame slot. -/
theorem body_call (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {d d2 : MachineData} {pc : Int64}
    {lim : List (Nat × Nat × Nat)} (hf1 : SameOutside st.data.dmem d.dmem (InLim m lim))
    (hl : lim.all (fun p => decide (24 ≤ p.2.1) && decide (p.2.2 ≤ 1352)) = true) (hk1 : Kept st.data.dmem d.dmem)
    (hsp : rspOf d = R0 m + BitVec.ofNat 64 24) {o sz : Nat} (ho : o + sz ≤ 1320)
    (hf : SameOutside d.dmem d2.dmem (Frame Kc d [(fa m o, sz)])) (hkC : Kept d.dmem d2.dmem)
    (hdf : d2.df = st.data.df) (hsp2 : rspOf d2 = G m)
    (hlv : ∀ q, (m.dmem.get? q).isSome → live d2.dmem q = live st.data.dmem q) : Body K m ⟨d2, pc⟩ := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hk0 : Kept m.dmem d.dmem := hB.ko.trans hk1
  obtain ⟨hsp', hW⟩ := w_kc (Kc := Kc) hpre hsp
  have hfo := fa_nat hpre (o := o) (by omega)
  refine body_new hpre hB (hf1.trans hf) (fun q h => ?_) (hk1.trans hkC) hdf hsp2 hlv
  rcases h with h | h
  · have := inLim_le (lo := 24) (hi := 1352) hl h
    exact .inl ⟨by omega, by omega⟩
  · rcases h with ⟨r, hr', hin⟩ | b | b | b
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      subst hr'
      dsimp only at hin
      rw [inRange_iff (by rw [hfo]; omega), hfo] at hin
      exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inl b)
    · rw [inRange_iff (by omega), hW] at b
      exact .inl ⟨by omega, by omega⟩
    · refine .inr (.inr ?_)
      cases e : m.dmem.get? q with
      | none => rfl
      | some _ => have := hk0 q (by rw [e]; rfl); rw [b] at this; exact absurd this (by decide)

end

end X86.Pilot.NodeAggChild

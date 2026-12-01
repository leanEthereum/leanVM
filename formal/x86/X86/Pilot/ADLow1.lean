module

public import X86.Pilot.ADLow0

/-!
# `aggregate_deferred_claims`'s low weights: blocks joining and leaving `Heap`, `Body` through a `free`
-/

namespace X86.Pilot.ADLow

open X86 X86.Model X86.Model.Keccak X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.MallocKit X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.ADKit
open X86.Pilot.ADKit2 X86.Pilot.ADCallPre X86.Pilot.ADEntry X86.Pilot.ADChild X86.Pilot.ADGrind
open X86.Pilot.SampleVecModel

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **A fresh live block joins the extra blocks at their head.** -/
theorem heap_cons (hpre : Pre K Kc m) {d d' : DataMem} {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)}
    (hH : Heap K m d hs ex) (hk : KeptOut m.dmem d (InRange (sBlk m).1 (sBlk m).2))
    (hold : ∀ u ∈ hs, VecAt d' u 16 ∧ blkR d' u 16 = blkR d u 16)
    (hex : ∀ r ∈ ex, r.2 ≠ 0 → Mapped d r.1 r.2 ∧ live d' r.1 = live d r.1) {x : BitVec 64 × Nat}
    (hf : ∀ i < x.2, d.get? (x.1 + BitVec.ofNat 64 i) = none) (hnw : NoWrap x.1 x.2)
    (hb : x.2 ≠ 0 → Apart x.1 x.2 base size) (hl : x.2 ≠ 0 → live d' x.1 = some x.2) :
    Heap K m d' hs (x :: ex) := by
  have hmap : hs.map (blkR d' · 16) = hs.map (blkR d · 16) := List.map_congr_left fun u hu => (hold u hu).2
  have hsep := hH.sep
  rw [List.append_assoc] at hsep
  refine ⟨fun u hu => (hold u hu).1, ?_, fun r hr => ?_, fun r hr h0 => ?_⟩
  · rw [hmap, List.append_assoc, List.cons_append]
    exact sep_insert hsep fun y hy hx0 hy0 =>
      fresh_heap hpre hH hk (fun r hr h0 => (hex r hr h0).1) hf hnw (hb hx0) y
        (by rw [List.append_assoc]; exact hy) hx0 hy0
  · rw [hmap, List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · exact hH.new r (List.mem_append_left _ hr)
    · exact fresh_new hk hf
    · exact hH.new r (List.mem_append_right _ hr)
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact hl h0
    · rw [(hex r hr h0).2]; exact hH.exLive r hr h0

omit [XHostV] [AllocModel] in
/-- Two separated nonempty blocks start apart. -/
theorem ne_of_apart {a b : BitVec 64} {n k : Nat} (h : Apart a n b k) (hn : n ≠ 0) (hk : k ≠ 0) : a ≠ b := by
  rintro rfl; unfold Apart at h; omega

omit [XHostV] in
/-- **A freed head block leaves the extra blocks**: the headers kept, data memory outside the block kept, every
other registry entry kept. -/
theorem heap_free {d d' : DataMem} {hs : List (BitVec 64)} {ex : List (BitVec 64 × Nat)} {x : BitVec 64 × Nat}
    (hH : Heap K m d hs (x :: ex)) (hx0 : x.2 ≠ 0) (hxn : NoWrap x.1 x.2)
    (hw : ∀ u ∈ hs, ∀ o, o ≤ 16 → word d' (u + BitVec.ofNat 64 o) = word d (u + BitVec.ofNat 64 o))
    (hko : KeptOut d d' (InRange x.1 x.2)) (hlv : ∀ q, q ≠ x.1 → live d' q = live d q) : Heap K m d' hs ex := by
  have hsep := hH.sep
  unfold ADCallees.Sep at hsep
  -- `x` apart from the vectors' blocks and the other extras.
  have hxv : ∀ y ∈ hs.map (blkR d · 16), y.2 ≠ 0 → x.2 ≠ 0 → Apart y.1 y.2 x.1 x.2 := fun y hy =>
    (List.pairwise_append.mp (List.pairwise_append.mp hsep).1).2.2 y hy x (List.mem_cons_self ..)
  have hxe : ∀ y ∈ ex, x.2 ≠ 0 → y.2 ≠ 0 → Apart x.1 x.2 y.1 y.2 := fun y hy =>
    (List.pairwise_cons.mp (List.pairwise_append.mp (List.pairwise_append.mp hsep).1).2.1).1 y hy
  have hw0 : ∀ u ∈ hs, word d' u = word d u := fun u hu => by
    have := hw u hu 0 (by decide); rwa [BitVec.add_zero] at this
  have hblk : ∀ u ∈ hs, blkR d' u 16 = blkR d u 16 := fun u hu => by
    unfold blkR blkAt capAt ptrAt; rw [hw0 u hu, hw u hu 8 (by decide)]
  have hmap : hs.map (blkR d' · 16) = hs.map (blkR d · 16) := List.map_congr_left hblk
  refine ⟨fun u hu => ?_, ?_, fun r hr => ?_, fun r hr h0 => ?_⟩
  · have hV := hH.vec u hu
    have hc : capAt d' u = capAt d u := by unfold capAt; rw [hw0 u hu]
    have hp : ptrAt d' u = ptrAt d u := hw u hu 8 (by decide)
    have hl : lenAt d' u = lenAt d u := by unfold lenAt; rw [hw u hu 16 (by decide)]
    refine ⟨by rw [hl, hc]; exact hV.le, by rw [hc]; exact hV.capOk, fun h0 => ?_⟩
    rw [hc] at h0 ⊢
    rw [hp]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hV.own h0
    have eb : blkR d u 16 = (ptrAt d u, capAt d u * 16) := by unfold blkR blkAt; rw [ite_eq_right h0]
    have ha := hxv _ (List.mem_map_of_mem (f := (blkR d · 16)) hu) (by rw [eb]; dsimp only; omega) hx0
    rw [eb] at ha
    refine ⟨o1, by rw [hlv _ (ne_of_apart ha (by omega) hx0)]; exact o2, fun i hi => ?_, o4, o5, o6⟩
    exact hko _ (not_inRange_of_apart ha o4 hxn hi) (o3 i hi)
  · rw [hmap]
    exact hsep.sublist (((List.Sublist.refl _).append (List.sublist_cons_self _ _)).append (List.Sublist.refl _))
  · rw [hmap, List.mem_append] at hr
    rcases hr with hr | hr
    · exact hH.new r (List.mem_append_left _ hr)
    · exact hH.new r (List.mem_append_right _ (List.mem_cons_of_mem _ hr))
  · rw [hlv _ (ne_of_apart (hxe r hr hx0 h0) hx0 h0).symm]
    exact hH.exLive r (List.mem_cons_of_mem _ hr) h0

/-- **What every cut keeps, through a callee that may free a block** that was not data memory at the entry. -/
theorem body_gen (hpre : Pre K Kc m) {st : MachineState} (hB : Body K m st) {d' : MachineData} {pc : Int64}
    {Y : BitVec 64 → Prop} (hf : SameOutside st.data.dmem d'.dmem Y)
    (hY : ∀ q, Y q → Lo K m q ∨ InRange base size q ∨ st.data.dmem.get? q = none ∨ m.dmem.get? q = none)
    {R : BitVec 64 → Prop} (hk : KeptOut st.data.dmem d'.dmem R) (hR : ∀ q, R q → m.dmem.get? q = none)
    (hdf : d'.df = st.data.df) (hsp : rspOf d' = G m)
    (hlv : ∀ q, (m.dmem.get? q).isSome → ¬InRange (sBlk m).1 (sBlk m).2 q → live d'.dmem q = live st.data.dmem q) :
    Body K m ⟨d', pc⟩ := by
  obtain ⟨h1, h2, h3, hw, -, hs, -, h8⟩ := geo hpre
  have hwm := win_map hpre hB.ko
  have hwn := hpre.stk.wNw
  unfold NoWrap at hwn
  have hsv : ∀ q, (SA m).toNat ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 → ¬Y q := fun q a b hy => by
    rcases hY q hy with h | h | h | h
    · have := h.2; omega
    · exact win_not_base hpre (by omega) b h
    · have := mapped_at hwm hpre.stk.wNw (q := q) (by omega) (by omega); rw [h] at this; exact absurd this (by decide)
    · have := mapped_at hpre.stk.wMap hpre.stk.wNw (q := q) (by omega) (by omega); rw [h] at this
      exact absurd this (by decide)
  have ham := kept_map hpre hB.ko hpre.aMap hpre.aNw fun h0 => (wsep hpre h0).2.1
  have han := hpre.aNw
  unfold NoWrap at han
  have hag : ∀ i < 16, ¬Y (rspOf m + 8#64 + BitVec.ofNat 64 i) := fun i hi hy => by
    have e : (rspOf m + 8#64 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + 8 + i := by
      rw [toNat_add_ofNat (rspOf m + 8#64) i (by omega), h8]
    rcases hY _ hy with h | h | h | h
    · have := h.2; omega
    · have h0 : size ≠ 0 := fun e => by unfold InRange at h; rw [e] at h; omega
      have hab : Apart (rspOf m + 8#64) 16 base size :=
        Sep.ap hpre.wSep (i := 2) (j := 5) (by decide) (by simp [wrL]) (by simp [wrL]) h0
      have bn := AllocModel.base_nw
      unfold Apart at hab
      unfold NoWrap at bn
      rw [inRange_iff bn, e] at h
      omega
    · have := ham i hi; rw [h] at this; exact absurd this (by decide)
    · have := hpre.aMap i hi; rw [h] at this; exact absurd this (by decide)
  refine ⟨hsp, hB.saves.keep hf fun p hp i hi hx => ?_, ⟨?_, ?_⟩, hdf.trans hB.df, ?_,
    fun q hn hq => hk q (fun hr => by rw [hR q hr] at hq; cases hq) (hB.ko q hn hq), ?_⟩
  · have hp1 : p.1 ≤ 48 := by
      simp only [svWs, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    refine hsv _ ?_ ?_ hx <;>
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] <;>
      omega
  · rw [hf.word fun i hi hx => hag i (by omega) hx]
    exact hB.args.1
  · have e : ∀ i < 8, rspOf m + 16#64 + BitVec.ofNat 64 i = rspOf m + 8#64 + BitVec.ofNat 64 (8 + i) :=
      fun i hi => by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [hf.word fun i hi hx => hag (8 + i) (by omega) (by rw [← e i hi]; exact hx)]
    exact hB.args.2
  · refine (hB.fr.trans hf).mono fun q h => h.elim id fun hy => ?_
    rcases hY q hy with h | h | h | h
    · exact .inl ⟨(W K m, stack + K + 8), by simp [wrL], lo_win hpre h⟩
    · exact .inl ⟨(base, size), by simp [wrL], h⟩
    · cases hm : m.dmem.get? q with
      | none => exact .inr rfl
      | some b =>
        refine .inl ⟨sBlk m, by simp [wrL], Classical.byContradiction fun hn => ?_⟩
        have := hB.ko q hn (by rw [hm]; rfl)
        rw [h] at this
        exact absurd this (by decide)
    · exact .inr h
  · intro q hq hn
    rw [hlv q hq hn]
    exact hB.lv q hq hn

end

end

end X86.Pilot.ADLow

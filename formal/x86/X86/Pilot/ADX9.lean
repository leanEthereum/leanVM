module

public import X86.Pilot.ADX4
public import X86.Spec.Kit
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Sym

/-!
# `aggregate_deferred_claims`'s exit: after `Hints::push`

`vec_bk`: a vector through writes that keep its header and block. `push_after`: what every cut keeps, the vectors
(the entry's block and the old hints' replaced by the new hints'), the frame outside the hints' header, an extra
block `c`, through `Hints::push` with liveness (`STHLv.Post`).
-/

namespace X86.Pilot.ADX

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADModel X86.Pilot.ADCallees X86.Pilot.ADDefs X86.Pilot.ADCuts X86.Pilot.SampleVecModel
open X86.Pilot.ADKit X86.Pilot.ADCallPre X86.Pilot.ADGrind X86.Pilot.ADLow X86.Pilot.ADHigh X86.Pilot.STHPush

@[expose] public section

section
variable [AllocModel]

/-- **A vector through writes** that keep its header and its block. -/
theorem vec_bk {d d' : DataMem} {x : BitVec 64} (h : VecAt d x 16) (hw : KB d d' x 24) (hb : BK d d' (blkR d x 16)) :
    VecAt d' x 16 ∧ vecV d' x = vecV d x ∧ blkR d' x 16 = blkR d x 16 := by
  obtain ⟨c1, p1, l1⟩ := hdr_at (x := x) (x' := x) hw (Nat.le_refl _)
  refine ⟨STHPush.vec_keep h (by decide) hw hb, ?_, blkR_eq c1 p1 16⟩
  unfold vecV
  rw [p1, l1]
  refine elV_keep fun i hi => ?_
  have hle := h.le
  have h0 : capAt d x ≠ 0 := by omega
  rw [blk_of h0] at hb
  exact (hb (Nat.mul_ne_zero h0 (by decide))).1 i (by omega)

end

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **After `Hints::push`** (hints at 184, the entry at frame offset `o`). -/
theorem push_after (hpre : Pre K Kc m) {d d' : MachineData} {pc' : Int64} {st : MachineState} (hB : Body K m st)
    {X : BitVec 64 → Prop} (hf1 : SameOutside st.data.dmem d.dmem X)
    (hX : ∀ q, X q → Lo K m q ∨ m.dmem.get? q = none ∨ InRange (sBlk m).1 (sBlk m).2 q)
    (hk1 : Kept st.data.dmem d.dmem) (hdf1 : d.df = st.data.df) (hlv1 : ∀ q, live d.dmem q = live st.data.dmem q)
    (hsp : rspOf d = R0 m) {hs : List (BitVec 64)}
    (hhd : ∀ v ∈ hs, v = sv m ∨ ∃ o, v = fa m o ∧ 40 ≤ o ∧ o + 24 ≤ 1000 ∧ (o + 24 ≤ 184 ∨ 208 ≤ o))
    {Hs : List Strm} {o : Nat} {c : BitVec 64 × Nat}
    (hH : Heap K m d.dmem hs (blkR d.dmem (fa m o) 16 :: hBlksOf d.dmem (fa m 184) Hs ++ [c]))
    (hh : HintsAt d.dmem (fa m 184) Hs) (hev : VecAt d.dmem (fa m o) 16)
    (hc : c.2 ≠ 0 → Mapped d.dmem c.1 c.2 ∧ NoWrap c.1 c.2)
    (hdi : reg d .rdi = fa m 184) (hcx : reg d .rcx = fa m o) (hsp' : rspOf d' = rspOf d + 8#64)
    (hq : STHLv.Post Kc Hs d d') :
    Body K m ⟨d', pc'⟩ ∧
      Heap K m d'.dmem hs (hBlksOf d'.dmem (fa m 184) (hPush Hs (HPush.nameOf d) (vecV d.dmem (fa m o))) ++ [c]) ∧
      HintsAt d'.dmem (fa m 184) (hPush Hs (HPush.nameOf d) (vecV d.dmem (fa m o))) ∧
      (∀ q, (R0 m).toNat ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
        ¬((fa m 184).toNat ≤ q.toNat ∧ q.toNat < (fa m 184).toNat + 24) → d'.dmem.get? q = d.dmem.get? q) ∧
      BK d.dmem d'.dmem c ∧ (∀ r, calleeSaved r = true → reg d' r = reg d r) ∧ d'.df = d.df := by
  obtain ⟨hr0, h4, hal, hw4⟩ := r0_nat hpre
  obtain ⟨h1, h2, h3, hw, -, hs', hr, h8⟩ := geo hpre
  obtain ⟨⟨hP1, hP2, hP3, hP4, hP5⟩, hL2, hL3⟩ := hq
  have eH : HPush.hOf d = fa m 184 := hdi
  have eE : HPush.eOf d = fa m o := hcx
  simp only [eH, eE] at hP1 hP2 hP3 hP4 hP5 hL2 hL3
  have hW : (MallocKit.W Kc d).toNat = (R0 m).toNat - (stack + Kc) := by
    unfold MallocKit.W; rw [hsp, toNat_below (by omega)]
  obtain ⟨f0, f1, f2⟩ := fa_win hpre (o := 184) (n := 24) (by decide)
  have hwm := win_map hpre (hB.ko.trans hk1)
  have hmA : ∀ b ∈ hBlksOf d.dmem (fa m 184) Hs, b ∈ hs.map (blkR d.dmem · 16) ++
      (blkR d.dmem (fa m o) 16 :: hBlksOf d.dmem (fa m 184) Hs ++ [c]) := fun b hb =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _ hb))
  -- A byte of an old hints block: `sums`' entry block or not data memory at the entry.
  have hold : ∀ q, InAny (hBlksOf d.dmem (fa m 184) Hs) q → InRange (sBlk m).1 (sBlk m).2 q ∨ m.dmem.get? q = none :=
    fun q ⟨b, hb, hin⟩ => by
    by_cases hs0 : InRange (sBlk m).1 (sBlk m).2 q
    · exact .inl hs0
    · have := hH.new b (hmA b hb) _ hin (by rw [off_eq]; exact hs0)
      rw [off_eq] at this
      exact .inr this
  -- The window's bytes above region 0's base: none written but the hints' header.
  have hwin : ∀ q, (R0 m).toNat ≤ q.toNat → q.toNat < (rspOf m).toNat + 8 →
      ¬((fa m 184).toNat ≤ q.toNat ∧ q.toNat < (fa m 184).toNat + 24) →
      ¬(InRange (fa m 184) 24 q ∨ InAny (hBlksOf d.dmem (fa m 184) Hs) q ∨ InRange base size q ∨
        InRange (MallocKit.W Kc d) (stack + Kc) q ∨ d.dmem.get? q = none) := fun q a b e h => by
    rcases h with h | ⟨r, hr', hin⟩ | h | h | h
    · rw [inRange_iff (by omega)] at h; omega
    · have hr0' : r.2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
      have hrn : NoWrap r.1 r.2 := (STHLv.blks_live hh r hr' hr0').1
      have aW := ex_fix hH (List.mem_cons_of_mem _ (List.mem_append_left _ hr')) (r := (W K m, stack + K + 8))
        (by simp [fixL]) hr0' (by show stack + K + 8 ≠ 0; omega)
      unfold Apart at aW
      unfold NoWrap at hrn
      rw [inRange_iff hrn] at hin
      dsimp only at aW
      omega
    · exact win_not_base hpre (by omega) b h
    · rw [inRange_iff (by omega), hW] at h; omega
    · have := mapped_at hwm hpre.stk.wNw (q := q) (by omega) (by omega)
      rw [h] at this; exact absurd this (by decide)
  have hko := hB.ko.trans hk1
  refine ⟨?_, ?_, hP1, fun q a b e => hP4 q (hwin q a b e), fun h0 => ?_, hP5.1, hP5.2.2⟩
  · refine ADHigh.body_rd hpre hB (hf1.trans hP4) (fun q h => ?_) (KeptOut.trans' hk1 hP5.2.1) hold
      (hP5.2.2.trans hdf1) (by rw [hsp', hsp, r0_8]) fun q hq hs0 =>
        (hL3 q (hko q hs0 hq) fun hin => ?_).trans (hlv1 q)
    · rcases h with hx | h
      · rcases hX q hx with h | h | h
        · exact .inl h
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr h)))
      rcases h with h | h | h | h | h
      · rw [inRange_iff (by omega)] at h
        exact .inl (ADEntry.lo_nat hpre (by omega) (by omega))
      · rcases hold q h with h | h
        · exact .inr (.inr (.inr (.inr h)))
        · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inl h)
      · rw [inRange_iff (by omega), hW] at h
        exact .inl ⟨by omega, by omega⟩
      · refine .inr (.inr (.inl ?_))
        cases hq : st.data.dmem.get? q with
        | none => rfl
        | some b => have := hk1 q (by rw [hq]; rfl); rw [h] at this; exact absurd this (by decide)
    · rcases hold q hin with h | h
      · exact hs0 h
      · rw [h] at hq; exact absurd hq (by decide)
  · -- The vectors.
    have hsv : ∀ i < 24, ¬(InRange (fa m 184) 24 (sv m + BitVec.ofNat 64 i) ∨
        InAny (hBlksOf d.dmem (fa m 184) Hs) (sv m + BitVec.ofNat 64 i) ∨ InRange base size (sv m + BitVec.ofNat 64 i) ∨
        InRange (MallocKit.W Kc d) (stack + Kc) (sv m + BitVec.ofNat 64 i) ∨
        d.dmem.get? (sv m + BitVec.ofNat 64 i) = none) := fun i hi h => by
      have hvn := hpre.sNw
      unfold NoWrap at hvn
      have e : (sv m + BitVec.ofNat 64 i).toNat = (sv m).toNat + i := toNat_add_ofNat _ _ (by omega)
      have aW : Apart (W K m) (stack + K + 8) (sv m) 24 := Sep.ap hpre.wSep (i := 1) (j := 3) (by decide)
        (by simp [wrL]) (by show stack + K + 8 ≠ 0; omega) (by simp [wrL])
      unfold Apart at aW
      rcases h with h | ⟨r, hr', hin⟩ | h | h | h
      · rw [inRange_iff (by omega), e] at h; omega
      · have hr0' : r.2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
        have hrn : NoWrap r.1 r.2 := (STHLv.blks_live hh r hr' hr0').1
        have aS := ex_fix hH (List.mem_cons_of_mem _ (List.mem_append_left _ hr')) (r := (sv m, 24))
          (by simp [fixL]) hr0' (by simp)
        exact not_inRange_of_apart aS.symm hpre.sNw hrn hi hin
      · have h0 : size ≠ 0 := fun e => by unfold InRange at h; rw [e] at h; omega
        have ab : Apart (sv m) 24 base size :=
          Sep.ap hpre.wSep (i := 3) (j := 5) (by decide) (by simp [wrL]) (by simp [wrL]) h0
        exact not_inRange_of_apart ab hpre.sNw AllocModel.base_nw hi h
      · rw [inRange_iff (by omega), hW, e] at h; omega
      · have := fix_map hpre hko (sv m, 24) (by simp [fixL]) (X86.Pilot.ADWt.sv_ne_base hpre) i hi
        rw [h] at this; exact absurd this (by decide)
    have hhw : ∀ v ∈ hs, ∀ i < 24, ¬(InRange (fa m 184) 24 (v + BitVec.ofNat 64 i) ∨
        InAny (hBlksOf d.dmem (fa m 184) Hs) (v + BitVec.ofNat 64 i) ∨ InRange base size (v + BitVec.ofNat 64 i) ∨
        InRange (MallocKit.W Kc d) (stack + Kc) (v + BitVec.ofNat 64 i) ∨
        d.dmem.get? (v + BitVec.ofNat 64 i) = none) := fun v hv i hi => by
      rcases hhd v hv with rfl | ⟨o', rfl, a1, a2, a3⟩
      · exact hsv i hi
      · have e := faI_nat hpre (o := o') (i := i) (by omega)
        exact hwin _ (by omega) (by omega) (by omega)
    have hAn : ∀ r ∈ blkR d.dmem (fa m o) 16 :: hBlksOf d.dmem (fa m 184) Hs, NoWrap r.1 r.2 := fun r hr => by
      by_cases h0 : r.2 = 0
      · rw [h0]; unfold NoWrap; have := r.1.isLt; omega
      rcases List.mem_cons.mp hr with rfl | hr
      · exact blk_nw hev
      · exact (STHLv.blks_live hh r hr h0).1
    have hsub : ∀ q, ¬InAny (blkR d.dmem (fa m o) 16 :: hBlksOf d.dmem (fa m 184) Hs) q →
        ¬InAny (hBlksOf d.dmem (fa m 184) Hs) q := fun q h ⟨r, hr, hin⟩ =>
      h ⟨r, List.mem_cons_of_mem _ hr, hin⟩
    refine (heap_push hpre hH hko (fun v hv o' ho'' => hP4.word fun i hi => ?_) (fun q h hq => hP5.2.1 q (hsub q h) hq)
      (fun q hq h => hL3 q hq (hsub q h)) hAn (fun r hr h0 => by rw [List.mem_singleton] at hr; subst hr; exact hc h0)
      (fun r hr i hi => hP3 r hr i hi) ?_ fun r hr h0 =>
        ⟨(hL2 r hr h0).1, (hL2 r hr h0).2.2.1, (hL2 r hr h0).2.2.2⟩).1
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hhw v hv _ (by omega)
    · have := hP2
      unfold ADCallees.Sep at this ⊢
      exact (List.pairwise_cons.mp this).2
  · -- The extra block `c`.
    obtain ⟨hcm, hcn⟩ := hc h0
    have hcn' := hcn
    unfold NoWrap at hcn'
    have hsE := hH.sep
    unfold ADCallees.Sep at hsE
    have hsE' := hsE.sublist ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
    have hcb := (List.pairwise_append.mp hsE').2.2
    have aW := ex_fix hH (List.mem_append_right _ (List.mem_singleton_self c)) (r := (W K m, stack + K + 8))
      (by simp [fixL]) h0 (by show stack + K + 8 ≠ 0; omega)
    unfold Apart at aW
    dsimp only at aW
    have hnA : ∀ i < c.2, ¬InAny (hBlksOf d.dmem (fa m 184) Hs) (c.1 + BitVec.ofNat 64 i) :=
      fun i hi ⟨r, hr', hin⟩ => by
      have hr0' : r.2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
      have hrn : NoWrap r.1 r.2 := (STHLv.blks_live hh r hr' hr0').1
      have := hcb r (List.mem_cons_of_mem _ hr') c (List.mem_singleton_self c) hr0' h0
      exact not_inRange_of_apart this.symm hcn hrn hi hin
    refine ⟨fun i hi => hP4 _ fun h => ?_, ?_⟩
    · have e : (c.1 + BitVec.ofNat 64 i).toNat = c.1.toNat + i := toNat_add_ofNat _ _ (by omega)
      rcases h with h | h | h | h | h
      · rw [inRange_iff (by omega), e] at h; omega
      · exact hnA i hi h
      · have h0' : size ≠ 0 := fun e => by unfold InRange at h; rw [e] at h; omega
        have ab := ex_fix hH (List.mem_append_right _ (List.mem_singleton_self c)) (r := (base, size))
          (by simp [fixL]) h0 h0'
        exact not_inRange_of_apart ab hcn AllocModel.base_nw hi h
      · rw [inRange_iff (by omega), hW, e] at h; omega
      · have := hcm i hi; rw [h] at this; exact absurd this (by decide)
    · have h1' := hcm 0 (by omega)
      have h2' := hnA 0 (by omega)
      rw [BitVec.add_zero] at h1' h2'
      exact hL3 _ h1' h2'

end

end

end X86.Pilot.ADX

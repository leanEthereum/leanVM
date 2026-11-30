module

public import X86.Pilot.NodeAggChild28

/-!
# `Node::__aggregate_with`: the children's loop, the memory after the sums' copy

`X663`: what 653 to 663 change: `n` elements of the sums' block past its length (the copy's destination) and the
stack below `G`. `T663`: 653's memory `d0` and such a change to `d2`, data kept. Its consequences: the registry kept
(`lv`), the frame words (`kw`), `MK` (`mkw`), `VP` (`vpT`), the vectors at 280 and 336 (`s280T`, `s336T`), the
separation (`sepT`), the sums' bytes below the length (`low`).
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

/-- **What 653 to 663 change**: `n` elements past the sums' length, the stack below `G`. -/
def X663 (K : Nat) (m : MachineData) (d : DataMem) (n : Nat) (q : BitVec 64) : Prop :=
  InRange (ptrAt d (fa m 280) + BitVec.ofNat 64 (16 * lenAt d (fa m 280))) (16 * n) q ∨
    ((W K m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat)

/-- **653's memory `d0` and the change to `d2`.** -/
structure T663 (F : Fns) (K : Nat) (m : MachineData) (i : Nat) (d0 d2 : DataMem) (n : Nat) : Prop where
  hi : i < nCh m
  hk0 : Kept m.dmem d0
  mem : MKw F m d0
  vp : VP F m d0 (i + 1)
  s280 : NewVec m d0 (fa m 280) 16
  room : lenAt d0 (fa m 280) + n ≤ capAt d0 (fa m 280)
  hn : n ≠ 0
  s336 : NewVec m d0 (fa m 336) 16
  sep : VSw m d0 (i + 1) [blkR d0 (fa m 336) 16]
  hf : SameOutside d0 d2 (X663 K m d0 n)
  hk : Kept d0 d2

namespace T663
variable {i : Nat} {d0 d2 : DataMem} {n : Nat}

omit [XHost] in
theorem c0 (h : T663 F K m i d0 d2 n) : capAt d0 (fa m 280) ≠ 0 := by have := h.room; have := h.hn; omega

omit [XHost] in
/-- The copy's destination is in the sums' block. -/
theorem dst_in (h : T663 F K m i d0 d2 n) {q : BitVec 64}
    (hq : InRange (ptrAt d0 (fa m 280) + BitVec.ofNat 64 (16 * lenAt d0 (fa m 280))) (16 * n) q) :
    InRange (ptrAt d0 (fa m 280)) (blkAt d0 (fa m 280) 16) q := by
  have hc := h.c0
  obtain ⟨-, -, -, o4, -, -⟩ := h.s280.1.own hc
  have hr := h.room
  have hn := h.hn
  unfold NoWrap at o4
  unfold blkAt; rw [ite_eq_right hc]
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hq
  rw [inRange_iff o4]
  omega

/-- **A byte of the change**: entry data below `G`, or not entry data in the sums' block. -/
theorem cls (hpre : Pre K Kc F m) (h : T663 F K m i d0 d2 n) {q : BitVec 64} (hq : X663 K m d0 n q) :
    ((m.dmem.get? q).isSome ∧ q.toNat < (G m).toNat) ∨
      (m.dmem.get? q = none ∧ InRange (ptrAt d0 (fa m 280)) (blkAt d0 (fa m 280) 16) q) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  rcases hq with hq | ⟨a, b⟩
  · have hin := h.dst_in hq
    exact .inr ⟨in_blk (P := fun q => m.dmem.get? q = none) (newBlk_fr h.s280.2) hin, hin⟩
  · exact .inl ⟨win_some hpre a (by omega), b⟩

theorem out (hpre : Pre K Kc F m) (h : T663 F K m i d0 d2 n) :
    OutMK (fun _ => False) m d0 (word d0 (fa m 312)) (word d0 (fa m 560)) (word d0 (fa m 104)) (X663 K m d0 n) :=
  fun q hq => by
  rcases h.cls hpre hq with ⟨h0, hl⟩ | ⟨h0, hin⟩
  · exact .inl ⟨h0, .inl hl⟩
  · refine .inr (.inr ⟨h0, fun r hr hr0 hq' => ?_⟩)
    have hb0 : blkAt d0 (fa m 280) 16 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
    have M0 := h.mem
    exact ap_out ((h.sep : VSepX _ _ _ _ _ _ _).2 r hr _ (by simp [vsBlks]) hb0 hr0) (blkR_nw h.s280.1)
      (mk_fr M0 r hr hr0).2.2 hin hq'

/-- **A range new since the entry, apart from the sums' block**, misses the change. -/
theorem miss (hpre : Pre K Kc F m) (h : T663 F K m i d0 d2 n) {p : BitVec 64} {k : Nat}
    (hfr : ∀ j < k, m.dmem.get? (p + BitVec.ofNat 64 j) = none) (hnw : NoWrap p k)
    (hsr : SR (p, k) (blkR d0 (fa m 280) 16)) : ∀ q, InRange p k q → ¬X663 K m d0 n q := fun q hin hq => by
  have hk0 : k ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
  rcases h.cls hpre hq with ⟨h0, -⟩ | ⟨-, hb⟩
  · rw [in_blk (P := fun q => m.dmem.get? q = none) hfr hin] at h0; exact absurd h0 (by decide)
  · have hb0 : blkAt d0 (fa m 280) 16 ≠ 0 := fun e => by unfold InRange at hb; rw [e] at hb; omega
    exact ap_out (hsr hk0 hb0) hnw (blkR_nw h.s280.1) hin hb

/-- **The registry kept.** -/
theorem lv (hpre : Pre K Kc F m) (h : T663 F K m i d0 d2 n) : ∀ q, live d2 q = live d0 q :=
  live_eq h.hf fun j hj hx => by
    rcases h.cls hpre hx with ⟨-, hl⟩ | ⟨-, hin⟩
    · obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
      have hwG := hpre.stk.wG
      have bnw := AllocModel.base_nw
      unfold Apart at hwG; unfold NoWrap at bnw
      rcases hx with hx | ⟨a, -⟩
      · have hin := h.dst_in hx
        have hc := h.c0
        obtain ⟨-, -, -, o4, o5, -⟩ := h.s280.1.own hc
        unfold blkAt at hin; rw [ite_eq_right hc] at hin
        exact ap_out o5 o4 AllocModel.base_nw hin (inR AllocModel.base_nw hj)
      · rw [toNat_add_ofNat _ _ (by omega)] at a hl; omega
    · have hc := h.c0
      obtain ⟨-, -, -, o4, o5, -⟩ := h.s280.1.own hc
      unfold blkAt at hin; rw [ite_eq_right hc] at hin
      exact ap_out o5 o4 AllocModel.base_nw hin (inR AllocModel.base_nw hj)

/-- A frame word kept. -/
theorem kw (hpre : Pre K Kc F m) (h : T663 F K m i d0 d2 n) {o : Nat} (ho : o + 8 ≤ 1376) :
    word d2 (fa m o) = word d0 (fa m o) :=
  fwordN hpre h.hk0 (h.out hpre) h.hf ho fun _ _ hb => hb

theorem hdr (hpre : Pre K Kc F m) (h : T663 F K m i d0 d2 n) {o : Nat} (ho : o + 24 ≤ 1376) :
    HdrEq d0 (fa m o) d2 (fa m o) :=
  hdr_eqX h.hf fun j hj => by rw [fa_add]; exact fbyteN hpre h.hk0 (h.out hpre) (o := o + j) (by omega) id

theorem mkw (hpre : Pre K Kc F m) (h : T663 F K m i d0 d2 n) :
    MKw F m d2 ∧ mkBlks m d2 (word d0 (fa m 312)) (word d0 (fa m 560)) (word d0 (fa m 104)) =
      mkBlks m d0 (word d0 (fa m 312)) (word d0 (fa m 560)) (word d0 (fa m 104)) := by
  obtain ⟨M', E⟩ := mk_keepN hpre (fun _ h => h.elim) h.mem h.hk0 (h.out hpre) h.hf fun q _ _ => h.lv hpre q
  refine ⟨?_, E⟩
  show MK F m d2 (word d2 (fa m 312)) (word d2 (fa m 560)) (word d2 (fa m 104))
  rw [h.kw hpre (o := 312) (by omega), h.kw hpre (o := 560) (by omega), h.kw hpre (o := 104) (by omega)]
  exact M'

theorem vpT (hpre : Pre K Kc F m) (h : T663 F K m i d0 d2 n) :
    VP F m d2 (i + 1) ∧ ptrAt d2 (fa m 192) = ptrAt d0 (fa m 192) ∧ ptrAt d2 (fa m 256) = ptrAt d0 (fa m 256) ∧
      ∀ j < i + 1, blkR d2 (cSlot m d2 j 40) 16 = blkR d0 (cSlot m d0 j 40) 16 := by
  have V := h.vp
  have hi := h.hi
  have S := sep280 (h.sep : VSepX _ _ _ _ _ _ _).1
  refine vp_keepS V (by omega) h.hf (fun o ho => fbyteN hpre h.hk0 (h.out hpre) (by unfold VPW at ho; omega) id)
    (fun hn q hq => ?_) (fun hn q hq => ?_) (fun j hj q hq => ?_) fun q _ _ => h.lv hpre q
  · have b := V.pblk hn
    exact h.miss hpre b.fr b.nw S.2.1 q hq
  · have b := V.cblk hn
    exact h.miss hpre b.fr b.nw S.2.2.1 q hq
  · obtain ⟨hD, hN⟩ := V.car j hj
    by_cases h0 : capAt d0 (cSlot m d0 j 40) = 0
    · unfold blkAt at hq; rw [ite_eq_left h0] at hq; unfold InRange at hq; omega
    · have hfr := newBlk_fr hN
      have hs := S.2.2.2 j hj
      have e : blkAt d0 (cSlot m d0 j 40) 16 = capAt d0 (cSlot m d0 j 40) * 16 := by
        unfold blkAt; rw [ite_eq_right h0]
      simp only [blkR, e] at hfr hs
      rw [e] at hq
      exact h.miss hpre hfr (hD.1.own h0).2.2.2.1 hs q hq

theorem s280T (hpre : Pre K Kc F m) (h : T663 F K m i d0 d2 n) :
    NewVec m d2 (fa m 280) 16 ∧ HdrEq d0 (fa m 280) d2 (fa m 280) := by
  have hH := h.hdr hpre (o := 280) (by omega)
  have N := h.s280
  exact ⟨⟨vec_move N.1 hH h.hk (fun _ => h.lv hpre _) (fun h0 => (N.1.own h0).2.2.2.2.2),
    by rw [blkR_move hH]; exact N.2⟩, hH⟩

theorem s336T (hpre : Pre K Kc F m) (h : T663 F K m i d0 d2 n) :
    NewVec m d2 (fa m 336) 16 ∧ blkR d2 (fa m 336) 16 = blkR d0 (fa m 336) 16 ∧
      vecV d2 (fa m 336) = vecV d0 (fa m 336) := by
  have hH := h.hdr hpre (o := 336) (by omega)
  have N := h.s336
  have S := sep280 (h.sep : VSepX _ _ _ _ _ _ _).1
  have hx : ∀ q, InRange (ptrAt d0 (fa m 336)) (blkAt d0 (fa m 336) 16) q → ¬X663 K m d0 n q := fun q hq => by
    by_cases h0 : capAt d0 (fa m 336) = 0
    · unfold blkAt at hq; rw [ite_eq_left h0] at hq; unfold InRange at hq; omega
    · have hfr := newBlk_fr N.2
      have hs := S.1
      have e : blkAt d0 (fa m 336) 16 = capAt d0 (fa m 336) * 16 := by unfold blkAt; rw [ite_eq_right h0]
      simp only [blkR, e] at hfr hs
      rw [e] at hq
      exact h.miss hpre hfr (N.1.own h0).2.2.2.1 hs q hq
  exact ⟨⟨vec_move N.1 hH h.hk (fun _ => h.lv hpre _) (fun h0 => (N.1.own h0).2.2.2.2.2),
    by rw [blkR_move hH]; exact N.2⟩, blkR_move hH, vecV_keepX h.hf N.1 hH hx⟩

theorem sepT (hpre : Pre K Kc F m) (h : T663 F K m i d0 d2 n) : VSw m d2 (i + 1) [blkR d2 (fa m 336) 16] := by
  obtain ⟨-, EM⟩ := h.mkw hpre
  obtain ⟨-, p192, p256, eC⟩ := h.vpT hpre
  have e280 := blkR_move (e := 16) (h.s280T hpre).2
  have e336 := (h.s336T hpre).2.1
  have hcars : ((List.range (i + 1)).map fun j => blkR d2 (cSlot m d2 j 40) 16) =
      (List.range (i + 1)).map fun j => blkR d0 (cSlot m d0 j 40) 16 :=
    List.map_congr_left fun j hj => eC j (List.mem_range.mp hj)
  have hS0 : VSepX m d0 (word d0 (fa m 312)) (word d0 (fa m 560)) (word d0 (fa m 104)) (i + 1)
      [blkR d0 (fa m 336) 16] := h.sep
  show VSepX m d2 (word d2 (fa m 312)) (word d2 (fa m 560)) (word d2 (fa m 104)) (i + 1) [blkR d2 (fa m 336) 16]
  rw [h.kw hpre (o := 312) (by omega), h.kw hpre (o := 560) (by omega), h.kw hpre (o := 104) (by omega)]
  unfold VSepX vsBlks at hS0 ⊢
  rw [EM, p192, p256, hcars, e336, e280]
  exact hS0

/-- The sums' bytes below the length kept. -/
theorem low (hpre : Pre K Kc F m) (h : T663 F K m i d0 d2 n) :
    ∀ u < 16 * lenAt d0 (fa m 280), d2.get? (ptrAt d0 (fa m 280) + BitVec.ofNat 64 u) =
      d0.get? (ptrAt d0 (fa m 280) + BitVec.ofNat 64 u) := fun u hu => h.hf _ fun hx => by
  have hc := h.c0
  obtain ⟨-, -, -, o4, -, -⟩ := h.s280.1.own hc
  have hr := h.room
  have hn := h.hn
  have hle := h.s280.1.le
  unfold NoWrap at o4
  rcases h.cls hpre hx with ⟨h0, -⟩ | -
  · have := in_blk (P := fun q => m.dmem.get? q = none) (newBlk_fr h.s280.2)
      (inBlk h.s280.1 hc (t := u) (by omega))
    rw [this] at h0; exact absurd h0 (by decide)
  · rcases hx with hx | ⟨a, b⟩
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)] at hx
      omega
    · have := in_blk (P := fun q => m.dmem.get? q = none) (newBlk_fr h.s280.2)
        (inBlk h.s280.1 hc (t := u) (by omega))
      obtain ⟨h1, h2, h3, hw, hg, hs, hr', h8⟩ := geo hpre
      have := win_some hpre a (by omega)
      rw [‹m.dmem.get? _ = none›] at this; exact absurd this (by decide)

end T663

end

end X86.Pilot.NodeAggChild

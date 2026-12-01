module

public import X86.Pilot.NodeAggChildFin
public import X86.Pilot.NodeAggWalksChild
public import X86.Code.F.Node_aggregate_with_457a6d33
public import X86.Sym

/-!
# `Node::__aggregate_with`: the children's loop, `spec_extend_with` of the sums (the change)

`SewX`: what `spec_extend_with(280, n, 0)` may change, over the node's names (the sums' header, the old and new blocks,
the registry, the stack below `G`). `sewX_cls`: each such byte is entry data in the window or the header (`OkG B280`),
the registry's, or not entry data and in the old block or not data memory before the call. From it: the change is
outside `MK` (`sewX_out`), misses a range new since the entry apart from the old block (`sewX_miss`), is `body_new`'s
condition (`sewX_body`); the registry kept at entry data (`sew_lvE`) and at data outside the change (`sew_lvR`);
a range apart from the old block is apart from the new one (`sr_new`).
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

/-- The sums' header's offsets. -/
def B280 (o : Nat) : Prop := 280 ≤ o ∧ o < 304

theorem b280_free : ∀ o, B280 o → MKFree o := fun o h => by unfold B280 at h; unfold MKFree; omega

variable [XHostV] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

/-- **What `spec_extend_with` of the sums may change**: their header, their old block (`d1`'s) and new one (`d2`'s),
the registry, the stack below `G`. -/
def SewX (K : Nat) (m : MachineData) (d1 d2 : DataMem) (q : BitVec 64) : Prop :=
  InRange (fa m 280) 24 q ∨ InRange (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) q ∨
    InRange (ptrAt d2 (fa m 280)) (capAt d2 (fa m 280) * 16) q ∨ InRange base size q ∨
    ((W K m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat)

omit [XHostV] [AllocModel] in
theorem none_of_kept {d d' : DataMem} (hk : Kept d d') {q : BitVec 64} (h : d'.get? q = none) : d.get? q = none := by
  cases e : d.get? q with
  | none => rfl
  | some _ => have := hk q (by rw [e]; rfl); rw [h] at this; exact absurd this (by decide)

/-- **A byte `spec_extend_with` may change**: entry data in the window or the header, the registry's, or not entry
data and in the old block or not data memory before the call. -/
theorem sewX_cls (hpre : Pre K Kc F m) {d1 d2 : DataMem} (hk1 : Kept m.dmem d1)
    (hN : NewBlk m.dmem 0 0 (blkR d1 (fa m 280) 16))
    (hR : NewBlk d1 (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) (ptrAt d2 (fa m 280), capAt d2 (fa m 280) * 16))
    {q : BitVec 64} (hq : SewX K m d1 d2 q) :
    ((m.dmem.get? q).isSome ∧ OkG B280 m q) ∨ InRange base size q ∨
      (m.dmem.get? q = none ∧ (InRange (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) q ∨ d1.get? q = none)) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hq0 : ∀ {q}, InRange (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) q → m.dmem.get? q = none :=
    fun hq => in_blk (P := fun q => m.dmem.get? q = none) (newBlk_fr hN) hq
  rcases hq with h | h | h | h | ⟨a, b⟩
  · refine .inl (in_blk (P := fun q => (m.dmem.get? q).isSome ∧ OkG B280 m q) (fun t ht => ?_) h)
    rw [fa_add]
    have e := fa_nat hpre (o := 280 + t) (by omega)
    refine ⟨fr_some hpre (Kept.refl _) (by omega), .inr ⟨by omega, ?_⟩⟩
    rw [e]; unfold B280; omega
  · exact .inr (.inr ⟨hq0 h, .inl h⟩)
  · by_cases ho : InRange (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) q
    · exact .inr (.inr ⟨hq0 ho, .inl ho⟩)
    · have hd : d1.get? q = none :=
        in_blk (P := fun q => ¬InRange (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) q → d1.get? q = none) hR h ho
      exact .inr (.inr ⟨none_of_kept hk1 hd, .inr hd⟩)
  · exact .inr (.inl h)
  · exact .inl ⟨win_some hpre a (by omega), .inl b⟩

/-- **The change is outside `MK`**, its blocks apart from the old block. -/
theorem sewX_out (hpre : Pre K Kc F m) {d1 d2 : DataMem} (hk1 : Kept m.dmem d1)
    (hN : NewBlk m.dmem 0 0 (blkR d1 (fa m 280) 16))
    (hR : NewBlk d1 (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) (ptrAt d2 (fa m 280), capAt d2 (fa m 280) * 16))
    (hV : VecAt d1 (fa m 280) 16) {L P S : BitVec 64} (hM : MK F m d1 L P S)
    (hap : ∀ r ∈ mkBlks m d1 L P S, SR (blkR d1 (fa m 280) 16) r) :
    OutMK B280 m d1 L P S (SewX K m d1 d2) := fun q hq => by
  rcases sewX_cls hpre hk1 hN hR hq with h | h | ⟨h0, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨h0, fun r hr hr0 hin => ?_⟩)
    rcases h with h | h
    · have hb0 : blkAt d1 (fa m 280) 16 ≠ 0 := fun e => by unfold InRange at h; rw [e] at h; omega
      exact ap_out (hap r hr hb0 hr0) (blkR_nw hV) (mk_fr hM r hr hr0).2.2 h hin
    · have := in_blk (P := fun q => (d1.get? q).isSome) (mk_map hM r hr hr0) hin
      rw [h] at this
      exact absurd this (by decide)

/-- **A range new since the entry, apart from the old block**, misses the change. -/
theorem sewX_miss (hpre : Pre K Kc F m) {d1 d2 : DataMem} (hk1 : Kept m.dmem d1)
    (hN : NewBlk m.dmem 0 0 (blkR d1 (fa m 280) 16))
    (hR : NewBlk d1 (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) (ptrAt d2 (fa m 280), capAt d2 (fa m 280) * 16))
    (hV : VecAt d1 (fa m 280) 16) {p : BitVec 64} {n : Nat} (hmap : Mapped d1 p n)
    (hfr : ∀ i < n, m.dmem.get? (p + BitVec.ofNat 64 i) = none) (hag : Apart p n base size) (hnw : NoWrap p n)
    (hsr : SR (p, n) (blkR d1 (fa m 280) 16)) : ∀ q, InRange p n q → ¬SewX K m d1 d2 q := fun q hin hq => by
  have hn0 : n ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
  rcases sewX_cls hpre hk1 hN hR hq with ⟨h, -⟩ | h | ⟨-, h | h⟩
  · rw [in_blk (P := fun q => m.dmem.get? q = none) hfr hin] at h; exact absurd h (by decide)
  · exact ap_out hag hnw AllocModel.base_nw hin h
  · have hb0 : blkAt d1 (fa m 280) 16 ≠ 0 := fun e => by unfold InRange at h; rw [e] at h; omega
    exact ap_out (hsr hn0 hb0) hnw (blkR_nw hV) hin h
  · have := in_blk (P := fun q => (d1.get? q).isSome) hmap hin
    rw [h] at this
    exact absurd this (by decide)

/-- **The change is `body_new`'s condition.** -/
theorem sewX_body (hpre : Pre K Kc F m) {d1 d2 : DataMem} (hk1 : Kept m.dmem d1)
    (hN : NewBlk m.dmem 0 0 (blkR d1 (fa m 280) 16))
    (hR : NewBlk d1 (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) (ptrAt d2 (fa m 280), capAt d2 (fa m 280) * 16)) :
    ∀ q, SewX K m d1 d2 q → ((W K m).toNat ≤ q.toNat ∧ q.toNat < (SA m).toNat) ∨ InRange base size q ∨
      m.dmem.get? q = none := fun q hq => by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have e := fa_nat hpre (o := 280) (by omega)
  rcases hq with h | h | h | h | ⟨a, b⟩
  · rw [inRange_iff (by omega), e] at h
    exact .inl ⟨by omega, by omega⟩
  · exact .inr (.inr (in_blk (P := fun q => m.dmem.get? q = none) (newBlk_fr hN) h))
  · by_cases ho : InRange (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) q
    · exact .inr (.inr (in_blk (P := fun q => m.dmem.get? q = none) (newBlk_fr hN) ho))
    · exact .inr (.inr (none_of_kept hk1 (in_blk (P := fun q =>
        ¬InRange (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) q → d1.get? q = none) hR h ho)))
  · exact .inr (.inl h)
  · exact .inl ⟨a, by omega⟩

omit [XHostV] in
/-- **The registry kept at entry data**, from `SewPost`'s (`hLK`): neither block's first byte is entry data. -/
theorem sew_lvE {d1 d2 : DataMem} (hk1 : Kept m.dmem d1) (hN : NewBlk m.dmem 0 0 (blkR d1 (fa m 280) 16))
    (hR : NewBlk d1 (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) (ptrAt d2 (fa m 280), capAt d2 (fa m 280) * 16))
    (hc2 : capAt d2 (fa m 280) ≠ 0)
    (hLK : ∀ q, (capAt d1 (fa m 280) ≠ 0 → q ≠ ptrAt d1 (fa m 280)) → q ≠ ptrAt d2 (fa m 280) →
      live d2 q = live d1 q) :
    ∀ q, (m.dmem.get? q).isSome → live d2 q = live d1 q := fun q hq => by
  have hold : ∀ {x}, InRange (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) x → m.dmem.get? x = none :=
    fun hx => in_blk (P := fun q => m.dmem.get? q = none) (newBlk_fr hN) hx
  refine hLK q (fun hc e => ?_) (fun e => ?_)
  · have h0 : m.dmem.get? (ptrAt d1 (fa m 280) + BitVec.ofNat 64 0) = none :=
      newBlk_fr hN 0 (by show 0 < blkAt d1 (fa m 280) 16; unfold blkAt; rw [ite_eq_right hc]; omega)
    rw [BitVec.add_zero, ← e] at h0
    rw [h0] at hq
    exact absurd hq (by decide)
  · have h0 : ¬InRange (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) (ptrAt d2 (fa m 280) + BitVec.ofNat 64 0) →
        d1.get? (ptrAt d2 (fa m 280) + BitVec.ofNat 64 0) = none := hR 0 (by show 0 < capAt d2 _ * 16; omega)
    rw [BitVec.add_zero, ← e] at h0
    by_cases ho : InRange (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) q
    · rw [hold ho] at hq; exact absurd hq (by decide)
    · rw [none_of_kept hk1 (h0 ho)] at hq; exact absurd hq (by decide)

omit [XHostV] in
/-- **The registry kept at bytes outside the change**, from `SewPost`'s. -/
theorem sew_lvR {d1 d2 : DataMem} (hV : VecAt d1 (fa m 280) 16)
    (hnw2 : NoWrap (ptrAt d2 (fa m 280)) (capAt d2 (fa m 280) * 16)) (hc2 : capAt d2 (fa m 280) ≠ 0)
    (hLK : ∀ q, (capAt d1 (fa m 280) ≠ 0 → q ≠ ptrAt d1 (fa m 280)) → q ≠ ptrAt d2 (fa m 280) →
      live d2 q = live d1 q) :
    ∀ q, ¬SewX K m d1 d2 q → live d2 q = live d1 q := fun q hx => by
  refine hLK q (fun hc e => hx (.inr (.inl ?_))) (fun e => hx (.inr (.inr (.inl ?_))))
  · have := inR (p := ptrAt d1 (fa m 280)) (N := blkAt d1 (fa m 280) 16) (blkR_nw hV) (a := 0)
      (by unfold blkAt; rw [ite_eq_right hc]; omega)
    rw [BitVec.add_zero] at this; rw [e]; exact this
  · have := inR hnw2 (a := 0) (by omega)
    rw [BitVec.add_zero] at this; rw [e]; exact this

omit [XHostV] [AllocModel] in
/-- **A range apart from the old block is apart from the new one**: data memory before the call, the new block's
bytes the old block's or not data memory before. -/
theorem sr_new {d1 : DataMem} {o nb r : BitVec 64 × Nat} (hN : NewBlk d1 o.1 o.2 nb) (hnw : NoWrap nb.1 nb.2)
    (honw : NoWrap o.1 o.2) (hm : r.2 ≠ 0 → Mapped d1 r.1 r.2) (hrw : NoWrap r.1 r.2) (h : SR r o) : SR r nb :=
  fun h1 h2 => (apart_of_out hnw (Nat.pos_of_ne_zero h2) (Nat.pos_of_ne_zero h1) fun i hi hin => by
    have hq := in_blk (P := fun q => ¬InRange o.1 o.2 q → d1.get? q = none) hN hin
    by_cases ho : InRange o.1 o.2 (r.1 + BitVec.ofNat 64 i)
    · have ho0 : o.2 ≠ 0 := fun e => by unfold InRange at ho; rw [e] at ho; omega
      exact ap_out (h h1 ho0) hrw honw (inR hrw hi) ho
    · have := hm h1 i hi
      rw [hq ho] at this
      exact absurd this (by decide)).symm

end

end X86.Pilot.NodeAggChild

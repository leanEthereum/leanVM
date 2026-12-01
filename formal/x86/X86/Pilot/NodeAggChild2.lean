module

public import X86.Pilot.NodeAggChild1

/-!
# `Node::__aggregate_with`: the children's loop, `VS` and `VSepX` through a change

`vs_keepX`: `VS` and its blocks' ranges through a `FreshOut` change missing its frame words (`VSW`). `vs_map`,
`vec_map`: the blocks are mapped (`MapB`), so a fresh block is apart from them (`fresh_apart`) and joins `VSepX`
(`vsepX_cons`).
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

/-- The frame words `VS` reads: 72, the statements' and the deferred claims' headers, the sums'. -/
def VSW (o : Nat) : Prop := (72 ≤ o ∧ o < 80) ∨ (192 ≤ o ∧ o < 216) ∨ (256 ≤ o ∧ o < 304)

/-- Ranges mapped where nonempty. -/
def MapB (d : DataMem) (l : List (BitVec 64 × Nat)) : Prop := ∀ b ∈ l, b.2 ≠ 0 → Mapped d b.1 b.2

variable [XHostV] [AllocModel] {F : Fns} {m : MachineData}

omit [XHostV] in
theorem vec_ptr_some {d : DataMem} {o : BitVec 64} {e : Nat} (hv : VecAt d o e) (he : 0 < e) (h0 : capAt d o ≠ 0) :
    (d.get? (ptrAt d o)).isSome := by
  obtain ⟨-, -, o3, -⟩ := hv.own h0
  have := o3 0 (Nat.pos_of_ne_zero (Nat.mul_ne_zero h0 (by omega)))
  rwa [BitVec.add_zero] at this

omit [XHostV] in
theorem vec_map {d : DataMem} {o : BitVec 64} {e : Nat} (hv : VecAt d o e) : MapB d [blkR d o e] := by
  intro b hb h0
  rw [List.mem_singleton.mp hb] at h0 ⊢
  have hc : capAt d o ≠ 0 := fun e0 => h0 (by simp [blkR, blkAt, e0])
  obtain ⟨-, -, o3, -⟩ := hv.own hc
  simp only [blkR, blkAt, ite_eq_right hc]
  exact o3

omit [XHostV] [AllocModel] in
theorem mapB_append {d : DataMem} {a b : List (BitVec 64 × Nat)} (ha : MapB d a) (hb : MapB d b) :
    MapB d (a ++ b) := fun x hx => (List.mem_append.mp hx).elim (ha x) (hb x)

omit [XHostV] [AllocModel] in
/-- A fresh block is apart from mapped ones. -/
theorem fresh_apart {d : DataMem} {p : BitVec 64} {n : Nat} (hf : ∀ j < n, d.get? (p + BitVec.ofNat 64 j) = none)
    (hnw : NoWrap p n) {l : List (BitVec 64 × Nat)} (hl : MapB d l) :
    ∀ x ∈ l, n ≠ 0 → x.2 ≠ 0 → Apart p n x.1 x.2 := fun x hx h0 h1 =>
  apart_fresh hf (hl x hx h1) hnw (Nat.pos_of_ne_zero h0) (Nat.pos_of_ne_zero h1)

omit [XHostV] [AllocModel] in
/-- A block joins `VSepX`. -/
theorem vsepX_cons {d : DataMem} {L P S : BitVec 64} {i : Nat} {ex : List (BitVec 64 × Nat)}
    (h : VSepX m d L P S i ex) {b : BitVec 64 × Nat}
    (hx : ∀ x ∈ ex ++ vsBlks m d i, b.2 ≠ 0 → x.2 ≠ 0 → Apart b.1 b.2 x.1 x.2)
    (hm : ∀ r ∈ mkBlks m d L P S, b.2 ≠ 0 → r.2 ≠ 0 → Apart b.1 b.2 r.1 r.2) : VSepX m d L P S i (b :: ex) :=
  ⟨.cons hx h.1, fun r hr x hx' => (List.mem_cons.mp hx').elim (fun e => e ▸ hm r hr) (h.2 r hr x)⟩

omit [XHostV] [AllocModel] in
/-- A block leaves `VSepX`. -/
theorem vsepX_tail {d : DataMem} {L P S : BitVec 64} {i : Nat} {ex : List (BitVec 64 × Nat)}
    {b : BitVec 64 × Nat} (h : VSepX m d L P S i (b :: ex)) : VSepX m d L P S i ex :=
  ⟨(List.pairwise_cons.mp h.1).2, fun r hr x hx => h.2 r hr x (List.mem_cons_of_mem _ hx)⟩

omit [XHostV] in
/-- **`VS`'s blocks are mapped.** -/
theorem vs_map {d : DataMem} {i : Nat} (h : VS F m d i) : MapB d (vsBlks m d i) := by
  intro b hb h0
  simp only [vsBlks, List.mem_cons, List.mem_map, List.mem_range] at hb
  rcases hb with rfl | rfl | rfl | ⟨j, hj, rfl⟩
  · exact (h.vp.pblk fun e => h0 (by simp [e])).map
  · exact (h.vp.cblk fun e => h0 (by simp [e])).map
  · exact vec_map h.sv _ (List.mem_singleton_self _) h0
  · exact vec_map (h.vp.car j hj).1.1 _ (List.mem_singleton_self _) h0

omit [XHostV] in
/-- **`VS` through a `FreshOut` change missing its frame words**, its blocks' ranges kept. -/
theorem vs_keepX {d d' : DataMem} {X : BitVec 64 → Prop} {i : Nat} (h : VS F m d i) (hi : i ≤ nCh m)
    (hF : FreshOut m d X) (hf : SameOutside d d' X) (hk : Kept d d')
    (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) (hW : ∀ o, VSW o → ¬X (fa m o)) :
    VS F m d' i ∧ vsBlks m d' i = vsBlks m d i := by
  have hdr : ∀ o, (∀ j < 24, VSW (o + j)) → HdrEq d (fa m o) d' (fa m o) := fun o ho =>
    hdr_eqX hf fun j hj => by rw [fa_add]; exact hW _ (ho j hj)
  have h192 := hdr 192 fun j hj => by unfold VSW; omega
  have h256 := hdr 256 fun j hj => by unfold VSW; omega
  have h280 := hdr 280 fun j hj => by unfold VSW; omega
  have w72 : word d' (fa m 72) = word d (fa m 72) := hf.word fun j hj => by
    rw [fa_add]; exact hW _ (by unfold VSW; omega)
  have p192 : ptrAt d' (fa m 192) = ptrAt d (fa m 192) := h192.2.1
  have p256 : ptrAt d' (fa m 256) = ptrAt d (fa m 256) := h256.2.1
  have eS : ∀ j s, cSlot m d' j s = cSlot m d j s := fun j s => by unfold cSlot; rw [p256]
  have cb : ∀ a, a < 80 * nCh m → ¬X (ptrAt d (fa m 256) + BitVec.ofNat 64 a) := fun a ha =>
    have hb := h.vp.cblk (by omega)
    blk_missB hF hb (inR hb.nw ha)
  have pb : ∀ a, a < 32 * nCh m → ¬X (ptrAt d (fa m 192) + BitVec.ofNat 64 a) := fun a ha =>
    have hb := h.vp.pblk (by omega)
    blk_missB hF hb (inR hb.nw ha)
  have sH : ∀ j < i, HdrEq d (cSlot m d j 40) d' (cSlot m d j 40) := fun j hj =>
    hdr_eqX hf fun b hb => by unfold cSlot; rw [add3]; exact cb _ (by omega)
  have hm : ((List.range i).map fun j => blkR d' (cSlot m d' j 40) 16) =
      (List.range i).map fun j => blkR d (cSlot m d j 40) 16 := List.map_congr_left fun j hj => by
    rw [List.mem_range] at hj; rw [eS]; exact blkR_move (sH j hj)
  refine ⟨⟨⟨(capAt_move h192).trans h.vp.pcap, h192.2.2.trans h.vp.plen, fun hn => ?_, fun j hj => ?_,
    (capAt_move h256).trans h.vp.ccap, h256.2.2.trans h.vp.clen, fun hn => ?_, by rw [w72, p256]; exact h.vp.w72,
    fun j hj p hp => ?_, fun j hj => ?_⟩, ?_, ?_, ?_, h.sl⟩, ?_⟩
  · rw [p192]; exact blk_keep (h.vp.pblk hn) hk (hlv _ (blk_some (h.vp.pblk hn) (by omega)))
  · rw [p192, ← h.vp.pv j hj]
    unfold elV
    refine List.map_congr_left fun t ht => ?_
    rw [List.mem_range] at ht
    exact hf.word128 fun b hb => by rw [add3, add3]; exact pb _ (by omega)
  · rw [p256]; exact blk_keep (h.vp.cblk hn) hk (hlv _ (blk_some (h.vp.cblk hn) (by omega)))
  · have hp1 : p.1 ≤ 32 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [eS, ← h.vp.ev j hj p hp]
    exact hf.word fun b hb => by unfold cSlot; rw [add3, add3]; exact cb _ (by omega)
  · obtain ⟨hD, hN⟩ := h.vp.car j hj
    have hH := sH j hj
    rw [eS]
    refine ⟨⟨vec_move hD.1 hH hk (fun h0 => hlv _ (vec_ptr_some hD.1 (by omega) h0))
      (fun h0 => (hD.1.own h0).2.2.2.2.2), (vecV_keepX hf hD.1 hH fun q hq => vec_missX hF hD.1 hN hq).trans hD.2.1,
      ?_⟩, by rw [blkR_move hH]; exact hN⟩
    rw [← hD.2.2]
    exact hf.word128 fun b hb => by
      unfold cSlot
      rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, add3, add3]
      exact cb _ (by omega)
  · exact vec_move h.sv h280 hk (fun h0 => hlv _ (vec_ptr_some h.sv (by omega) h0))
      (fun h0 => (h.sv.own h0).2.2.2.2.2)
  · exact (vecV_keepX hf h.sv h280 fun q hq => vec_missX hF h.sv h.sfr hq).trans h.sc
  · rw [blkR_move h280]; exact h.sfr
  · simp only [vsBlks]
    rw [hm, p192, p256, blkR_move h280]

end

end X86.Pilot.NodeAggChild

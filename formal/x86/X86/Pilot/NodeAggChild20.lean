module

public import X86.Pilot.NodeAggChild19

/-!
# `Node::__aggregate_with`: the children's loop, `VP` through a change missing its words and blocks

`vp_keepS`: the statements and the deferred claims through a change that misses their frame words (`VPW`), their
blocks and the carried points' blocks, the registry kept at data bytes outside it (no `Kept`: the change may free a
block). `sep280`: the sums' block apart from the others of `VSepX`.
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

/-- The frame words `VP` reads: 72, the statements' and the deferred claims' headers. -/
def VPW (o : Nat) : Prop := (72 ≤ o ∧ o < 80) ∨ (192 ≤ o ∧ o < 216) ∨ (256 ≤ o ∧ o < 280)

variable [XHostV] [AllocModel] {F : Fns} {m : MachineData}

omit [XHostV] in
/-- A byte of a nonempty vector's block. -/
theorem inBlk {d : DataMem} {o : BitVec 64} {e t : Nat} (hv : VecAt d o e) (h0 : capAt d o ≠ 0)
    (ht : t < capAt d o * e) : InRange (ptrAt d o) (blkAt d o e) (ptrAt d o + BitVec.ofNat 64 t) := by
  unfold blkAt; rw [ite_eq_right h0]; exact inR (hv.own h0).2.2.2.1 ht

omit [XHostV] in
/-- A block a change misses, the registry kept at its first byte. -/
theorem blk_keepS {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {p : BitVec 64} {n : Nat}
    (b : Blk m d p n) (hn : n ≠ 0) (hx : ∀ q, InRange p n q → ¬X q)
    (hlv : ∀ q, (d.get? q).isSome → ¬X q → live d' q = live d q) : Blk m d' p n := by
  have h0 := inR b.nw (a := 0) (Nat.pos_of_ne_zero hn)
  rw [BitVec.add_zero] at h0
  have hm := b.map 0 (Nat.pos_of_ne_zero hn)
  rw [BitVec.add_zero] at hm
  exact ⟨b.nz, (hlv _ hm (hx _ h0)).trans b.live, mapped_out hf b.map fun i hi => hx _ (inR b.nw hi), b.nw, b.ag,
    b.fr⟩

omit [XHostV] [AllocModel] in
/-- **The sums' block apart from the others** of `VSepX`'s list with one extra block. -/
theorem sep280 {d : DataMem} {x : BitVec 64 × Nat} {k : Nat} (h : Sep ([x] ++ vsBlks m d k)) :
    SR x (blkR d (fa m 280) 16) ∧ SR (ptrAt d (fa m 192), 32 * nCh m) (blkR d (fa m 280) 16) ∧
      SR (ptrAt d (fa m 256), 80 * nCh m) (blkR d (fa m 280) 16) ∧
      ∀ j < k, SR (blkR d (cSlot m d j 40) 16) (blkR d (fa m 280) 16) := by
  have h' : List.Pairwise SR (x :: (ptrAt d (fa m 192), 32 * nCh m) :: (ptrAt d (fa m 256), 80 * nCh m) ::
      blkR d (fa m 280) 16 :: (List.range k).map fun j => blkR d (cSlot m d j 40) 16) := h
  obtain ⟨hx, h1⟩ := List.pairwise_cons.mp h'
  obtain ⟨hP, h2⟩ := List.pairwise_cons.mp h1
  obtain ⟨hC, h3⟩ := List.pairwise_cons.mp h2
  obtain ⟨hS, -⟩ := List.pairwise_cons.mp h3
  refine ⟨hx _ (by simp), hP _ (by simp), hC _ (by simp), fun j hj => sr_symm (hS _ ?_)⟩
  exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩

omit [XHostV] in
/-- **`VP` through a change missing its words and blocks**, the registry kept at data bytes outside the change. -/
theorem vp_keepS {d d' : DataMem} {X : BitVec 64 → Prop} {i : Nat} (hV : VP F m d i) (hi : i ≤ nCh m)
    (hf : SameOutside d d' X) (hW : ∀ o, VPW o → ¬X (fa m o))
    (hP : nCh m ≠ 0 → ∀ q, InRange (ptrAt d (fa m 192)) (32 * nCh m) q → ¬X q)
    (hC : nCh m ≠ 0 → ∀ q, InRange (ptrAt d (fa m 256)) (80 * nCh m) q → ¬X q)
    (hR : ∀ j < i, ∀ q, InRange (ptrAt d (cSlot m d j 40)) (blkAt d (cSlot m d j 40) 16) q → ¬X q)
    (hlv : ∀ q, (d.get? q).isSome → ¬X q → live d' q = live d q) :
    VP F m d' i ∧ ptrAt d' (fa m 192) = ptrAt d (fa m 192) ∧ ptrAt d' (fa m 256) = ptrAt d (fa m 256) ∧
      ∀ j < i, blkR d' (cSlot m d' j 40) 16 = blkR d (cSlot m d j 40) 16 := by
  have hdr : ∀ o, (∀ j < 24, VPW (o + j)) → HdrEq d (fa m o) d' (fa m o) := fun o ho =>
    hdr_eqX hf fun j hj => by rw [fa_add]; exact hW _ (ho j hj)
  have h192 := hdr 192 fun j hj => by unfold VPW; omega
  have h256 := hdr 256 fun j hj => by unfold VPW; omega
  have w72 : word d' (fa m 72) = word d (fa m 72) := hf.word fun j hj => by
    rw [fa_add]; exact hW _ (by unfold VPW; omega)
  have p192 : ptrAt d' (fa m 192) = ptrAt d (fa m 192) := h192.2.1
  have p256 : ptrAt d' (fa m 256) = ptrAt d (fa m 256) := h256.2.1
  have eS : ∀ j s, cSlot m d' j s = cSlot m d j s := fun j s => by unfold cSlot; rw [p256]
  have cb : ∀ a, a < 80 * nCh m → ¬X (ptrAt d (fa m 256) + BitVec.ofNat 64 a) := fun a ha =>
    hC (by omega) _ (inR (hV.cblk (by omega)).nw ha)
  have pb : ∀ a, a < 32 * nCh m → ¬X (ptrAt d (fa m 192) + BitVec.ofNat 64 a) := fun a ha =>
    hP (by omega) _ (inR (hV.pblk (by omega)).nw ha)
  have sH : ∀ j < i, HdrEq d (cSlot m d j 40) d' (cSlot m d j 40) := fun j hj =>
    hdr_eqX hf fun b hb => by unfold cSlot; rw [add3]; exact cb _ (by omega)
  refine ⟨⟨(capAt_move h192).trans hV.pcap, h192.2.2.trans hV.plen, fun hn => ?_, fun j hj => ?_,
    (capAt_move h256).trans hV.ccap, h256.2.2.trans hV.clen, fun hn => ?_, by rw [w72, p256]; exact hV.w72,
    fun j hj p hp => ?_, fun j hj => ?_⟩, p192, p256, fun j hj => by rw [eS]; exact blkR_move (sH j hj)⟩
  · rw [p192]; exact blk_keepS hf (hV.pblk hn) (by omega) (hP hn) hlv
  · rw [p192, ← hV.pv j hj]
    unfold elV
    refine List.map_congr_left fun t ht => ?_
    rw [List.mem_range] at ht
    exact hf.word128 fun b hb => by rw [add3, add3]; exact pb _ (by omega)
  · rw [p256]; exact blk_keepS hf (hV.cblk hn) (by omega) (hC hn) hlv
  · have hp1 : p.1 ≤ 32 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    rw [eS, ← hV.ev j hj p hp]
    exact hf.word fun b hb => by unfold cSlot; rw [add3, add3]; exact cb _ (by omega)
  · obtain ⟨hD, hN⟩ := hV.car j hj
    have hH := sH j hj
    have hx := hR j hj
    rw [eS]
    refine ⟨⟨vec_moveM hD.1 hH (fun h0 => mapped_out hf (hD.1.own h0).2.2.1 fun t ht => hx _ (inBlk hD.1 h0 ht))
      (fun h0 => by
        have := inBlk hD.1 h0 (t := 0) (Nat.pos_of_ne_zero (Nat.mul_ne_zero h0 (by omega)))
        rw [BitVec.add_zero] at this
        exact hlv _ (vec_ptr_some hD.1 (by omega) h0) (hx _ this))
      (fun h0 => (hD.1.own h0).2.2.2.2.2), (vecV_keepX hf hD.1 hH hx).trans hD.2.1, ?_⟩,
      by rw [blkR_move hH]; exact hN⟩
    rw [← hD.2.2]
    exact hf.word128 fun b hb => by
      unfold cSlot
      rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, add3, add3]
      exact cb _ (by omega)

end

end X86.Pilot.NodeAggChild

module

public import X86.Pilot.NodeAggChild15

/-!
# `Node::__aggregate_with`: the children's loop, the memory after 595 to 647's walks

From `W631`: `VP` of `i + 1` (`W631.vp`), the separation of `i + 1` with the sums' block (`W631.vsep`: the carried
claim's block joins the children's list, a permutation of 595's), and `fin631` (`M631`).
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

namespace W631
variable {i : Nat} {d0 d : DataMem}

theorem pv (hpre : Pre K Kc F m) (h : W631 F m i d0 d) {j : Nat} (hj : j < i + 1) :
    elV d (PushKit.ptrAt d (fa m 192) + BitVec.ofNat 64 (32 * j)) 2 = (pisM F m).getD j [] := by
  rw [h.p192 hpre]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
  · refine (elV_sameB (d := d0) (d' := d) fun u hu => ?_).trans (h.V.vp.pv j hj)
    rw [add3]; exact h.sk hpre hj (by omega) (by omega)
  · rw [← h.st]
    exact elV2_words (p' := PushKit.ptrAt d0 (fa m 192) + BitVec.ofNat 64 (32 * j)) (p := fa m 928) h.sP

theorem ev (hpre : Pre K Kc F m) (h : W631 F m i d0 d) {j : Nat} (hj : j < i + 1) :
    WordsAt d (cSlot m d j 0) [(0, 0), (8, 8), (16, 0), (24, 0), (32, 0)] := by
  rw [h.cs hpre]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
  · intro p hp
    have h32 : p.1 ≤ 32 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide
    exact (h.ckw hpre hj (s := 0) (o := p.1) (by omega)).trans (h.V.vp.ev j hj p hp)
  · exact h.sE

/-- **`VP` of `i + 1`.** -/
theorem vp (hpre : Pre K Kc F m) (h : W631 F m i d0 d) : VP F m d (i + 1) := by
  have hi := h.hi
  have hn16 := nch_le hpre
  have hV0 := h.V.vp
  have pb := hV0.pblk (by omega)
  have cb := hV0.cblk (by omega)
  have c192 : capAt d (fa m 192) = capAt d0 (fa m 192) := by
    unfold capAt; rw [h.kw hpre (o := 192) (by omega) (fun t _ => by unfold B631; omega)]
  have c256 : capAt d (fa m 256) = capAt d0 (fa m 256) := by
    unfold capAt; rw [h.kw hpre (o := 256) (by omega) (fun t _ => by unfold B631; omega)]
  refine ⟨c192.trans hV0.pcap, ?_, fun _ => by rw [h.p192 hpre]; exact blk_keep pb h.hk (h.lv _),
    fun j hj => h.pv hpre hj, c256.trans hV0.ccap, ?_, fun _ => by rw [h.p256 hpre]; exact blk_keep cb h.hk (h.lv _),
    h.w72.trans (h.p256 hpre).symm, fun j hj => h.ev hpre hj, fun j hj => by rw [h.cs hpre]; exact (h.car hpre hj).1⟩
  · unfold lenAt; rw [fa_add, show 192 + 16 = 208 from rfl, h.w208, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_only [hi, hn16])
  · unfold lenAt; rw [fa_add, show 256 + 16 = 272 from rfl, h.w272, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega_only [hi, hn16])

/-- The sums' vector at 280 kept. -/
theorem s280 (hpre : Pre K Kc F m) (h : W631 F m i d0 d) :
    VecAt d (fa m 280) 16 ∧ blkR d (fa m 280) 16 = blkR d0 (fa m 280) 16 ∧ vecV d (fa m 280) = vecV d0 (fa m 280) :=
  vecB_keep h.V.sv (fun j hj => by rw [fa_add]; exact h.kb hpre (o := 280 + j) (by omega) (by unfold B631; omega))
    h.hk h.lv (fun q hq => h.miss hpre _ (.inr (.inr (.inl rfl))) h.V.sfr (blkR_nw h.V.sv) q hq)

/-- The carried claim's sums at 336 kept. -/
theorem s336 (hpre : Pre K Kc F m) (h : W631 F m i d0 d) :
    VecAt d (fa m 336) 16 ∧ blkR d (fa m 336) 16 = blkR d0 (fa m 336) 16 ∧ vecV d (fa m 336) = vecV d0 (fa m 336) :=
  vecB_keep h.N.1 (fun j hj => by rw [fa_add]; exact h.kb hpre (o := 336 + j) (by omega) (by unfold B631; omega))
    h.hk h.lv (fun q hq => h.miss hpre _ (.inr (.inl rfl)) h.N.2 (blkR_nw h.N.1) q hq)

/-- The children's blocks after the walks: 595's and the carried claim's block. -/
theorem vsE (hpre : Pre K Kc F m) (h : W631 F m i d0 d) :
    vsBlks m d (i + 1) = vsBlks m d0 i ++ [blkR d0 (fa m 384) 16] := by
  have hmap : ((List.range i).map fun j => blkR d (cSlot m d j 40) 16) =
      (List.range i).map fun j => blkR d0 (cSlot m d0 j 40) 16 := List.map_congr_left fun j hj => by
    have hj' := List.mem_range.mp hj
    rw [h.cs hpre, (h.car hpre (j := j) (by omega)).2]
    simp only [hj', ↓reduceIte]
  have hlast : blkR d (cSlot m d i 40) 16 = blkR d0 (fa m 384) 16 := by
    rw [h.cs hpre, (h.car hpre (j := i) (by omega)).2]
    simp only [Nat.lt_irrefl, ↓reduceIte]
  unfold vsBlks
  rw [h.p192 hpre, h.p256 hpre, (h.s280 hpre).2.1, List.range_succ, List.map_append, hmap]
  simp only [List.map_cons, List.map_nil]
  rw [hlast]
  rfl

/-- **`VSepX` of `i + 1` with the sums' block.** -/
theorem vsep (hpre : Pre K Kc F m) (h : W631 F m i d0 d) : VSw m d (i + 1) [blkR d (fa m 336) 16] := by
  obtain ⟨-, EM⟩ := mk_keepN hpre b631_free h.M h.hk0 (h.hS hpre) h.hf h.hk (fun q _ => h.lv q)
  have e312 := h.kw hpre (o := 312) (by omega) (fun t _ => by unfold B631; omega)
  have e560 := h.kw hpre (o := 560) (by omega) (fun t _ => by unfold B631; omega)
  have e104 := h.kw hpre (o := 104) (by omega) (fun t _ => by unfold B631; omega)
  have hl : Sep ([blkR d0 (fa m 384) 16, blkR d0 (fa m 336) 16] ++ vsBlks m d0 i) := h.sep.1
  have hperm : ([blkR d0 (fa m 384) 16, blkR d0 (fa m 336) 16] ++ vsBlks m d0 i).Perm
      ([blkR d0 (fa m 336) 16] ++ (vsBlks m d0 i ++ [blkR d0 (fa m 384) 16])) :=
    (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.perm_append_singleton _ _).symm)
  show VSepX m d (word d (fa m 312)) (word d (fa m 560)) (word d (fa m 104)) (i + 1) [blkR d (fa m 336) 16]
  unfold VSepX
  rw [e312, e560, e104, EM, h.vsE hpre, (h.s336 hpre).2.1]
  exact ⟨(hperm.pairwise_iff fun h => sr_symm h).mp hl, fun r hr b hb => h.sep.2 r hr b (hperm.mem_iff.mpr hb)⟩

theorem mkw (hpre : Pre K Kc F m) (h : W631 F m i d0 d) : MKw F m d := by
  obtain ⟨M', -⟩ := mk_keepN hpre b631_free h.M h.hk0 (h.hS hpre) h.hf h.hk (fun q _ => h.lv q)
  show MK F m d (word d (fa m 312)) (word d (fa m 560)) (word d (fa m 104))
  rw [h.kw hpre (o := 312) (by omega) (fun t _ => by unfold B631; omega),
    h.kw hpre (o := 560) (by omega) (fun t _ => by unfold B631; omega),
    h.kw hpre (o := 104) (by omega) (fun t _ => by unfold B631; omega)]
  exact M'

end W631

/-- **The memory after 595 to 647's walks.** -/
theorem fin631 (hpre : Pre K Kc F m) {i : Nat} {d0 d : DataMem} (h : W631 F m i d0 d) : M631 F m i d := by
  obtain ⟨V280, B280, E280⟩ := h.s280 hpre
  obtain ⟨V336, B336, E336⟩ := h.s336 hpre
  exact ⟨h.mkw hpre, h.vp hpre, V280, E280.trans h.V.sc, by rw [B280]; exact h.V.sfr,
    ⟨V336, by rw [B336]; exact h.N.2⟩, by rw [E336]; exact h.sv, h.vsep hpre⟩

end

end X86.Pilot.NodeAggChild

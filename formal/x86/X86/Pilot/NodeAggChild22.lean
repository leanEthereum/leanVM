module

public import X86.Pilot.NodeAggChild21

/-!
# `Node::__aggregate_with`: the children's loop, the memory after a move of the sums' block

From `G280`: `MK` (`mkw`), `VP` of `i + 1` (`vp2`), the separation with the sums' new block in the old one's place
(`sep2`, by `sep_swap` and `sr_new`); `fin647` (`M647`) after `spec_extend_with`.
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

/-- A range mapped and not wrapping where nonempty. -/
def MW (d : DataMem) (r : BitVec 64 × Nat) : Prop := r.2 ≠ 0 → Mapped d r.1 r.2 ∧ NoWrap r.1 r.2

/-- The fourth range of a separated list replaced by one apart from the others. -/
theorem sep_swap {a b c x y : BitVec 64 × Nat} {l : List (BitVec 64 × Nat)} (h : Sep (a :: b :: c :: x :: l))
    (hy : ∀ r ∈ a :: b :: c :: l, SR r y) : Sep (a :: b :: c :: y :: l) := by
  have h' : List.Pairwise SR (a :: b :: c :: x :: l) := h
  obtain ⟨ha, h1⟩ := List.pairwise_cons.mp h'
  obtain ⟨hb, h2⟩ := List.pairwise_cons.mp h1
  obtain ⟨hc, h3⟩ := List.pairwise_cons.mp h2
  obtain ⟨-, h4⟩ := List.pairwise_cons.mp h3
  have fix : ∀ z, (∀ w ∈ c :: x :: l, SR z w) → SR z y → ∀ w ∈ c :: y :: l, SR z w :=
    fun z hz hzy w hw => by
    simp only [List.mem_cons] at hw
    rcases hw with rfl | rfl | hw
    · exact hz _ (by simp)
    · exact hzy
    · exact hz _ (by simp [hw])
  show List.Pairwise SR (a :: b :: c :: y :: l)
  refine List.Pairwise.cons (fun w hw => ?_) (List.Pairwise.cons (fun w hw => fix b hb (hy b (by simp)) w hw)
    (List.Pairwise.cons (fun w hw => ?_) (List.Pairwise.cons (fun w hw => sr_symm (hy w (by simp [hw]))) h4)))
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact ha _ (by simp)
    · exact fix a (fun w hw' => ha w (List.mem_cons_of_mem _ hw')) (hy a (by simp)) w hw
  · rcases List.mem_cons.mp hw with rfl | hw
    · exact hy c (by simp)
    · exact hc _ (List.mem_cons_of_mem _ hw)

/-- `sr_new` for a range mapped where nonempty. -/
theorem sr_newW {d1 : DataMem} {o nb r : BitVec 64 × Nat} (hN : NewBlk d1 o.1 o.2 nb) (hnw : NoWrap nb.1 nb.2)
    (honw : NoWrap o.1 o.2) (hm : MW d1 r) (h : SR r o) : SR r nb := fun h1 h2 =>
  sr_new hN hnw honw (fun _ => (hm h1).1) (hm h1).2 h h1 h2

variable [XHostV] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

namespace G280
variable {i : Nat} {d1 d2 : DataMem}

theorem mkw (hpre : Pre K Kc F m) (h : G280 F K m i d1 d2) :
    MKw F m d2 ∧ mkBlks m d2 (word d1 (fa m 312)) (word d1 (fa m 560)) (word d1 (fa m 104)) =
      mkBlks m d1 (word d1 (fa m 312)) (word d1 (fa m 560)) (word d1 (fa m 104)) := by
  obtain ⟨M', E⟩ := mk_keepN hpre b280_free h.mem h.hk1 (h.out hpre) h.hf fun q _ hx => h.lvR q hx
  refine ⟨?_, E⟩
  show MK F m d2 (word d2 (fa m 312)) (word d2 (fa m 560)) (word d2 (fa m 104))
  rw [h.kw hpre (o := 312) (by omega) (by omega), h.kw hpre (o := 560) (by omega) (by omega),
    h.kw hpre (o := 104) (by omega) (by omega)]
  exact M'

theorem vp2 (hpre : Pre K Kc F m) (h : G280 F K m i d1 d2) :
    VP F m d2 (i + 1) ∧ ptrAt d2 (fa m 192) = ptrAt d1 (fa m 192) ∧ ptrAt d2 (fa m 256) = ptrAt d1 (fa m 256) ∧
      ∀ j < i + 1, blkR d2 (cSlot m d2 j 40) 16 = blkR d1 (cSlot m d1 j 40) 16 := by
  have V := h.vp
  have hi := h.hi
  refine vp_keepS V (by omega) h.hf (fun o ho => fbyteN hpre h.hk1 (h.out hpre) (by unfold VPW at ho; omega)
    (by unfold VPW at ho; unfold B280; omega)) (fun hn q hq => ?_) (fun hn q hq => ?_)
    (fun j hj => h.vec_miss hpre (V.car j hj).1.1 (V.car j hj).2 (h.sr.2.2.2 j hj)) fun q _ hx => h.lvR q hx
  · have b := V.pblk hn
    exact sewX_miss hpre h.hk1 h.sfr h.hR h.sv b.map b.fr b.ag b.nw h.sr.2.1 q hq
  · have b := V.cblk hn
    exact sewX_miss hpre h.hk1 h.sfr h.hR h.sv b.map b.fr b.ag b.nw h.sr.2.2.1 q hq

omit [XHostV] in
theorem eN (h : G280 F K m i d1 d2) :
    blkR d2 (fa m 280) 16 = (ptrAt d2 (fa m 280), capAt d2 (fa m 280) * 16) := by
  unfold blkR blkAt; rw [ite_eq_right h.c2]

omit [XHostV] in
/-- A range apart from the sums' old block is apart from their new one. -/
theorem srN (h : G280 F K m i d1 d2) {r : BitVec 64 × Nat} (hm : MW d1 r)
    (hs : SR r (blkR d1 (fa m 280) 16)) : SR r (blkR d2 (fa m 280) 16) := by
  rw [h.eN]
  exact sr_newW h.hR h.nw2 (blkR_nw h.sv) hm hs

omit [XHostV] in
theorem vecMW {d : DataMem} {o : BitVec 64} (hv : VecAt d o 16) : MW d (blkR d o 16) := fun h0 =>
  ⟨vec_map hv _ (List.mem_singleton_self _) h0, blkR_nw hv⟩

/-- **`VSepX` of `i + 1` with the sums' new block.** -/
theorem sep2 (hpre : Pre K Kc F m) (h : G280 F K m i d1 d2) : VSw m d2 (i + 1) [blkR d2 (fa m 336) 16] := by
  obtain ⟨-, EM⟩ := h.mkw hpre
  obtain ⟨-, p192, p256, eC⟩ := h.vp2 hpre
  have V := h.vp
  have S := h.sr
  have e336 := (h.s336k hpre).2.1
  have hcars : ((List.range (i + 1)).map fun j => blkR d2 (cSlot m d2 j 40) 16) =
      (List.range (i + 1)).map fun j => blkR d1 (cSlot m d1 j 40) 16 :=
    List.map_congr_left fun j hj => eC j (List.mem_range.mp hj)
  have mP : MW d1 (ptrAt d1 (fa m 192), 32 * nCh m) := fun h0 =>
    have b := V.pblk fun e => h0 (by simp [e])
    ⟨b.map, b.nw⟩
  have mC : MW d1 (ptrAt d1 (fa m 256), 80 * nCh m) := fun h0 =>
    have b := V.cblk fun e => h0 (by simp [e])
    ⟨b.map, b.nw⟩
  have hy : ∀ r ∈ blkR d1 (fa m 336) 16 :: (ptrAt d1 (fa m 192), 32 * nCh m) ::
      (ptrAt d1 (fa m 256), 80 * nCh m) :: (List.range (i + 1)).map (fun j => blkR d1 (cSlot m d1 j 40) 16),
      SR r (blkR d2 (fa m 280) 16) := fun r hr => by
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hr
    rcases hr with rfl | rfl | rfl | ⟨j, hj, rfl⟩
    · exact h.srN (vecMW h.s336.1) S.1
    · exact h.srN mP S.2.1
    · exact h.srN mC S.2.2.1
    · exact h.srN (vecMW (V.car j hj).1.1) (S.2.2.2 j hj)
  have hS0 : VSepX m d1 (word d1 (fa m 312)) (word d1 (fa m 560)) (word d1 (fa m 104)) (i + 1)
      [blkR d1 (fa m 336) 16] := h.sep
  show VSepX m d2 (word d2 (fa m 312)) (word d2 (fa m 560)) (word d2 (fa m 104)) (i + 1) [blkR d2 (fa m 336) 16]
  rw [h.kw hpre (o := 312) (by omega) (by omega), h.kw hpre (o := 560) (by omega) (by omega),
    h.kw hpre (o := 104) (by omega) (by omega)]
  unfold VSepX vsBlks at hS0 ⊢
  rw [EM, p192, p256, hcars, e336]
  refine ⟨sep_swap hS0.1 hy, fun r hr b hb => ?_⟩
  simp only [List.cons_append, List.nil_append, List.mem_cons] at hb
  rcases hb with rfl | rfl | rfl | rfl | hb
  · exact hS0.2 r hr _ (by simp)
  · exact hS0.2 r hr _ (by simp)
  · exact hS0.2 r hr _ (by simp)
  · intro h1 h2
    have M0 := h.mem
    exact (h.srN (r := r) (fun h0 => ⟨mk_map M0 r hr h0, (mk_fr M0 r hr h0).2.2⟩)
      (sr_symm fun a b => hS0.2 r hr _ (by simp) a b) h2 h1).symm
  · exact hS0.2 r hr _ (by simp [hb])

end G280

/-- **The memory after `spec_extend_with` of the sums**: `M631`'s with the sums' vector at 280 holding child `i`'s
zeros. -/
structure M647 (F : Fns) (m : MachineData) (i : Nat) (d : DataMem) (n : Nat) : Prop where
  mem : MKw F m d
  vp : VP F m d (i + 1)
  s280 : NewVec m d (fa m 280) 16
  z280 : vecV d (fa m 280) = sumsOf ((cSumsM F m).take i) ++ List.replicate n 0
  s336 : NewVec m d (fa m 336) 16
  v336 : (cSumsM F m)[i]? = some (vecV d (fa m 336))
  sep : VSw m d (i + 1) [blkR d (fa m 336) 16]

theorem fin647 (hpre : Pre K Kc F m) {i : Nat} {d1 d2 : DataMem} (h : S647 F K m i d1 d2) :
    M647 F m i d2 (lenAt d1 (fa m 336)) := by
  obtain ⟨N, -, E⟩ := h.g.s336k hpre
  exact ⟨(h.g.mkw hpre).1, (h.g.vp2 hpre).1, h.s280 hpre, h.z280, N, by rw [E]; exact h.M.v336, h.g.sep2 hpre⟩

end

end X86.Pilot.NodeAggChild

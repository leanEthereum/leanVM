module

public import X86.Pilot.NodeAggPlan5

/-!
# `Node::__aggregate_with`: a region's vectors, moved or kept

`reg_vec`, `reg_blk`: a planned region's vectors and their blocks (`Blk`). `region_move`: the region read at a new
address whose headers hold the old ones' words (the cover array at 704 and 800), its blocks' bytes and registry entries
kept. `reg_keep`: through a change that misses its blocks and headers.
-/

namespace X86.Pilot.NodeAggPlan

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw

@[expose] public section

variable [XHostV] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

omit [XHostV] [AllocModel] in
theorem regVs_ok : ∀ s ∈ regVs, 0 < s.2 ∧ s.1 + 24 ≤ 96 := by decide

omit [XHostV] in
theorem reg_vec {d : DataMem} {o : BitVec 64} {r : Region} (h : RegionAt d o r) :
    ∀ s ∈ regVs, VecAt d (o + BitVec.ofNat 64 s.1) s.2 := by
  intro s hs
  simp only [regVs, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · show VecAt d (o + BitVec.ofNat 64 0) 64
    rw [BitVec.add_zero]; exact h.1
  · exact h.2.2.1
  · exact h.2.2.2.2.1
  · exact h.2.2.2.2.2.2.1

omit [XHostV] in
/-- A planned region's nonempty vector's block was allocated by the function. -/
theorem reg_blk {d : DataMem} {o : BitVec 64} {r : Region} (h : RegFresh m d o r) {s : Nat × Nat} (hs : s ∈ regVs)
    (h0 : capAt d (o + BitVec.ofNat 64 s.1) ≠ 0) :
    Blk m d (ptrAt d (o + BitVec.ofNat 64 s.1)) (capAt d (o + BitVec.ofNat 64 s.1) * s.2) := by
  obtain ⟨a, b, c, e, f, -⟩ := (reg_vec h.reg s hs).own h0
  have hf := h.fr s hs
  refine ⟨a, b, c, e, f, fun i hi => hf i (by unfold blkR blkAt; rw [ite_eq_right h0]; exact hi) ?_⟩
  unfold InRange
  omega

omit [XHostV] in
/-- A vector's words moved: its header read at `v'` in `d'`, its block's bytes kept. -/
theorem natsV_move {d d' : DataMem} {v v' : BitVec 64} (h : VecAt d v 8) (hh : HdrEq d v d' v')
    (hb : ∀ q, InRange (ptrAt d v) (blkAt d v 8) q → d'.get? q = d.get? q) : natsV d' v' = natsV d v := by
  unfold natsV
  rw [hh.2.1, hh.2.2]
  refine List.map_congr_left fun t ht => ?_
  rw [List.mem_range] at ht
  have hle := h.le
  have hcap := h.capOk
  have h0 : capAt d v ≠ 0 := by omega
  have hf : SameOutside d d' (fun q => ¬InRange (ptrAt d v) (blkAt d v 8) q) :=
    fun q hq => hb q (Classical.not_not.mp hq)
  congr 1
  refine hf.word fun b hb' hn => hn ?_
  unfold InRange blkAt
  rw [ite_eq_right h0, BitVec.add_assoc, BitVec.add_comm (ptrAt d v), BitVec.add_sub_cancel, ← BitVec.ofNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simp only [Nat.reducePow] at hcap ⊢; omega)]
  omega

omit [XHostV] in
/-- **A region moved**: its headers' words read at `o'` in `d'`, its blocks' bytes and registry entries kept, `o'`'s
96 bytes data memory at the entry. -/
theorem region_move {d d' : DataMem} {o o' : BitVec 64} {r : Region} (h : RegFresh m d o r)
    (hh : ∀ s ∈ regVs, HdrEq d (o + BitVec.ofNat 64 s.1) d' (o' + BitVec.ofNat 64 s.1)) (hk : Kept d d')
    (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q)
    (hb : ∀ s ∈ regVs, ∀ q, InRange (ptrAt d (o + BitVec.ofNat 64 s.1)) (blkAt d (o + BitVec.ofNat 64 s.1) s.2) q →
      d'.get? q = d.get? q)
    (hm : Mapped m.dmem o' 96) : RegFresh m d' o' r := by
  have hv : ∀ s ∈ regVs, VecAt d' (o' + BitVec.ofNat 64 s.1) s.2 := fun s hs => by
    have v := reg_vec h.reg s hs
    obtain ⟨p0, p1⟩ := regVs_ok s hs
    refine vec_move v (hh s hs) hk (fun h0 => hlv _ (blk_some (reg_blk h hs h0) (Nat.mul_ne_zero h0 (by omega))))
      fun h0 => ?_
    have B := reg_blk h hs h0
    refine apart_fresh B.fr (fun i hi => ?_) B.nw (Nat.pos_of_ne_zero (Nat.mul_ne_zero h0 (by omega))) (by decide)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm _ (by omega)
  have mem : ∀ {s}, s ∈ regVs → ∀ q, InRange (ptrAt d (o + BitVec.ofNat 64 s.1)) (blkAt d (o + BitVec.ofNat 64 s.1) s.2)
      q → d'.get? q = d.get? q := fun hs => hb _ hs
  have m0 : ((0 : Nat), (64 : Nat)) ∈ regVs := by decide
  have m1 : ((24 : Nat), (64 : Nat)) ∈ regVs := by decide
  have m2 : ((48 : Nat), (8 : Nat)) ∈ regVs := by decide
  have m3 : ((72 : Nat), (8 : Nat)) ∈ regVs := by decide
  have R := h.reg
  have c0 := claimsV_move (reg_vec R _ m0) (hh _ m0) (mem m0)
  have c1 := claimsV_move (reg_vec R _ m1) (hh _ m1) (mem m1)
  have c2 := natsV_move (reg_vec R _ m2) (hh _ m2) (mem m2)
  have c3 := natsV_move (reg_vec R _ m3) (hh _ m3) (mem m3)
  have v0 := hv _ m0
  simp only [BitVec.add_zero] at c0 v0
  refine ⟨⟨?_, ?_, hv _ m1, ?_, hv _ m2, ?_, hv _ m3, ?_⟩, fun s hs => ?_⟩
  · exact v0
  · rw [c0]; exact R.2.1
  · exact c1.trans R.2.2.2.1
  · exact c2.trans R.2.2.2.2.2.1
  · exact c3.trans R.2.2.2.2.2.2.2
  · rw [blkR_move (hh s hs)]; exact h.fr s hs

omit [XHostV] in
/-- **A region kept** through a change that misses its headers' 96 bytes and its blocks (`Safe0`), the registry
kept. -/
theorem reg_keep {d d' : DataMem} {o : BitVec 64} {r : Region} (h : RegFresh m d o r) {X : BitVec 64 → Prop}
    (hS : Safe0 m d X) (hf : SameOutside d d' X) (hk : Kept d d')
    (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) (hh : ∀ i < 96, ¬X (o + BitVec.ofNat 64 i))
    (hm : Mapped m.dmem o 96) : RegFresh m d' o r := by
  refine region_move h (fun s hs => ?_) hk hlv (fun s hs q hq => hf q fun hx => ?_) hm
  · obtain ⟨-, p1⟩ := regVs_ok s hs
    have w : ∀ j, j + 8 ≤ 24 → word d' (o + BitVec.ofNat 64 s.1 + BitVec.ofNat 64 j) =
        word d (o + BitVec.ofNat 64 s.1 + BitVec.ofNat 64 j) := fun j hj => hf.word fun i hi => by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      exact hh _ (by omega)
    have w0 := w 0 (by omega)
    rw [BitVec.add_zero] at w0
    exact ⟨w0, w 8 (by omega), by unfold lenAt; rw [w 16 (by omega)]⟩
  · obtain ⟨p0, -⟩ := regVs_ok s hs
    have h0 : capAt d (o + BitVec.ofNat 64 s.1) ≠ 0 := fun e => by
      unfold InRange blkAt at hq; rw [ite_eq_left_of_eq_true _ _ (eq_true e)] at hq; omega
    have B := reg_blk h hs h0
    exact blk_out0 hS B hx (by unfold blkAt at hq; rwa [ite_eq_right h0] at hq)

end

end X86.Pilot.NodeAggPlan

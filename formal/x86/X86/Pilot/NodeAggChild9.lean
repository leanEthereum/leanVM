module

public import X86.Pilot.NodeAggChild8

/-!
# `Node::__aggregate_with`: the children's loop, a kit for `statement_digest` (587)

`deferAt_keepG`: a carried claim at a frame slot through a safe change missing it. `ro_bytes1`, `daAt_ro`: the guest's
IV and child `i`'s commitment after a walk are the entry's. `sdPre`: `SdH.Pre` at 587's call.
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

theorem dec_ne : ∀ a < 18, 2 ≤ a → CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 a)
    (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = false := by
  decide +kernel

theorem dec1 : ∀ a < 18, 1 ≤ a →
    BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (a - 1) := by
  decide +kernel

/-- A part of a mapped range. -/
theorem mapped_sub {d : DataMem} {p : BitVec 64} {N a n : Nat} (h : Mapped d p N) (ha : a + n ≤ N) :
    Mapped d (p + BitVec.ofNat 64 a) n := fun j hj => by rw [add3]; exact h _ (by omega)

theorem nw_sub {p : BitVec 64} {N a n : Nat} (h : NoWrap p N) (ha : a + n ≤ N) : NoWrap (p + BitVec.ofNat 64 a) n := by
  unfold NoWrap at h ⊢
  by_cases h' : p.toNat + a < 2 ^ 64
  · rw [toNat_add_ofNat _ _ h']; omega
  · have := (p + BitVec.ofNat 64 a).isLt; omega

theorem lenAt_of_vecV {d d' : DataMem} {v v' : BitVec 64} (h : vecV d' v' = vecV d v) : lenAt d' v' = lenAt d v := by
  have := congrArg List.length h
  simpa [vecV, elV] using this

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- **A carried claim at a frame slot through a safe change missing it**, its block's range kept. -/
theorem deferAt_keepG (hpre : Pre K Kc F m) {B : Nat → Prop} {d d' : DataMem} (hk0 : Kept m.dmem d)
    {X : BitVec 64 → Prop} (hS : SafeG B m d X) (hf : SameOutside d d' X) (hk : Kept d d')
    (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) {o : Nat} (ho : o + 40 ≤ 1376) (hB : ∀ j < 40, ¬B (o + j))
    {c : Defer} (h : DeferAt d (fa m o) c ∧ NewBlk m.dmem 0 0 (blkR d (fa m o) 16)) :
    (DeferAt d' (fa m o) c ∧ NewBlk m.dmem 0 0 (blkR d' (fa m o) 16)) ∧ blkR d' (fa m o) 16 = blkR d (fa m o) 16 := by
  obtain ⟨N, E, V⟩ := newvec_keepG hpre hk0 hS hf hk hlv (o := o) (by omega) (fun j hj => hB j (by omega))
    ⟨h.1.1, h.2⟩
  have w : word128 d' (fa m o + 24#64) = word128 d (fa m o + 24#64) := hf.word128 fun j hj => by
    rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, add3, fa_add]
    exact fbyteG hpre hk0 hS (by omega) (hB (24 + j) (by omega))
  exact ⟨⟨⟨N.1, V.trans h.1.2.1, w.trans h.1.2.2⟩, N.2⟩, E⟩

/-- The bytes of a read-only range after a walk below the saves are the entry's. -/
theorem ro_bytes1 (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {d' : DataMem}
    {lim : List (Nat × Nat × Nat)} (hf : SameOutside st.data.dmem d' (InLim m lim))
    (hl : lim.all (fun p => decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 1408)) = true) {r : BitVec 64 × Nat}
    (hr : r ∈ roL m) {a n : Nat} (ha : a + n ≤ r.2) :
    bytesAt d' (r.1 + BitVec.ofNat 64 a) n = bytesAt m.dmem (r.1 + BitVec.ofNat 64 a) n :=
  List.map_congr_left fun j hj => by
    rw [List.mem_range] at hj
    rw [add3, ro_lim hpre hB hf hl hr (by omega)]

/-- Child `i`'s commitment after a walk below the saves is the model's. -/
theorem daAt_ro (hpre : Pre K Kc F m) {st : MachineState} (hB : Body K m st) {d' : DataMem}
    {lim : List (Nat × Nat × Nat)} (hf : SameOutside st.data.dmem d' (InLim m lim))
    (hl : lim.all (fun p => decide (0 ≤ p.2.1) && decide (p.2.2 ≤ 1408)) = true) {i : Nat} (hi : i < nCh m) :
    daAt d' (chA m i + 48#64) = (childOf m i).da := by
  have hr : (chP m, 160 * nCh m) ∈ roL m := by simp [roL]
  have e : ∀ a, a < 33 → chA m i + 48#64 + BitVec.ofNat 64 a = chP m + BitVec.ofNat 64 (160 * i + 48 + a) :=
    fun a _ => by unfold chA; rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, add3, add3, Nat.add_assoc]
  have hb : ∀ a, a < 33 → d'.get? (chA m i + 48#64 + BitVec.ofNat 64 a) =
      m.dmem.get? (chA m i + 48#64 + BitVec.ofNat 64 a) := fun a ha => by
    rw [e a ha]; exact ro_lim hpre hB hf hl hr (by dsimp only; omega)
  have hl : bytesAt d' (chA m i + 48#64 + 1#64) 32 = bytesAt m.dmem (chA m i + 48#64 + 1#64) 32 :=
    List.map_congr_left fun j hj => by
      rw [List.mem_range] at hj
      rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, add3, hb _ (by omega)]
  have h0 := hb 0 (by omega)
  rw [BitVec.add_zero] at h0
  show daAt d' (chA m i + 48#64) = daAt m.dmem (chA m i + 48#64)
  unfold daAt
  rw [h0, hl]

end

end X86.Pilot.NodeAggChild

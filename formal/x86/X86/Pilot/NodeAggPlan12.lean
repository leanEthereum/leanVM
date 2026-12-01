module

public import X86.Pilot.NodeAggPlan11

/-!
# `Node::__aggregate_with`: `MK` from 474 on, kept through any change that misses its words

`MKFree`: frame offsets `MK` does not read. `SafeG B`: a change's bytes are frame bytes at offsets `B` (or below `G`),
the registry's, or not data memory before; `fbyteG`, `fwordG`. `mk_of474` builds `MK` from `M474`; `mk_keepG` and
`mkBlks_keepG` carry it through a `SafeG B` change with `B` inside `MKFree`; `mk_map`: its blocks are mapped, so a
fresh block is apart from them (`mk_apart`).
-/

namespace X86.Pilot.NodeAggPlan

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw

@[expose] public section

/-- Frame offsets `MK` does not read. -/
def MKFree (o : Nat) : Prop :=
  (8 ≤ o ∧ o < 32) ∨ (40 ≤ o ∧ o < 48) ∨ (56 ≤ o ∧ o < 80) ∨ (112 ≤ o ∧ o < 120) ∨ (128 ≤ o ∧ o < 152) ∨
    (168 ≤ o ∧ o < 176) ∨ (192 ≤ o ∧ o < 240) ∨ (256 ≤ o ∧ o < 304) ∨ (328 ≤ o ∧ o < 560) ∨
    (592 ≤ o ∧ o < 640) ∨ (664 ≤ o ∧ o < 704) ∨ 896 ≤ o

variable [XHostV] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

/-- The frame bytes a change may write: below `G`, or at an offset in `B`. -/
def OkG (B : Nat → Prop) (m : MachineData) (q : BitVec 64) : Prop :=
  q.toNat < (G m).toNat ∨ ((G m).toNat ≤ q.toNat ∧ B (q.toNat - (G m).toNat))

/-- **A change's bytes**: data memory at the entry and `OkG B`, the registry's, or not data memory in `d`. -/
def SafeG (B : Nat → Prop) (m : MachineData) (d : DataMem) (X : BitVec 64 → Prop) : Prop :=
  ∀ q, X q → ((m.dmem.get? q).isSome ∧ OkG B m q) ∨ InRange base size q ∨ d.get? q = none

omit [XHostV] in
theorem safeG0 {B : Nat → Prop} {d : DataMem} {X : BitVec 64 → Prop} (h : SafeG B m d X) : Safe0 m d X :=
  fun q hx => (h q hx).imp_left And.left

theorem fbyteG (hpre : Pre K Kc F m) {B : Nat → Prop} {d : DataMem} (hk : Kept m.dmem d) {X : BitVec 64 → Prop}
    (hS : SafeG B m d X) {o : Nat} (ho : o < 1376) (hok : ¬B o) : ¬X (fa m o) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hq := fa_nat hpre (o := o) (by omega)
  intro hx
  rcases hS (fa m o) hx with ⟨-, h⟩ | h | h
  · unfold OkG at h
    rw [hq] at h
    rcases h with h | ⟨-, h⟩
    · omega
    · rw [show (G m).toNat + o - (G m).toNat = o by omega] at h; exact hok h
  · obtain ⟨i, hi, e⟩ := base_q h
    exact win_reg hpre (q := fa m o) (by rw [hq]; omega) (by rw [hq]; omega) i hi e
  · have := fr_some hpre hk ho; rw [h] at this; exact absurd this (by decide)

theorem fwordG (hpre : Pre K Kc F m) {B : Nat → Prop} {d d' : DataMem} (hk : Kept m.dmem d) {X : BitVec 64 → Prop}
    (hS : SafeG B m d X) (hf : SameOutside d d' X) {o : Nat} (ho : o + 8 ≤ 1376) (hok : ∀ i < 8, ¬B (o + i)) :
    word d' (fa m o) = word d (fa m o) :=
  hf.word fun i hi => by rw [fa_add]; exact fbyteG hpre hk hS (by omega) (hok i hi)

/-- A word `MK` reads misses a change inside `MKFree`. -/
theorem fwordMK (hpre : Pre K Kc F m) {B : Nat → Prop} (hB : ∀ o, B o → MKFree o) {d d' : DataMem}
    (hk : Kept m.dmem d) {X : BitVec 64 → Prop} (hS : SafeG B m d X) (hf : SameOutside d d' X) {o : Nat}
    (ho : o + 8 ≤ 1376) (hok : ∀ i < 8, ¬MKFree (o + i)) : word d' (fa m o) = word d (fa m o) :=
  fwordG hpre hk hS hf ho fun i hi hb => hok i hi (hB _ hb)

/-- A region's headers' words, kept: its blocks' ranges. -/
theorem regBlks_keepG (hpre : Pre K Kc F m) {B : Nat → Prop} (hB : ∀ o, B o → MKFree o) {d d' : DataMem}
    (hk : Kept m.dmem d) {X : BitVec 64 → Prop} (hS : SafeG B m d X) (hf : SameOutside d d' X) {o : Nat}
    (ho : o = 704 ∨ o = 800) :
    (regVs.map fun s => blkR d' (fa m o + BitVec.ofNat 64 s.1) s.2) =
      regVs.map fun s => blkR d (fa m o + BitVec.ofNat 64 s.1) s.2 := by
  refine List.map_congr_left fun s hs => ?_
  have p1 := (regVs_ok s hs).2
  have w : ∀ j, j + 8 ≤ 24 → word d' (fa m o + BitVec.ofNat 64 s.1 + BitVec.ofNat 64 j) =
      word d (fa m o + BitVec.ofNat 64 s.1 + BitVec.ofNat 64 j) := fun j hj => by
    rw [fa_add, fa_add]
    exact fwordMK hpre hB hk hS hf (by omega) fun i hi => by unfold MKFree; omega
  have w0 := w 0 (by omega)
  rw [BitVec.add_zero] at w0
  exact blkR_move ⟨w0, w 8 (by omega), by unfold lenAt; rw [w 16 (by omega)]⟩

/-! ## `MK` -/

omit [XHostV] in
theorem mk_of474 {d : DataMem} (h : M474 F m d) :
    MK F m d (word d (fa m 312)) (word d (fa m 560)) (word d (fa m 104)) := by
  have hM := h.mp.mem
  have h104 : word d (fa m 104) = ptrAt d (fa m 928) := hM.ws (104, ptrAt d (fa m 928)) (by simp)
  have hv := hM.vsep
  rw [← h104] at hv
  refine ⟨?_, hM.xblk, hM.xraw, by rw [h104]; exact hM.vblk, by rw [h104]; exact h.mp.raw, hv, hM.ne,
    hM.da, hM.ls, hM.blk, h.rx, h.rs⟩
  intro p hp
  simp only [wsK, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact hM.ws (32, _) (by simp)
  · exact hM.ws (48, _) (by simp)
  · exact hM.ws (80, _) (by simp)
  · exact hM.ws (88, _) (by simp [ws66])
  · exact hM.ws (96, _) (by simp [ws66])
  · rfl
  · exact hM.ws (120, _) (by simp)
  · exact h.mp.w160
  · exact hM.ws (184, _) (by simp [ws66])
  · exact hM.ws (240, _) (by simp [ws66])
  · exact hM.ws (248, _) (by simp [ws66])
  · exact hM.ws (304, _) (by simp)
  · rfl
  · exact hM.ws (320, _) (by simp)
  · rfl
  · exact hM.ws (640, _) (by simp [ws66])
  · exact h.w648
  · exact h.w656

/-- **`MK`'s blocks' ranges through a change inside `MKFree`.** -/
theorem mkBlks_keepG (hpre : Pre K Kc F m) {B : Nat → Prop} (hB : ∀ o, B o → MKFree o) {d d' : DataMem}
    {L P S : BitVec 64} (hM : MK F m d L P S) (hk0 : Kept m.dmem d) {X : BitVec 64 → Prop} (hS : SafeG B m d X)
    (hf : SameOutside d d' X) : mkBlks m d' L P S = mkBlks m d L P S := by
  have hlb : lBlks d' L (nCh m) = lBlks d L (nCh m) :=
    lBlks_keep (Nat.le_refl _) (l_nw hM.blk) hf fun q hx => l_out0 (safeG0 hS) hM.blk hx
  unfold mkBlks
  rw [hlb, regBlks_keepG hpre hB hk0 hS hf (.inl rfl), regBlks_keepG hpre hB hk0 hS hf (.inr rfl)]

/-- **`MK` through a change inside `MKFree`.** -/
theorem mk_keepG (hpre : Pre K Kc F m) {B : Nat → Prop} (hB : ∀ o, B o → MKFree o) {d d' : DataMem}
    {L P S : BitVec 64} (hM : MK F m d L P S) (hk0 : Kept m.dmem d) {X : BitVec 64 → Prop} (hS : SafeG B m d X)
    (hf : SameOutside d d' X) (hk : Kept d d') (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) :
    MK F m d' L P S := by
  have h0 := safeG0 hS
  have hlb : lBlks d' L (nCh m) = lBlks d L (nCh m) :=
    lBlks_keep (Nat.le_refl _) (l_nw hM.blk) hf fun q hx => l_out0 h0 hM.blk hx
  have hnb : ∀ o, o < 1376 → ¬MKFree o → ¬X (fa m o) := fun o ho hn =>
    fbyteG hpre hk0 hS ho fun hb => hn (hB _ hb)
  refine ⟨?_, fun h => blk_keep (hM.xblk h) hk (hlv _ (blk_some (hM.xblk h) (by omega))),
    raw_keep0 h0 hf hM.xblk hM.xraw, fun h => blk_keep (hM.sblk h) hk (hlv _ (blk_some (hM.sblk h) (by omega))),
    raw_keep0 h0 hf hM.sblk hM.sraw, by rw [hlb]; exact hM.vsep, ?_, ?_, ls_keep0 h0 hf hk hlv hM.ls hM.blk,
    fun h => blk_keep (hM.blk h) hk (hlv _ (blk_some (hM.blk h) (by omega))), ?_, ?_⟩
  · intro p hp
    have ho : p.1 + 8 ≤ 1376 ∧ ∀ i < 8, ¬MKFree (p.1 + i) := by
      simp only [wsK, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> (dsimp only; exact ⟨by omega, fun i hi => by unfold MKFree; omega⟩)
    exact (fwordMK hpre hB hk0 hS hf ho.1 ho.2).trans (hM.ws p hp)
  · rw [hf _ (hnb 6 (by omega) (by unfold MKFree; omega))]; exact hM.ne
  · rw [daFr_keep hf fun o ho => hnb o (by omega) (by unfold MKFree; omega)]; exact hM.da
  · exact reg_keep hM.rx h0 hf hk hlv (fun i hi => by rw [fa_add]; exact hnb _ (by omega) (by unfold MKFree; omega))
      (fr96 hpre (by omega))
  · exact reg_keep hM.rs h0 hf hk hlv (fun i hi => by rw [fa_add]; exact hnb _ (by omega) (by unfold MKFree; omega))
      (fr96 hpre (by omega))

omit [XHostV] in
/-- **`MK`'s blocks are mapped.** -/
theorem mk_map {d : DataMem} {L P S : BitVec 64} (hM : MK F m d L P S) :
    ∀ r ∈ mkBlks m d L P S, r.2 ≠ 0 → Mapped d r.1 r.2 := by
  have reg : ∀ {o : BitVec 64} {rg : Region}, RegFresh m d o rg → ∀ r ∈ regVs.map (fun s =>
      blkR d (o + BitVec.ofNat 64 s.1) s.2), r.2 ≠ 0 → Mapped d r.1 r.2 := fun {o rg} hR r hr h0 => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    have hc : capAt d (o + BitVec.ofNat 64 s.1) ≠ 0 := fun e => h0 (by simp [blkR, blkAt, e])
    show Mapped d (ptrAt d (o + BitVec.ofNat 64 s.1)) (blkAt d (o + BitVec.ofNat 64 s.1) s.2)
    unfold blkAt
    rw [ite_eq_right hc]
    exact (reg_blk hR hs hc).map
  intro r hr h0
  simp only [mkBlks, List.mem_cons, List.mem_append] at hr
  rcases hr with rfl | rfl | rfl | (hr | hr) | hr
  · have hn : nRs m ≠ 0 := fun e => h0 (by simp [e])
    dsimp only at h0 ⊢
    rw [ite_eq_right hn]
    exact (hM.sblk hn).map
  · have hn : nRx m ≠ 0 := fun e => h0 (by simp [e])
    dsimp only at h0 ⊢
    rw [ite_eq_right hn]
    exact (hM.xblk hn).map
  · exact (hM.blk (fun e => h0 (by simp [e]))).map
  · exact (lists_blk hM.ls r hr h0).1
  · exact reg hM.rx r hr h0
  · exact reg hM.rs r hr h0

omit [XHostV] in
/-- **A fresh block is apart from `MK`'s blocks.** -/
theorem mk_apart {d : DataMem} {L P S : BitVec 64} (hM : MK F m d L P S) {p : BitVec 64} {n : Nat}
    (hf : ∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none) (hnw : NoWrap p n) :
    ∀ r ∈ mkBlks m d L P S, n ≠ 0 → r.2 ≠ 0 → Apart p n r.1 r.2 := fun r hr hn h0 =>
  apart_fresh hf (mk_map hM r hr h0) hnw (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero h0)

omit [XHostV] [AllocModel] in
/-- Ranges all empty are apart. -/
theorem sep_zeros {l : List (BitVec 64 × Nat)} (h : ∀ r ∈ l, r.2 = 0) : Sep l := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    exact .cons (fun _ _ ha => absurd (h a (List.mem_cons_self ..)) ha) (ih fun r hr => h r (List.mem_cons_of_mem _ hr))

omit [XHostV] [AllocModel] in
/-- `VSep` with no child, the sums' vector empty. -/
theorem vsep_zero {d : DataMem} {L P S : BitVec 64} (h0 : nCh m = 0) (hc : capAt d (fa m 280) = 0) :
    VSep m d L P S 0 := by
  have hz : ∀ b ∈ ([] : List (BitVec 64 × Nat)) ++ vsBlks m d 0, b.2 = 0 := by
    intro b hb
    simp only [List.nil_append, vsBlks, List.range_zero, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hb
    rcases hb with rfl | rfl | rfl
    · simp [h0]
    · simp [h0]
    · simp [blkR, blkAt, hc]
  exact ⟨sep_zeros hz, fun _ _ b hb h => absurd (hz b hb) h⟩

end

end X86.Pilot.NodeAggPlan

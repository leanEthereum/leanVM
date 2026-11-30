module

public import X86.Pilot.NodeAggChild10

/-!
# `Node::__aggregate_with`: the children's loop, `MK` through writes into fresh blocks

`OutMK B`: a change's bytes are entry data at a frame offset in `B` (or below `G`), the registry's, or not entry data
and outside `MK`'s blocks (the children's vectors' blocks, a freed buffer). `outMK_of_safeG`: a `SafeG` change is
one. `mk_keepN`: `MK` and its blocks' ranges through such a change, `B` inside `MKFree`.
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

variable [XHost] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

/-- **A change's bytes outside `MK`**: entry data at an `OkG B` address, the registry's, or not entry data and in no
nonempty block of `MK`. -/
def OutMK (B : Nat → Prop) (m : MachineData) (d : DataMem) (L P S : BitVec 64) (X : BitVec 64 → Prop) : Prop :=
  ∀ q, X q → ((m.dmem.get? q).isSome ∧ OkG B m q) ∨ InRange base size q ∨
    (m.dmem.get? q = none ∧ ∀ r ∈ mkBlks m d L P S, r.2 ≠ 0 → ¬InRange r.1 r.2 q)

omit [XHost] in
theorem outMK_or {B : Nat → Prop} {d : DataMem} {L P S : BitVec 64} {X Y : BitVec 64 → Prop}
    (hX : OutMK B m d L P S X) (hY : OutMK B m d L P S Y) : OutMK B m d L P S fun q => X q ∨ Y q :=
  fun q h => h.elim (hX q) (hY q)

omit [XHost] in
theorem outMK_mono {B : Nat → Prop} {d : DataMem} {L P S : BitVec 64} {X Y : BitVec 64 → Prop}
    (hX : OutMK B m d L P S X) (hY : ∀ q, Y q → X q) : OutMK B m d L P S Y := fun q h => hX q (hY q h)

omit [XHost] in
/-- **A `SafeG` change is outside `MK`.** -/
theorem outMK_of_safeG {B : Nat → Prop} {d : DataMem} {L P S : BitVec 64} (hM : MK F m d L P S)
    (hk0 : Kept m.dmem d) {X : BitVec 64 → Prop} (hS : SafeG B m d X) : OutMK B m d L P S X := fun q hx => by
  rcases hS q hx with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨?_, fun r hr h0 hin => ?_⟩)
    · cases e : m.dmem.get? q with
      | none => rfl
      | some _ => have := hk0 q (by rw [e]; rfl); rw [h] at this; exact absurd this (by decide)
    · have := in_blk (P := fun q => (d.get? q).isSome) (mk_map hM r hr h0) hin
      rw [h] at this
      exact absurd this (by decide)

omit [XHost] in
/-- **`MK`'s blocks are new since the entry**, apart from the registry, not wrapping. -/
theorem mk_fr {d : DataMem} {L P S : BitVec 64} (hM : MK F m d L P S) :
    ∀ r ∈ mkBlks m d L P S, r.2 ≠ 0 → (∀ j < r.2, m.dmem.get? (r.1 + BitVec.ofNat 64 j) = none) ∧
      Apart r.1 r.2 base size ∧ NoWrap r.1 r.2 := by
  have reg : ∀ {o : BitVec 64} {rg : Region}, RegFresh m d o rg → ∀ r ∈ regVs.map (fun s =>
      blkR d (o + BitVec.ofNat 64 s.1) s.2), r.2 ≠ 0 → (∀ j < r.2, m.dmem.get? (r.1 + BitVec.ofNat 64 j) = none) ∧
        Apart r.1 r.2 base size ∧ NoWrap r.1 r.2 := fun {o rg} hR r hr h0 => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    have hc : capAt d (o + BitVec.ofNat 64 s.1) ≠ 0 := fun e => h0 (by simp [blkR, blkAt, e])
    show (∀ j < blkAt d (o + BitVec.ofNat 64 s.1) s.2, _) ∧ Apart (ptrAt d (o + BitVec.ofNat 64 s.1))
      (blkAt d (o + BitVec.ofNat 64 s.1) s.2) base size ∧ NoWrap (ptrAt d _) (blkAt d (o + BitVec.ofNat 64 s.1) s.2)
    unfold blkAt
    rw [ite_eq_right hc]
    have b := reg_blk hR hs hc
    exact ⟨b.fr, b.ag, b.nw⟩
  intro r hr h0
  simp only [mkBlks, List.mem_cons, List.mem_append] at hr
  rcases hr with rfl | rfl | rfl | (hr | hr) | hr
  · have hn : nRs m ≠ 0 := fun e => h0 (by simp [e])
    dsimp only at h0 ⊢
    rw [ite_eq_right hn]
    exact ⟨(hM.sblk hn).fr, (hM.sblk hn).ag, (hM.sblk hn).nw⟩
  · have hn : nRx m ≠ 0 := fun e => h0 (by simp [e])
    dsimp only at h0 ⊢
    rw [ite_eq_right hn]
    exact ⟨(hM.xblk hn).fr, (hM.xblk hn).ag, (hM.xblk hn).nw⟩
  · have b := hM.blk (fun e => h0 (by simp [e]))
    exact ⟨b.fr, b.ag, b.nw⟩
  · obtain ⟨-, hN, hA, -⟩ := lists_blk hM.ls r hr h0
    exact ⟨hM.ls.new r hr, hA, hN⟩
  · exact reg hM.rx r hr h0
  · exact reg hM.rs r hr h0

omit [XHost] in
/-- **An `OutMK` change misses `MK`'s blocks.** -/
theorem outB {B : Nat → Prop} {d : DataMem} {L P S : BitVec 64} (hM : MK F m d L P S) {X : BitVec 64 → Prop}
    (hS : OutMK B m d L P S X) {r : BitVec 64 × Nat} (hr : r ∈ mkBlks m d L P S) {q : BitVec 64} (hx : X q) :
    ¬InRange r.1 r.2 q := fun hin => by
  have h0 : r.2 ≠ 0 := fun e => by unfold InRange at hin; rw [e] at hin; omega
  obtain ⟨hfr, hag, hnw⟩ := mk_fr hM r hr h0
  rcases hS q hx with ⟨h, -⟩ | h | ⟨-, h⟩
  · rw [in_blk (P := fun q => m.dmem.get? q = none) hfr hin] at h; exact absurd h (by decide)
  · exact ap_out hag hnw AllocModel.base_nw hin h
  · exact h r hr h0 hin

/-- **A frame byte outside `B`** misses an `OutMK` change. -/
theorem fbyteN (hpre : Pre K Kc F m) {B : Nat → Prop} {d : DataMem} {L P S : BitVec 64} (_hk : Kept m.dmem d)
    {X : BitVec 64 → Prop} (hS : OutMK B m d L P S X) {o : Nat} (ho : o < 1376) (hok : ¬B o) : ¬X (fa m o) := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have hq := fa_nat hpre (o := o) (by omega)
  intro hx
  rcases hS (fa m o) hx with ⟨-, h⟩ | h | ⟨h, -⟩
  · unfold OkG at h
    rw [hq] at h
    rcases h with h | ⟨-, h⟩
    · omega
    · rw [show (G m).toNat + o - (G m).toNat = o by omega] at h; exact hok h
  · obtain ⟨i, hi, e⟩ := base_q h
    exact win_reg hpre (q := fa m o) (by rw [hq]; omega) (by rw [hq]; omega) i hi e
  · have := fr_some hpre (Kept.refl _) ho; rw [h] at this; exact absurd this (by decide)

theorem fwordN (hpre : Pre K Kc F m) {B : Nat → Prop} {d d' : DataMem} {L P S : BitVec 64} (hk : Kept m.dmem d)
    {X : BitVec 64 → Prop} (hS : OutMK B m d L P S X) (hf : SameOutside d d' X) {o : Nat} (ho : o + 8 ≤ 1376)
    (hok : ∀ i < 8, ¬B (o + i)) : word d' (fa m o) = word d (fa m o) :=
  hf.word fun i hi => by rw [fa_add]; exact fbyteN hpre hk hS (by omega) (hok i hi)

/-- **`MK` and its blocks' ranges through an `OutMK` change**, `B` inside `MKFree`. -/
theorem mk_keepN (hpre : Pre K Kc F m) {B : Nat → Prop} (hB : ∀ o, B o → MKFree o) {d d' : DataMem}
    {L P S : BitVec 64} (hM : MK F m d L P S) (hk0 : Kept m.dmem d) {X : BitVec 64 → Prop}
    (hS : OutMK B m d L P S X) (hf : SameOutside d d' X) (hk : Kept d d')
    (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) :
    MK F m d' L P S ∧ mkBlks m d' L P S = mkBlks m d L P S := by
  have hnb : ∀ o, o < 1376 → ¬MKFree o → ¬X (fa m o) := fun o ho hn =>
    fbyteN hpre hk0 hS ho fun hb => hn (hB _ hb)
  have mL : (L, 48 * nCh m) ∈ mkBlks m d L P S := by simp [mkBlks]
  have mLs : ∀ r ∈ lBlks d L (nCh m), r ∈ mkBlks m d L P S := fun r hr => by simp [mkBlks, hr]
  have hlb : lBlks d' L (nCh m) = lBlks d L (nCh m) :=
    lBlks_keep (Nat.le_refl _) (l_nw hM.blk) hf fun q hx => outB hM hS mL hx
  have hreg : ∀ o, o = 704 ∨ o = 800 → (regVs.map fun s => blkR d' (fa m o + BitVec.ofNat 64 s.1) s.2) =
      regVs.map fun s => blkR d (fa m o + BitVec.ofNat 64 s.1) s.2 := fun o ho => by
    refine List.map_congr_left fun s hs => ?_
    have p1 := (regVs_ok s hs).2
    have w : ∀ j, j + 8 ≤ 24 → word d' (fa m o + BitVec.ofNat 64 s.1 + BitVec.ofNat 64 j) =
        word d (fa m o + BitVec.ofNat 64 s.1 + BitVec.ofNat 64 j) := fun j hj => by
      rw [fa_add, fa_add]
      exact hf.word fun i hi => by rw [fa_add]; exact hnb _ (by omega) (by unfold MKFree; omega)
    have w0 := w 0 (by omega)
    rw [BitVec.add_zero] at w0
    exact blkR_move ⟨w0, w 8 (by omega), by unfold lenAt; rw [w 16 (by omega)]⟩
  have rk : ∀ o, o = 704 ∨ o = 800 → ∀ {rg : Region}, RegFresh m d (fa m o) rg → RegFresh m d' (fa m o) rg :=
    fun o ho rg hR => by
      refine region_move hR (fun s hs => ?_) hk hlv (fun s hs q hq => hf q fun hx => ?_) (fr96 hpre (by omega))
      · obtain ⟨-, p1⟩ := regVs_ok s hs
        have w : ∀ j, j + 8 ≤ 24 → word d' (fa m o + BitVec.ofNat 64 s.1 + BitVec.ofNat 64 j) =
            word d (fa m o + BitVec.ofNat 64 s.1 + BitVec.ofNat 64 j) := fun j hj => hf.word fun i hi => by
          rw [fa_add, fa_add, fa_add]; exact hnb _ (by omega) (by unfold MKFree; omega)
        have w0 := w 0 (by omega)
        rw [BitVec.add_zero] at w0
        exact ⟨w0, w 8 (by omega), by unfold lenAt; rw [w 16 (by omega)]⟩
      · refine outB hM hS (r := blkR d (fa m o + BitVec.ofNat 64 s.1) s.2) ?_ hx hq
        refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))
        rcases ho with rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
  have rawk : ∀ {Q src : BitVec 64} {e n : Nat}, (n ≠ 0 → Blk m d Q (64 * n)) →
      (Q, if n = 0 then 0 else 64 * n) ∈ mkBlks m d L P S → RawAt m d Q src e n → RawAt m d' Q src e n :=
    fun {Q src e n} hb hm h t ht i hi => by
      have hb' := hb (by omega)
      have hnw := hb'.nw
      unfold NoWrap at hnw
      rw [hf _ fun hx => outB hM hS hm hx (by
        dsimp only
        rw [ite_eq_right (by omega), inRange_iff hnw, toNat_add_ofNat _ _ (by omega)]
        omega)]
      exact h t ht i hi
  refine ⟨⟨?_, fun h => blk_keep (hM.xblk h) hk (hlv _ (blk_some (hM.xblk h) (by omega))),
    rawk hM.xblk (by simp [mkBlks]) hM.xraw,
    fun h => blk_keep (hM.sblk h) hk (hlv _ (blk_some (hM.sblk h) (by omega))),
    rawk hM.sblk (by simp [mkBlks]) hM.sraw, by rw [hlb]; exact hM.vsep, ?_, ?_, ?_,
    fun h => blk_keep (hM.blk h) hk (hlv _ (blk_some (hM.blk h) (by omega))), rk 704 (.inl rfl) hM.rx,
    rk 800 (.inr rfl) hM.rs⟩, ?_⟩
  · intro p hp
    have ho : p.1 + 8 ≤ 1376 ∧ ∀ i < 8, ¬MKFree (p.1 + i) := by
      simp only [wsK, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> (dsimp only; exact ⟨by omega, fun i hi => by unfold MKFree; omega⟩)
    exact (fwordN hpre hk0 hS hf ho.1 fun i hi hb => ho.2 i hi (hB _ hb)).trans (hM.ws p hp)
  · rw [hf _ (hnb 6 (by omega) (by unfold MKFree; omega))]; exact hM.ne
  · rw [daFr_keep hf fun o ho => hnb o (by omega) (by unfold MKFree; omega)]; exact hM.da
  · exact lists_keep hM.ls (Nat.le_refl _) (l_nw hM.blk) hf hk
      (fun q hx => ⟨outB hM hS mL hx, fun ⟨r, hr, hin⟩ => outB hM hS (mLs r hr) hx hin⟩)
      fun r hr h0 => hlv _ (by have := (lists_blk hM.ls r hr h0).1 0 (by omega); rwa [BitVec.add_zero] at this)
  · unfold mkBlks
    rw [hlb, hreg 704 (.inl rfl), hreg 800 (.inr rfl)]

end

end X86.Pilot.NodeAggChild

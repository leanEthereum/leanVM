module

public import X86.Pilot.NodeAggChild6
public import X86.Pilot.NodeAggWalksChild
public import X86.Code.F.Node_aggregate_with_457a6d33
public import X86.Sym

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

variable [XHostV] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

/-- **A change's bytes outside `MK`**: entry data at an `OkG B` address, the registry's, or not entry data and in no
nonempty block of `MK`. -/
def OutMK (B : Nat → Prop) (m : MachineData) (d : DataMem) (L P S : BitVec 64) (X : BitVec 64 → Prop) : Prop :=
  ∀ q, X q → ((m.dmem.get? q).isSome ∧ OkG B m q) ∨ InRange base size q ∨
    (m.dmem.get? q = none ∧ ∀ r ∈ mkBlks m d L P S, r.2 ≠ 0 → ¬InRange r.1 r.2 q)

omit [XHostV] in
theorem outMK_or {B : Nat → Prop} {d : DataMem} {L P S : BitVec 64} {X Y : BitVec 64 → Prop}
    (hX : OutMK B m d L P S X) (hY : OutMK B m d L P S Y) : OutMK B m d L P S fun q => X q ∨ Y q :=
  fun q h => h.elim (hX q) (hY q)

omit [XHostV] in
theorem outMK_mono {B : Nat → Prop} {d : DataMem} {L P S : BitVec 64} {X Y : BitVec 64 → Prop}
    (hX : OutMK B m d L P S X) (hY : ∀ q, Y q → X q) : OutMK B m d L P S Y := fun q h => hX q (hY q h)

omit [XHostV] in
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

omit [XHostV] in
/-- **`MK`'s blocks are new since the entry**, apart from the registry, not wrapping. -/
theorem mk_fr {d : DataMem} {L P S : BitVec 64} (hM : MK F m d L P S) :
    ∀ r ∈ mkBlks m d L P S, r.2 ≠ 0 → (∀ j < r.2, m.dmem.get? (r.1 + BitVec.ofNat 64 j) = none) ∧
      Apart r.1 r.2 base size ∧ NoWrap r.1 r.2 := by
  have reg : ∀ {o : BitVec 64} {rg : Region}, RegFresh m d o rg → ∀ r ∈ regVs.map (fun s =>
      blkR d (o + BitVec.ofNat 64 s.1) s.2), r.2 ≠ 0 →
        (∀ j < r.2, m.dmem.get? (r.1 + BitVec.ofNat 64 j) = none) ∧ Apart r.1 r.2 base size ∧ NoWrap r.1 r.2 :=
    fun {o rg} hR r hr h0 => by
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

omit [XHostV] in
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

omit [XHostV] [AllocModel] in
/-- A range a change misses stays data memory. -/
theorem mapped_out {d d' : DataMem} {X : BitVec 64 → Prop} (hf : SameOutside d d' X) {p : BitVec 64} {n : Nat}
    (hm : Mapped d p n) (hx : ∀ i < n, ¬X (p + BitVec.ofNat 64 i)) : Mapped d' p n := fun i hi => by
  rw [hf _ (hx i hi)]; exact hm i hi

omit [XHostV] in
/-- `vec_move` with the block data memory in `d'` instead of `Kept`. -/
theorem vec_moveM {d d' : DataMem} {v v' : BitVec 64} {e : Nat} (h : VecAt d v e) (hh : HdrEq d v d' v')
    (hmap : capAt d v ≠ 0 → Mapped d' (ptrAt d v) (capAt d v * e))
    (hlv : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v))
    (hap : capAt d v ≠ 0 → Apart (ptrAt d v) (capAt d v * e) v' 24) : VecAt d' v' e := by
  have hc := capAt_move hh
  refine ⟨by rw [hh.2.2, hc]; exact h.le, by rw [hc]; exact h.capOk, fun h0 => ?_⟩
  rw [hc] at h0 ⊢
  rw [hh.2.1]
  obtain ⟨a, b, -, e', f, -⟩ := h.own h0
  exact ⟨a, (hlv h0).trans b, hmap h0, e', f, hap h0⟩

omit [XHostV] in
/-- `region_move` with the registry kept and the blocks data memory at the region's blocks alone. -/
theorem region_moveB {d d' : DataMem} {o o' : BitVec 64} {r : Region} (h : RegFresh m d o r)
    (hh : ∀ s ∈ regVs, HdrEq d (o + BitVec.ofNat 64 s.1) d' (o' + BitVec.ofNat 64 s.1))
    (hk : ∀ s ∈ regVs, capAt d (o + BitVec.ofNat 64 s.1) ≠ 0 →
      Mapped d' (ptrAt d (o + BitVec.ofNat 64 s.1)) (capAt d (o + BitVec.ofNat 64 s.1) * s.2))
    (hlv : ∀ s ∈ regVs, capAt d (o + BitVec.ofNat 64 s.1) ≠ 0 →
      live d' (ptrAt d (o + BitVec.ofNat 64 s.1)) = live d (ptrAt d (o + BitVec.ofNat 64 s.1)))
    (hb : ∀ s ∈ regVs, ∀ q,
      InRange (ptrAt d (o + BitVec.ofNat 64 s.1)) (blkAt d (o + BitVec.ofNat 64 s.1) s.2) q → d'.get? q = d.get? q)
    (hm : Mapped m.dmem o' 96) : RegFresh m d' o' r := by
  have hv : ∀ s ∈ regVs, VecAt d' (o' + BitVec.ofNat 64 s.1) s.2 := fun s hs => by
    have v := reg_vec h.reg s hs
    obtain ⟨p0, p1⟩ := regVs_ok s hs
    refine vec_moveM v (hh s hs) (hk s hs) (hlv s hs) fun h0 => ?_
    have B := reg_blk h hs h0
    refine apart_fresh B.fr (fun i hi => ?_) B.nw (Nat.pos_of_ne_zero (Nat.mul_ne_zero h0 (by omega))) (by decide)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm _ (by omega)
  have mem : ∀ {s}, s ∈ regVs → ∀ q,
      InRange (ptrAt d (o + BitVec.ofNat 64 s.1)) (blkAt d (o + BitVec.ofNat 64 s.1) s.2) q → d'.get? q = d.get? q :=
    fun hs => hb _ hs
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
/-- `lists_keep` with the lists' blocks data memory in `d'` instead of `Kept`. -/
theorem lists_keepM {d d' : DataMem} {L : BitVec 64} {n i : Nat} (h : ListsAt m d L n i)
    (hin : i ≤ n) (hnw : NoWrap L (48 * n)) {Y : BitVec 64 → Prop} (hf : SameOutside d d' Y)
    (hmap : ∀ r ∈ lBlks d L i, r.2 ≠ 0 → Mapped d' r.1 r.2)
    (hY : ∀ q, Y q → ¬InRange L (48 * i) q ∧ ¬InAny (lBlks d L i) q)
    (hlv : ∀ r ∈ lBlks d L i, r.2 ≠ 0 → live d' r.1 = live d r.1) : ListsAt m d' L n i := by
  have hh := hdr_keep hin hnw hf fun q hq => (hY q hq).1
  have hl : lBlks d' L i = lBlks d L i := lBlks_keep hin hnw hf fun q hq => (hY q hq).1
  have hmem : ∀ j < i, ∀ s, s = 0 ∨ s = 24 → blkR d (lvA L j s) 64 ∈ lBlks d L i := fun j hj s hs =>
    mem_lBlks.mpr ⟨j, hj, hs.imp (fun e => by rw [e]) (fun e => by rw [e])⟩
  refine ⟨fun j hj s hs => ?_, fun j hj => ?_, by rw [hl]; exact h.sep, by rw [hl]; exact h.new⟩
  · have hs' : s = 0 ∨ s = 24 := by simpa using hs
    obtain ⟨hv, hc⟩ := h.vec j hj s hs
    have hhj := hh j hj s hs'
    have hne : capAt d (lvA L j s) ≠ 0 → (blkR d (lvA L j s) 64).2 ≠ 0 := fun h0 => by
      show blkAt d (lvA L j s) 64 ≠ 0
      unfold blkAt; rw [ite_eq_right h0]; omega
    refine ⟨vec_moveM hv hhj (fun h0 => by
        have := hmap _ (hmem j hj s hs') (hne h0)
        unfold blkR blkAt at this; rw [ite_eq_right h0] at this; exact this)
      (fun h0 => hlv _ (hmem j hj s hs') (hne h0)) (fun h0 => (hv.own h0).2.2.2.2.2), ?_⟩
    rw [capAt_move hhj, hhj.2.2]; exact hc
  · have hb : ∀ s, s = 0 ∨ s = 24 → ∀ q, InRange (ptrAt d (lvA L j s)) (blkAt d (lvA L j s) 64) q →
        d'.get? q = d.get? q := fun s hs q hq => hf q fun hx => (hY q hx).2 ⟨_, hmem j hj s hs, hq⟩
    rw [claimsV_move (h.vec j hj 0 (by simp)).1 (hh j hj 0 (.inl rfl)) (hb 0 (.inl rfl)),
      claimsV_move (h.vec j hj 24 (by simp)).1 (hh j hj 24 (.inr rfl)) (hb 24 (.inr rfl))]
    exact h.val j hj

/-- **`MK` and its blocks' ranges through an `OutMK` change**, `B` inside `MKFree`, the registry kept at data bytes
outside the change. -/
theorem mk_keepN (hpre : Pre K Kc F m) {B : Nat → Prop} (hB : ∀ o, B o → MKFree o) {d d' : DataMem}
    {L P S : BitVec 64} (hM : MK F m d L P S) (hk0 : Kept m.dmem d) {X : BitVec 64 → Prop}
    (hS : OutMK B m d L P S X) (hf : SameOutside d d' X)
    (hlv0 : ∀ q, (d.get? q).isSome → ¬X q → live d' q = live d q) :
    MK F m d' L P S ∧ mkBlks m d' L P S = mkBlks m d L P S := by
  have mapB : ∀ r ∈ mkBlks m d L P S, r.2 ≠ 0 → Mapped d' r.1 r.2 := fun r hr h0 =>
    mapped_out hf (mk_map hM r hr h0) fun i hi hx => outB hM hS hr hx (inR (mk_fr hM r hr h0).2.2 hi)
  have blkB : ∀ {p : BitVec 64} {n : Nat}, Blk m d p n → live d' p = live d p → Mapped d' p n → Blk m d' p n :=
    fun b hl hm => ⟨b.nz, hl.trans b.live, hm, b.nw, b.ag, b.fr⟩
  have hlvB : ∀ r ∈ mkBlks m d L P S, r.2 ≠ 0 → live d' r.1 = live d r.1 := fun r hr h0 => by
    have hm := mk_map hM r hr h0 0 (Nat.pos_of_ne_zero h0)
    rw [BitVec.add_zero] at hm
    refine hlv0 _ hm fun hx => outB hM hS hr hx ?_
    have := inR (mk_fr hM r hr h0).2.2 (a := 0) (Nat.pos_of_ne_zero h0)
    rwa [BitVec.add_zero] at this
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
      have mR : ∀ s ∈ regVs, blkR d (fa m o + BitVec.ofNat 64 s.1) s.2 ∈ mkBlks m d L P S := fun s hs => by
        refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_))
        rcases ho with rfl | rfl
        · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩))
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
      have hne : ∀ s ∈ regVs, capAt d (fa m o + BitVec.ofNat 64 s.1) ≠ 0 →
          (blkR d (fa m o + BitVec.ofNat 64 s.1) s.2).2 ≠ 0 := fun s hs h0 => by
        show blkAt d _ s.2 ≠ 0
        unfold blkAt; rw [ite_eq_right h0]; exact Nat.mul_ne_zero h0 (by have := (regVs_ok s hs).1; omega)
      refine region_moveB hR (fun s hs => ?_) (fun s hs h0 => by
          have := mapB _ (mR s hs) (hne s hs h0)
          unfold blkR blkAt at this; rw [ite_eq_right h0] at this; exact this)
        (fun s hs h0 => hlvB _ (mR s hs) (hne s hs h0)) (fun s hs q hq => hf q fun hx => ?_) (fr96 hpre (by omega))
      · obtain ⟨-, p1⟩ := regVs_ok s hs
        have w : ∀ j, j + 8 ≤ 24 → word d' (fa m o + BitVec.ofNat 64 s.1 + BitVec.ofNat 64 j) =
            word d (fa m o + BitVec.ofNat 64 s.1 + BitVec.ofNat 64 j) := fun j hj => hf.word fun i hi => by
          rw [fa_add, fa_add, fa_add]; exact hnb _ (by omega) (by unfold MKFree; omega)
        have w0 := w 0 (by omega)
        rw [BitVec.add_zero] at w0
        exact ⟨w0, w 8 (by omega), by unfold lenAt; rw [w 16 (by omega)]⟩
      · exact outB hM hS (r := blkR d (fa m o + BitVec.ofNat 64 s.1) s.2) (mR s hs) hx hq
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
  have blkI : ∀ {p : BitVec 64} {k : Nat}, k ≠ 0 → (p, if k = 0 then 0 else 64 * k) ∈ mkBlks m d L P S →
      Blk m d p (64 * k) → Blk m d' p (64 * k) := fun {p k} hk hm b => by
    have h0 : (p, if k = 0 then 0 else 64 * k).2 ≠ 0 := by
      show (if k = 0 then 0 else 64 * k) ≠ 0; rw [ite_eq_right hk]; omega
    have hmp := mapB _ hm h0
    dsimp only at hmp
    rw [ite_eq_right hk] at hmp
    exact blkB b (hlvB _ hm h0) hmp
  refine ⟨⟨?_, fun h => blkI h (by simp [mkBlks]) (hM.xblk h), rawk hM.xblk (by simp [mkBlks]) hM.xraw,
    fun h => blkI h (by simp [mkBlks]) (hM.sblk h), rawk hM.sblk (by simp [mkBlks]) hM.sraw,
    by rw [hlb]; exact hM.vsep, ?_, ?_, ?_,
    fun h => blkB (hM.blk h) (hlvB _ mL (by simp; omega)) (mapB _ mL (by simp; omega)), rk 704 (.inl rfl) hM.rx,
    rk 800 (.inr rfl) hM.rs⟩, ?_⟩
  · intro p hp
    have ho : p.1 + 8 ≤ 1376 ∧ ∀ i < 8, ¬MKFree (p.1 + i) := by
      simp only [wsK, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl <;> (dsimp only; exact ⟨by omega, fun i hi => by unfold MKFree; omega⟩)
    exact (fwordN hpre hk0 hS hf ho.1 fun i hi hb => ho.2 i hi (hB _ hb)).trans (hM.ws p hp)
  · rw [hf _ (hnb 6 (by omega) (by unfold MKFree; omega))]; exact hM.ne
  · rw [daFr_keep hf fun o ho => hnb o (by omega) (by unfold MKFree; omega)]; exact hM.da
  · exact lists_keepM hM.ls (Nat.le_refl _) (l_nw hM.blk) hf (fun r hr h0 => mapB r (mLs r hr) h0)
      (fun q hx => ⟨outB hM hS mL hx, fun ⟨r, hr, hin⟩ => outB hM hS (mLs r hr) hx hin⟩)
      fun r hr h0 => hlvB r (mLs r hr) h0
  · unfold mkBlks
    rw [hlb, hreg 704 (.inl rfl), hreg 800 (.inr rfl)]

end

end X86.Pilot.NodeAggChild

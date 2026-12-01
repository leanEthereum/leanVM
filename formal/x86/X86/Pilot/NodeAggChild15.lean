module

public import X86.Pilot.NodeAggChild14

/-!
# `Node::__aggregate_with`: the children's loop, the memory after 595 to 647's walks (the bundle)

`W631`: 595's memory `d0` (`MK`, `VS` of `i`, `VSepX` with the carried claim's and the sums' blocks, 336, 384, the
statement at 928) and the walks' change to `d` (`X631`: the frame words 72, 208, 272, the statement in slot `i`, the
empty claim in slot `2 i`, the carried claim's words in slot `2 i + 1`). Its consequences: the frame words outside
`B631` (`kw`), the blocks apart from the children's (`miss`), the earlier children's slots (`sk`, `ck`, `ckw`), the
carried claims (`car`).
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

variable [XHostV] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

/-- **595's memory `d0` and the walks' change to `d`.** -/
structure W631 (F : Fns) (m : MachineData) (i : Nat) (d0 d : DataMem) : Prop where
  hi : i < nCh m
  hk0 : Kept m.dmem d0
  M : MKw F m d0
  V : VS F m d0 i
  sep : VSw m d0 i [blkR d0 (fa m 384) 16, blkR d0 (fa m 336) 16]
  N : NewVec m d0 (fa m 336) 16
  sv : (cSumsM F m)[i]? = some (vecV d0 (fa m 336))
  D : DeferAt d0 (fa m 384) ((carried F m).getD i ([], 0)) ∧ NewBlk m.dmem 0 0 (blkR d0 (fa m 384) 16)
  st : elV d0 (fa m 928) 2 = (pisM F m).getD i []
  hf : SameOutside d0 d (X631 m d0 i)
  hk : Kept d0 d
  lv : ∀ q, live d q = live d0 q
  w208 : word d (fa m 208) = BitVec.ofNat 64 (i + 1)
  w272 : word d (fa m 272) = BitVec.ofNat 64 (2 * i + 2)
  w72 : word d (fa m 72) = PushKit.ptrAt d0 (fa m 256)
  sP : ∀ j < 4, word d (stP m d0 i + BitVec.ofNat 64 (8 * j)) = word d0 (fa m 928 + BitVec.ofNat 64 (8 * j))
  sE : WordsAt d (cSlot m d0 i 0) [(0, 0), (8, 8), (16, 0), (24, 0), (32, 0)]
  sC : ∀ j < 5, word d (cSlot m d0 i 40 + BitVec.ofNat 64 (8 * j)) = word d0 (fa m 384 + BitVec.ofNat 64 (8 * j))

namespace W631
variable {i : Nat} {d0 d : DataMem}

theorem hS (hpre : Pre K Kc F m) (h : W631 F m i d0 d) :
    OutMK B631 m d0 (word d0 (fa m 312)) (word d0 (fa m 560)) (word d0 (fa m 104)) (X631 m d0 i) :=
  outMK631 hpre h.M h.hk0 h.hi h.V.vp h.sep

theorem kw (hpre : Pre K Kc F m) (h : W631 F m i d0 d) {o : Nat} (ho : o + 8 ≤ 1376)
    (hb : ∀ t < 8, ¬B631 (o + t)) : word d (fa m o) = word d0 (fa m o) :=
  fwordN hpre h.hk0 (h.hS hpre) h.hf ho hb

theorem kb (hpre : Pre K Kc F m) (h : W631 F m i d0 d) {o : Nat} (ho : o < 1376) (hb : ¬B631 o) :
    d.get? (fa m o) = d0.get? (fa m o) :=
  h.hf _ (fbyteN hpre h.hk0 (h.hS hpre) ho hb)

theorem p192 (hpre : Pre K Kc F m) (h : W631 F m i d0 d) :
    PushKit.ptrAt d (fa m 192) = PushKit.ptrAt d0 (fa m 192) := by
  unfold PushKit.ptrAt; rw [fa_add]; exact h.kw hpre (o := 200) (by omega) (fun t _ => by unfold B631; omega)

theorem p256 (hpre : Pre K Kc F m) (h : W631 F m i d0 d) :
    PushKit.ptrAt d (fa m 256) = PushKit.ptrAt d0 (fa m 256) := by
  unfold PushKit.ptrAt; rw [fa_add]; exact h.kw hpre (o := 264) (by omega) (fun t _ => by unfold B631; omega)

theorem cs (hpre : Pre K Kc F m) (h : W631 F m i d0 d) (j s : Nat) : cSlot m d j s = cSlot m d0 j s := by
  unfold cSlot; rw [h.p256 hpre]

/-- **Blocks apart from the statements' and claims' blocks**, new since the entry, are kept. -/
theorem miss (hpre : Pre K Kc F m) (h : W631 F m i d0 d) (r : BitVec 64 × Nat)
    (hr : r = blkR d0 (fa m 384) 16 ∨ r = blkR d0 (fa m 336) 16 ∨ r = blkR d0 (fa m 280) 16 ∨
      ∃ j < i, r = blkR d0 (cSlot m d0 j 40) 16) (hn : NewBlk m.dmem 0 0 r) (hnw : NoWrap r.1 r.2) :
    ∀ q, InRange r.1 r.2 q → d.get? q = d0.get? q := fun q hq => by
  have hi := h.hi
  have pb := h.V.vp.pblk (by omega)
  have cb := h.V.vp.cblk (by omega)
  have h0 : r.2 ≠ 0 := fun e => by unfold InRange at hq; rw [e] at hq; omega
  obtain ⟨aP, aC⟩ := sep_vs (h.sep : VSepX _ _ _ _ _ _ _).1 r hr
  exact h.hf q (x631_out hpre h.hi h.V.vp (in_blk (P := fun q => m.dmem.get? q = none) (newBlk_fr hn) hq)
    (ap_out (aP h0 (by dsimp only; omega_only [hi])) hnw pb.nw hq)
    (ap_out (aC h0 (by dsimp only; omega_only [hi])) hnw cb.nw hq))

/-- The statements of children `< i` are kept. -/
theorem sk (hpre : Pre K Kc F m) (h : W631 F m i d0 d) {j : Nat} (hj : j < i) {x : Nat} (_h1 : 32 * j ≤ x)
    (h2 : x < 32 * j + 32) : d.get? (PushKit.ptrAt d0 (fa m 192) + BitVec.ofNat 64 x) =
      d0.get? (PushKit.ptrAt d0 (fa m 192) + BitVec.ofNat 64 x) := by
  have hi := h.hi
  have pb := h.V.vp.pblk (by omega)
  have pn : (PushKit.ptrAt d0 (fa m 192)).toNat + 32 * nCh m ≤ 2 ^ 64 := pb.nw
  refine h.hf _ (x631_stmt hpre hi h.V.vp (sep_pc (h.sep : VSepX _ _ _ _ _ _ _).1)
    (inR pb.nw (by omega_only [hj, h2, hi])) ?_)
  rw [toNat_add_ofNat _ _ (by omega_only [pn, hj, h2, hi])]; omega_only [h2, hj]

/-- The claims of children `< i` are kept. -/
theorem ck (hpre : Pre K Kc F m) (h : W631 F m i d0 d) {j : Nat} (hj : j < i) {x : Nat} (_h1 : 80 * j ≤ x)
    (h2 : x < 80 * j + 80) : d.get? (PushKit.ptrAt d0 (fa m 256) + BitVec.ofNat 64 x) =
      d0.get? (PushKit.ptrAt d0 (fa m 256) + BitVec.ofNat 64 x) := by
  have hi := h.hi
  have cb := h.V.vp.cblk (by omega)
  have cn : (PushKit.ptrAt d0 (fa m 256)).toNat + 80 * nCh m ≤ 2 ^ 64 := cb.nw
  refine h.hf _ (x631_claims hpre hi h.V.vp (sep_pc (h.sep : VSepX _ _ _ _ _ _ _).1)
    (inR cb.nw (by omega_only [hj, h2, hi])) ?_)
  rw [toNat_add_ofNat _ _ (by omega_only [cn, hj, h2, hi])]; omega_only [h2, hj]

theorem ckw (hpre : Pre K Kc F m) (h : W631 F m i d0 d) {j : Nat} (hj : j < i) {s o : Nat} (h2 : s + o + 8 ≤ 80) :
    word d (cSlot m d0 j s + BitVec.ofNat 64 o) = word d0 (cSlot m d0 j s + BitVec.ofNat 64 o) :=
  word_congr fun t ht => by unfold cSlot; rw [add3, add3]; exact h.ck hpre hj (by omega) (by omega)

/-- **The carried claims**: children `< i`'s kept, child `i`'s copied from 384. -/
theorem car (hpre : Pre K Kc F m) (h : W631 F m i d0 d) {j : Nat} (hj : j < i + 1) :
    (DeferAt d (cSlot m d0 j 40) ((carried F m).getD j ([], 0)) ∧
      NewBlk m.dmem 0 0 (blkR d (cSlot m d0 j 40) 16)) ∧
    blkR d (cSlot m d0 j 40) 16 = if j < i then blkR d0 (cSlot m d0 j 40) 16 else blkR d0 (fa m 384) 16 := by
  have hi := h.hi
  have cb := h.V.vp.cblk (by omega)
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
  · obtain ⟨hDj, hNj⟩ := h.V.vp.car j hj
    obtain ⟨D', E'⟩ := deferB_move hDj (fun t ht => h.ckw hpre hj (s := 40) (o := 8 * t) (by omega)) h.hk h.lv
      (fun h0 => (hDj.1.own h0).2.2.2.2.2)
      (fun q hq => h.miss hpre _ (.inr (.inr (.inr ⟨j, hj, rfl⟩))) hNj (blkR_nw hDj.1) q hq)
    simp only [hj, ↓reduceIte]
    exact ⟨⟨D', by rw [E']; exact hNj⟩, E'⟩
  · obtain ⟨-, aC⟩ := sep_vs (h.sep : VSepX _ _ _ _ _ _ _).1 _ (.inl rfl)
    obtain ⟨D', E'⟩ := deferB_move h.D.1 h.sC h.hk h.lv (fun h0 => by
        have cn : (PushKit.ptrAt d0 (fa m 256)).toNat + 80 * nCh m ≤ 2 ^ 64 := cb.nw
        have a := aC (by simp only [blkR, blkAt, ite_eq_right h0]; omega_only [h0])
          (by dsimp only; omega_only [hi])
        simp only [blkR, blkAt, ite_eq_right h0] at a
        unfold Apart at a ⊢
        unfold cSlot
        rw [toNat_add_ofNat _ _ (by omega_only [cn, hi])]
        omega_only [a, cn, hi])
      (fun q hq => h.miss hpre _ (.inl rfl) h.D.2 (blkR_nw h.D.1.1) q hq)
    simp only [Nat.lt_irrefl, ↓reduceIte]
    exact ⟨⟨D', by rw [E']; exact h.D.2⟩, E'⟩

end W631

end

end X86.Pilot.NodeAggChild

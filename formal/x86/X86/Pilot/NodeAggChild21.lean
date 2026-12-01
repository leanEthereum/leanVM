module

public import X86.Pilot.NodeAggChild20

/-!
# `Node::__aggregate_with`: the children's loop, a move of the sums' block

`G280`: the vectors at `d1` and a change to `d2` that may move the sums' block at 280 (`SewX`, the new block's bytes
the old block's or not data memory before, the registry kept but at the two blocks, data kept outside the old block):
`spec_extend_with` and `reserve` both make one. Its consequences: the change outside `MK` (`out`), the registry kept
at data bytes outside it (`lvR`) and at entry data (`lvE`), frame words kept (`kw`), blocks missed (`vec_miss`), the
carried claim's sums at 336 kept (`s336k`). `S647`: `spec_extend_with(280, n, 0)`'s result (`Room`, the length
`len + n`, the zeros), its move (`g`), the sums' vector at 280 (`s280`) with child `i`'s zeros (`z280`).
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

variable [XHostV] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

/-- **A move of the sums' block** from `d1` to `d2`: the vectors at `d1` (`MK`, `VP` of `i + 1`, the sums' vector, the
carried claim's sums at 336, `VSepX`), the change (`SewX`), the new block's bytes the old block's or not data memory
before, its capacity nonzero, the registry kept but at the two blocks, data kept outside the old block. -/
structure G280 (F : Fns) (K : Nat) (m : MachineData) (i : Nat) (d1 d2 : DataMem) : Prop where
  hi : i < nCh m
  hk1 : Kept m.dmem d1
  mem : MKw F m d1
  vp : VP F m d1 (i + 1)
  sv : VecAt d1 (fa m 280) 16
  sfr : NewBlk m.dmem 0 0 (blkR d1 (fa m 280) 16)
  s336 : NewVec m d1 (fa m 336) 16
  sep : VSw m d1 (i + 1) [blkR d1 (fa m 336) 16]
  hf : SameOutside d1 d2 (SewX K m d1 d2)
  hR : NewBlk d1 (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) (ptrAt d2 (fa m 280), capAt d2 (fa m 280) * 16)
  c2 : capAt d2 (fa m 280) ≠ 0
  nw2 : NoWrap (ptrAt d2 (fa m 280)) (capAt d2 (fa m 280) * 16)
  lk : ∀ q, (capAt d1 (fa m 280) ≠ 0 → q ≠ ptrAt d1 (fa m 280)) → q ≠ ptrAt d2 (fa m 280) →
    live d2 q = live d1 q
  dk : ∀ q, ¬InRange (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) q → (d1.get? q).isSome → (d2.get? q).isSome

namespace G280
variable {i : Nat} {d1 d2 : DataMem}

omit [XHostV] in
theorem lvR (h : G280 F K m i d1 d2) : ∀ q, ¬SewX K m d1 d2 q → live d2 q = live d1 q :=
  sew_lvR h.sv h.nw2 h.c2 h.lk

omit [XHostV] in
theorem lvE (h : G280 F K m i d1 d2) : ∀ q, (m.dmem.get? q).isSome → live d2 q = live d1 q :=
  sew_lvE h.hk1 h.sfr h.hR h.c2 h.lk

omit [XHostV] in
/-- The sums' old block apart from every other block. -/
theorem sr (h : G280 F K m i d1 d2) :
    SR (blkR d1 (fa m 336) 16) (blkR d1 (fa m 280) 16) ∧
      SR (ptrAt d1 (fa m 192), 32 * nCh m) (blkR d1 (fa m 280) 16) ∧
      SR (ptrAt d1 (fa m 256), 80 * nCh m) (blkR d1 (fa m 280) 16) ∧
      ∀ j < i + 1, SR (blkR d1 (cSlot m d1 j 40) 16) (blkR d1 (fa m 280) 16) :=
  sep280 (h.sep : VSepX _ _ _ _ _ _ _).1

theorem out (hpre : Pre K Kc F m) (h : G280 F K m i d1 d2) :
    OutMK B280 m d1 (word d1 (fa m 312)) (word d1 (fa m 560)) (word d1 (fa m 104)) (SewX K m d1 d2) :=
  sewX_out hpre h.hk1 h.sfr h.hR h.sv h.mem fun r hr hb hr0 =>
    (h.sep : VSepX _ _ _ _ _ _ _).2 r hr _ (by simp [vsBlks]) hb hr0

/-- A frame word outside the header kept. -/
theorem kw (hpre : Pre K Kc F m) (h : G280 F K m i d1 d2) {o : Nat} (ho : o + 8 ≤ 1376)
    (hb : o + 8 ≤ 280 ∨ 304 ≤ o) :
    word d2 (fa m o) = word d1 (fa m o) :=
  fwordN hpre h.hk1 (h.out hpre) h.hf ho fun t _ => by unfold B280; omega

/-- A vector's block new since the entry, apart from the old block, misses the change. -/
theorem vec_miss (hpre : Pre K Kc F m) (h : G280 F K m i d1 d2) {o : BitVec 64} (hv : VecAt d1 o 16)
    (hN : NewBlk m.dmem 0 0 (blkR d1 o 16)) (hs : SR (blkR d1 o 16) (blkR d1 (fa m 280) 16)) :
    ∀ q, InRange (ptrAt d1 o) (blkAt d1 o 16) q → ¬SewX K m d1 d2 q := fun q hq => by
  by_cases h0 : capAt d1 o = 0
  · unfold blkAt at hq; rw [ite_eq_left h0] at hq; unfold InRange at hq; omega
  · have e : blkAt d1 o 16 = capAt d1 o * 16 := by unfold blkAt; rw [ite_eq_right h0]
    obtain ⟨-, -, o3, o4, o5, -⟩ := hv.own h0
    have hfr := newBlk_fr hN
    simp only [blkR, e] at hfr hs
    rw [e] at hq
    exact sewX_miss hpre h.hk1 h.sfr h.hR h.sv o3 hfr o5 o4 hs q hq

/-- A frame byte is not in the new block. -/
theorem fr_new (hpre : Pre K Kc F m) (h : G280 F K m i d1 d2) {o : Nat} (ho : o < 1376) :
    ¬InRange (ptrAt d2 (fa m 280)) (capAt d2 (fa m 280) * 16) (fa m o) := fun hin => by
  have hq := in_blk (P := fun q => ¬InRange (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) q → d1.get? q = none)
    h.hR hin
  by_cases hx : InRange (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) (fa m o)
  · have := fr_some hpre (Kept.refl _) ho
    rw [in_blk (P := fun q => m.dmem.get? q = none) (newBlk_fr h.sfr) hx] at this
    exact absurd this (by decide)
  · have := fr_some hpre h.hk1 ho
    rw [hq hx] at this
    exact absurd this (by decide)

/-- **The carried claim's sums at 336 kept.** -/
theorem s336k (hpre : Pre K Kc F m) (h : G280 F K m i d1 d2) :
    NewVec m d2 (fa m 336) 16 ∧ blkR d2 (fa m 336) 16 = blkR d1 (fa m 336) 16 ∧
      vecV d2 (fa m 336) = vecV d1 (fa m 336) := by
  have hH : HdrEq d1 (fa m 336) d2 (fa m 336) := hdr_eqX h.hf fun j hj => by
    rw [fa_add]; exact fbyteN hpre h.hk1 (h.out hpre) (o := 336 + j) (by omega) (by unfold B280; omega)
  have N := h.s336
  have hx := h.vec_miss hpre N.1 N.2 h.sr.1
  refine ⟨⟨vec_moveM N.1 hH (fun h0 => mapped_out h.hf (N.1.own h0).2.2.1 fun t ht => hx _ (inBlk N.1 h0 ht))
    (fun h0 => by
      have := inBlk N.1 h0 (t := 0) (Nat.pos_of_ne_zero (Nat.mul_ne_zero h0 (by omega)))
      rw [BitVec.add_zero] at this
      exact h.lvR _ (hx _ this))
    (fun h0 => (N.1.own h0).2.2.2.2.2), by rw [blkR_move hH]; exact N.2⟩, blkR_move hH,
    vecV_keepX h.hf N.1 hH hx⟩

end G280

/-- **Around `spec_extend_with` of the sums**: 631's memory `d1` at the call, the call's result `d2`. -/
structure S647 (F : Fns) (K : Nat) (m : MachineData) (i : Nat) (d1 d2 : DataMem) : Prop where
  hi : i < nCh m
  hk1 : Kept m.dmem d1
  M : M631 F m i d1
  hn : lenAt d1 (fa m 336) ≠ 0
  bnd : lenAt d1 (fa m 280) + lenAt d1 (fa m 336) < 2 ^ 40
  room : ExtKit.Room 16 (lenAt d1 (fa m 336)) d1 d2 (fa m 280)
  len : word d2 (fa m 280 + BitVec.ofNat 64 16) = BitVec.ofNat 64 (lenAt d1 (fa m 280) + lenAt d1 (fa m 336))
  el : ∀ t < lenAt d1 (fa m 336),
    word d2 (ptrAt d2 (fa m 280) + BitVec.ofNat 64 (16 * (lenAt d1 (fa m 280) + t))) = 0 ∧
      word d2 (ptrAt d2 (fa m 280) + BitVec.ofNat 64 (16 * (lenAt d1 (fa m 280) + t) + 8)) = 0
  hf : SameOutside d1 d2 (SewX K m d1 d2)
  lk : ∀ q, (capAt d1 (fa m 280) ≠ 0 → q ≠ ptrAt d1 (fa m 280)) → q ≠ ptrAt d2 (fa m 280) →
    live d2 q = live d1 q
  dk : ∀ q, ¬InRange (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) q → (d1.get? q).isSome → (d2.get? q).isSome

namespace S647
variable {i : Nat} {d1 d2 : DataMem}

omit [XHostV] in
theorem hR (h : S647 F K m i d1 d2) :
    NewBlk d1 (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) (ptrAt d2 (fa m 280), capAt d2 (fa m 280) * 16) :=
  h.room.fresh

omit [XHostV] in
theorem c2 (h : S647 F K m i d1 d2) : capAt d2 (fa m 280) ≠ 0 := by
  have := h.room.room; have := h.hn
  show ExtKit.capW d2 (fa m 280) ≠ 0
  omega

omit [XHostV] in
theorem nw2 (h : S647 F K m i d1 d2) : NoWrap (ptrAt d2 (fa m 280)) (capAt d2 (fa m 280) * 16) :=
  (h.room.buf h.c2).2.1

omit [XHostV] in
theorem l2 (h : S647 F K m i d1 d2) : lenAt d2 (fa m 280) = lenAt d1 (fa m 280) + lenAt d1 (fa m 336) := by
  unfold lenAt; rw [h.len, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := h.bnd; omega)

omit [XHostV] in
/-- The move it makes. -/
theorem g (h : S647 F K m i d1 d2) : G280 F K m i d1 d2 :=
  ⟨h.hi, h.hk1, h.M.mem, h.M.vp, h.M.sv, h.M.sfr, h.M.s336, h.M.sep, h.hf, h.hR, h.c2, h.nw2, h.lk, h.dk⟩

/-- **The sums' vector after the call**, its block new since the entry. -/
theorem s280 (hpre : Pre K Kc F m) (h : S647 F K m i d1 d2) : NewVec m d2 (fa m 280) 16 := by
  obtain ⟨p0, pnw, pm, pg, pl⟩ := h.room.buf h.c2
  have hc := h.c2
  refine ⟨⟨by rw [h.l2]; exact h.room.room, h.room.capOk, fun _ => ⟨p0, pl, pm, pnw, pg, ?_⟩⟩,
    fun t ht _ => ?_⟩
  · refine (apart_of_out pnw (Nat.pos_of_ne_zero (Nat.mul_ne_zero hc (by omega))) (by omega) fun j hj hin => ?_)
    rw [fa_add] at hin
    exact h.g.fr_new hpre (o := 280 + j) (by omega) hin
  · have e : blkAt d2 (fa m 280) 16 = capAt d2 (fa m 280) * 16 := by unfold blkAt; rw [ite_eq_right hc]
    have ht' : t < capAt d2 (fa m 280) * 16 := by rw [← e]; exact ht
    have hin := inR pnw ht'
    by_cases hx : InRange (ptrAt d1 (fa m 280)) (blkAt d1 (fa m 280) 16) (ptrAt d2 (fa m 280) + BitVec.ofNat 64 t)
    · exact in_blk (P := fun q => m.dmem.get? q = none) (newBlk_fr h.M.sfr) hx
    · exact none_of_kept h.hk1 (h.hR t ht' hx)

omit [XHostV] in
/-- **The sums after the call**: children `< i`'s, then child `i`'s zeros. -/
theorem z280 (h : S647 F K m i d1 d2) :
    vecV d2 (fa m 280) = sumsOf ((cSumsM F m).take i) ++ List.replicate (lenAt d1 (fa m 336)) 0 := by
  have hk := h.room.keep
  unfold vecV elV
  rw [h.l2, List.range_add, List.map_append, List.map_map]
  congr 1
  · rw [← h.M.sc]
    unfold vecV elV
    refine List.map_congr_left fun t ht => ?_
    have := List.mem_range.mp ht
    have w8 : word d2 (ptrAt d2 (fa m 280) + BitVec.ofNat 64 (16 * t + 8)) =
        word d1 (ptrAt d1 (fa m 280) + BitVec.ofNat 64 (16 * t + 8)) := word_shift fun j hj => by
      rw [add3, add3]; exact hk _ (by show 16 * t + 8 + j < lenAt d1 (fa m 280) * 16; omega)
    have w0 : word d2 (ptrAt d2 (fa m 280) + BitVec.ofNat 64 (16 * t)) =
        word d1 (ptrAt d1 (fa m 280) + BitVec.ofNat 64 (16 * t)) := word_shift fun j hj => by
      rw [add3, add3]; exact hk _ (by show 16 * t + j < lenAt d1 (fa m 280) * 16; omega)
    unfold word128
    rw [add3, add3, w8, w0]
  · refine List.eq_replicate_iff.mpr ⟨by simp, fun b hb => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hb
    have ht' := List.mem_range.mp ht
    obtain ⟨e0, e8⟩ := h.el t ht'
    show word d2 (ptrAt d2 (fa m 280) + BitVec.ofNat 64 (16 * (lenAt d1 (fa m 280) + t)) + BitVec.ofNat 64 8) ++
      word d2 (ptrAt d2 (fa m 280) + BitVec.ofNat 64 (16 * (lenAt d1 (fa m 280) + t))) = (0 : BitVec 128)
    rw [add3, e8, e0]
    decide

end S647


end

end X86.Pilot.NodeAggChild

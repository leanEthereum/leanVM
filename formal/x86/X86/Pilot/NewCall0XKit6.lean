module

public import X86.Pilot.NewCall0XKit5
public import X86.Pilot.STHLvKit

/-!
# `__aggregate_with`'s witness task (`New_call`): a leanXMSS slot's `Hints::push` call

`sep_mk`: the separated list `Hints::push`'s precondition asks, from its pairs. `blks_move`, `vat_move`: the hints'
blocks and a vector `VAt` through a change missing their headers, of bytes data memory at the head. `hat_push2`: the
hints `HAt` through a push whose new blocks' bytes come from blocks fresh since the head. `ph_call`: from a walk's call
to `Hints::push(&hints, name, &entry)` (the entry the vector at frame 576, the walk writing only the return address),
given `STHLv.PH 328`: back at the return with `XB`, the hints `hPush hs name es` (`HAt`), the callee-saved
registers and the frame outside the hints' header (`FK`).
-/

namespace X86.Pilot.NewCall0XKit6

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NewCall0Model
  X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XPacked X86.Pilot.STHPush

@[expose] public section

/-- **A separated list** of four ranges, a separated list, and two more. -/
theorem sep_mk {a b c e w g : BitVec 64 × Nat} {L : List (BitVec 64 × Nat)} (hL : Sep L)
    (ab : SR a b) (ac : SR a c) (ae : SR a e) (aL : ∀ x ∈ L, SR a x) (aw : SR a w) (ag : SR a g)
    (bc : SR b c) (be : SR b e) (bL : ∀ x ∈ L, SR b x) (bw : SR b w) (bg : SR b g)
    (ce : SR c e) (cL : ∀ x ∈ L, SR c x) (cw : SR c w) (cg : SR c g)
    (eL : ∀ x ∈ L, SR e x) (ew : SR e w) (eg : SR e g)
    (Lw : ∀ x ∈ L, SR x w) (Lg : ∀ x ∈ L, SR x g) (wg : SR w g) :
    Sep (a :: b :: c :: e :: L ++ [w, g]) := by
  have tail : Sep (L ++ [w, g]) := List.pairwise_append.mpr ⟨hL, List.pairwise_cons.mpr ⟨fun y hy => by
      simp only [List.mem_singleton] at hy; subst hy; exact wg, List.pairwise_singleton _ _⟩,
    fun x hx y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact Lw x hx
      · exact Lg x hx⟩
  have mem : ∀ (P : BitVec 64 × Nat → Prop), (∀ x ∈ L, P x) → P w → P g → ∀ y ∈ L ++ [w, g], P y :=
    fun _ hL hw hg y hy => by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with hy | rfl | rfl
      · exact hL y hy
      · exact hw
      · exact hg
  show Sep (a :: b :: c :: e :: (L ++ [w, g]))
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
    List.pairwise_cons.mpr ⟨mem (SR e) eL ew eg, tail⟩⟩⟩⟩
  · intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | rfl | rfl | hy
    · exact ab
    · exact ac
    · exact ae
    · exact mem (SR a) aL aw ag y hy
  · intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | rfl | hy
    · exact bc
    · exact be
    · exact mem (SR b) bL bw bg y hy
  · intro y hy
    simp only [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ce
    · exact mem (SR c) cL cw cg y hy

variable [AllocModel] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **The hints' blocks** through a change missing their header, of bytes data memory at the head. -/
theorem blks_move {d d' : DataMem} {v : BitVec 64} {hs : List Strm} (h : HAt d0 d v hs) {Y : BitVec 64 → Prop}
    (hf : SameOutside d d' Y) (hv : ∀ k < 24, ¬Y (v + BitVec.ofNat 64 k)) (hY : ∀ q, Y q → (d0.get? q).isSome)
    (hlv : ∀ q, d0.get? q = none → live d' q = live d q) : hBlksOf d' v hs = hBlksOf d v hs := by
  obtain ⟨hH, hS, hF⟩ := h
  have hsep : Sep (hBlksOf d v hs) := (List.pairwise_cons.mp hS).2
  have hbk : ∀ r ∈ hBlksOf d v hs, STHPush.BK d d' r := fun r hr hne => by
    have fb := hF r hr hne
    refine ⟨fun k hk => hf _ fun hy => ?_, hlv _ (by have := fb.fresh 0 fb.pos; rwa [BitVec.add_zero] at this)⟩
    have := hY _ hy
    rw [fb.fresh k hk] at this
    exact absurd this (by decide)
  exact (STHPush.hints_keep hH hsep (fun k hk => hf _ (hv k hk)) hbk).2

/-- **A vector `VAt`** through a change missing its header, of bytes data memory at the head. -/
theorem vat_move {d d' : DataMem} {e : BitVec 64} {es : List V} (h : VAt d0 d e es) {Y : BitVec 64 → Prop}
    (hf : SameOutside d d' Y) (he : ∀ k < 24, ¬Y (e + BitVec.ofNat 64 k)) (hY : ∀ q, Y q → (d0.get? q).isSome)
    (hlv : ∀ q, d0.get? q = none → live d' q = live d q) :
    VAt d0 d' e es ∧ ptrAt d' e = ptrAt d e ∧ capAt d' e = capAt d e := by
  obtain ⟨hV, hes, hF⟩ := h
  have hw : KB d d' e 24 := fun k hk => hf _ (he k hk)
  obtain ⟨c, p, l⟩ := hdr_at (x := e) (x' := e) hw (Nat.le_refl _)
  have hc : capAt d' e = capAt d e := by unfold capAt; rw [c]
  have hb : BK d d' (blkR d e 16) := fun hne => by
    have h0 : capAt d e ≠ 0 := fun h0 => hne (by simp only [blkR, blkAt, h0, ↓reduceIte])
    have fb := hF h0
    rw [blk_of h0]
    refine ⟨fun k hk => hf _ fun hy => ?_, hlv _ (by have := fb.fresh 0 fb.pos; rwa [BitVec.add_zero] at this)⟩
    have := hY _ hy
    rw [fb.fresh k hk] at this
    exact absurd this (by decide)
  refine ⟨⟨vec_keep hV (by decide) hw hb, by rw [vecV_move hV p l hb]; exact hes, fun h0 => ?_⟩, p, hc⟩
  rw [hc] at h0
  rw [hc, p]
  have fb := hF h0
  have hb' := hb (by rw [blk_of h0]; exact Nat.mul_ne_zero h0 (by decide))
  rw [blk_of h0] at hb'
  exact ⟨fb.pos, fb.nw, fun j hj => by rw [hb'.1 j hj]; exact fb.map j hj, fb.rg, fb.fresh,
    by rw [hb'.2]; exact fb.lv⟩

omit [AllocModel] in
/-- A vector's block, as a range apart from `x`. -/
theorem vat_sr {d : DataMem} {e : BitVec 64} {x : BitVec 64 × Nat}
    (hx : x.2 ≠ 0 → capAt d e ≠ 0 → Apart (ptrAt d e) (capAt d e * 16) x.1 x.2) : SR (blkR d e 16) x :=
  fun hb hx' => by
    have h0 : capAt d e ≠ 0 := fun h0 => hb (by simp only [blkR, blkAt, h0, ↓reduceIte])
    rw [blk_of h0]
    exact hx hx' h0

/-- A vector's block fresh since the head: apart from data memory at the head. -/
theorem vat_fresh {d : DataMem} {e a : BitVec 64} {es : List V} {n : Nat} (h : VAt d0 d e es) (hm : Mapped d0 a n)
    (hn : 0 < n) (h0 : capAt d e ≠ 0) : Apart (ptrAt d e) (capAt d e * 16) a n :=
  have fb := h.2.2 h0
  apart_fresh fb.pos hn fb.nw fb.fresh hm

/-- **The hints through a push** whose new blocks' bytes are in blocks `L` fresh since the head or not data memory. -/
theorem hat_push2 {d d' : DataMem} {v : BitVec 64} {hs' : List Strm} {L : List (BitVec 64 × Nat)}
    (hL : ∀ q, InAny L q → d0.get? q = none) (hk : Kept d0 d)
    (hH : HintsAt d' v hs') (hS : Sep ((v, 24) :: hBlksOf d' v hs'))
    (hb : ∀ r ∈ hBlksOf d' v hs', r.2 ≠ 0 →
      NoWrap r.1 r.2 ∧ Mapped d' r.1 r.2 ∧ Apart r.1 r.2 base size ∧ live d' r.1 = some r.2 ∧
      ∀ j < r.2, InAny L (r.1 + BitVec.ofNat 64 j) ∨ d.get? (r.1 + BitVec.ofNat 64 j) = none) :
    HAt d0 d' v hs' := by
  refine ⟨hH, hS, fun x hx hne => ?_⟩
  obtain ⟨nw, mp, rg, lv, bt⟩ := hb x hx hne
  refine ⟨Nat.pos_of_ne_zero hne, nw, mp, rg, fun j hj => ?_, lv⟩
  rcases bt j hj with hin | hn
  · exact hL _ hin
  · exact STPush.none_of_kept hk hn

end

end X86.Pilot.NewCall0XKit6

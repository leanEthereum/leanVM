module

public import X86.Pilot.NC10Stage2Kit
public import X86.Pilot.NC10RowCuts

/-!
# `New_call_10`'s row: what a write of the row's slots keeps

A step of the row writes the frame and slots `k0 .. k0 + n` of row `i` (`XS`): `staged`'s bytes, which were not data
memory at the entry. `Fix.slots` carries the row's `Fix`, `SlotsW.keep` the slots written before, `staged_next` the
row once every slot holds its value.
-/

namespace X86.Pilot.NC10RowKit

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NC10Model X86.Pilot.NC10StageModel X86.Pilot.NC10StageKit
open X86.Pilot.NC10Stage2Kit X86.Pilot.NC10RowModel X86.Pilot.NC10RowCuts X86.Pilot.NC10Entry

@[expose] public section

/-- The frame and row `i`'s slots `k0 .. k0 + n`. -/
def XS (m : MachineData) (p : BitVec 64) (i k0 n : Nat) (x : BitVec 64) : Prop :=
  InRange (G m) 384 x ∨ InRange (vP m p i + BitVec.ofNat 64 (8 * k0)) (8 * n) x

theorem vP_add (m : MachineData) (p : BitVec 64) (i k : Nat) :
    vP m p i + BitVec.ofNat 64 (8 * k) = p + BitVec.ofNat 64 (8 * (widthOf m * i + k)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

/-- Two ranges of a block that does not wrap, apart as offsets, are apart as bytes. -/
theorem blk_dis {p x : BitVec 64} {C a b n : Nat} (hN : NoWrap p C) (ha : a + 8 ≤ C) (hb : b + n ≤ C)
    (hd : a + 8 ≤ b ∨ b + n ≤ a) (hx : InRange (p + BitVec.ofNat 64 b) n x) :
    ¬InRange (p + BitVec.ofNat 64 a) 8 x := by
  unfold NoWrap at hN
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd hx (by unfold InRange; omega)
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hx
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- A range of a block in the block. -/
theorem blk_in {p x : BitVec 64} {C b n : Nat} (hN : NoWrap p C) (hb : b + n ≤ C)
    (hx : InRange (p + BitVec.ofNat 64 b) n x) : InRange p C x := by
  unfold NoWrap at hN
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd hx (by unfold InRange; omega)
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hx
  rw [inRange_iff hN]
  omega

section
variable [AllocModel]

/-- A byte of `staged` was not data memory at the entry. -/
theorem stg_none {m : MachineData} {d : DataMem} {c p : BitVec 64} (hS : Stg m d c p) (hc : c ≠ 0) {x : BitVec 64}
    (hx : InRange p (8 * c.toNat) x) : m.dmem.get? x = none := by
  have e := (hS.blk hc).2.2.2.2.1 _ hx
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at e

/-- Row `i`'s slots `k0 .. k0 + n` in `staged`. -/
theorem xs_in {m : MachineData} {d : DataMem} {c p : BitVec 64} (hS : Stg m d c p) (hc : c ≠ 0) {i k0 n : Nat}
    (hi : i < 64) (hk : k0 + n ≤ widthOf m) {x : BitVec 64}
    (hx : InRange (vP m p i + BitVec.ofNat 64 (8 * k0)) (8 * n) x) :
    InRange p (8 * c.toNat) x := by
  rw [vP_add] at hx
  have hg := hS.ge
  have h1 : widthOf m * (i + 1) ≤ widthOf m * 64 := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at h1
  exact blk_in (hS.blk hc).2.1 (by omega) hx

/-- Slot `k` of row `i`: data memory, not wrapping, in `staged`. -/
theorem stg_slot {m : MachineData} {d : DataMem} {c p : BitVec 64} (hS : Stg m d c p) (hc : c ≠ 0) {i k : Nat}
    (hi : i < 64) (hk : k < widthOf m) : Mapped d (vP m p i + BitVec.ofNat 64 (8 * k)) 8 ∧
    NoWrap (vP m p i + BitVec.ofNat 64 (8 * k)) 8 ∧
    (vP m p i + BitVec.ofNat 64 (8 * k)).toNat = p.toNat + 8 * (widthOf m * i + k) ∧
    8 * (widthOf m * i + k) + 8 ≤ 8 * c.toNat := by
  have hg := hS.ge
  have h1 : widthOf m * (i + 1) ≤ widthOf m * 64 := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at h1
  have hN := (hS.blk hc).2.1
  have hM := (hS.blk hc).2.2.1
  unfold NoWrap at hN
  rw [vP_add]
  have e : (p + BitVec.ofNat 64 (8 * (widthOf m * i + k))).toNat = p.toNat + 8 * (widthOf m * i + k) :=
    toNat_add_ofNat _ _ (by omega)
  refine ⟨fun x hx => ?_, by unfold NoWrap; omega, e, by omega⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hM _ (by omega)

/-- Slot `k` of row `i` is apart from a range the entry had mapped. -/
theorem slot_apart {m : MachineData} {d : DataMem} {c p : BitVec 64} (hS : Stg m d c p) (hc : c ≠ 0) {i k : Nat}
    (hi : i < 64) (hk : k < widthOf m) {a : BitVec 64} {n : Nat} (hm : Mapped m.dmem a n) (hn : 0 < n) :
    (vP m p i + BitVec.ofNat 64 (8 * k)).toNat + 8 ≤ a.toNat ∨
      a.toNat + n ≤ (vP m p i + BitVec.ofNat 64 (8 * k)).toNat := by
  obtain ⟨-, -, e, h⟩ := stg_slot hS hc hi hk
  have a1 := stg_apart hS hc hm hn
  unfold Apart at a1
  omega

/-- What a step writing the frame and row `i`'s slots misses: data memory at the entry, the registry. -/
theorem xs_none {m : MachineData} {d : DataMem} {c p : BitVec 64} (hS : Stg m d c p) (hc : c ≠ 0)
    {i k0 n : Nat} (hi : i < 64) (hk : k0 + n ≤ widthOf m) {x : BitVec 64} (hx : XS m p i k0 n x) :
    InRange (G m) 384 x ∨ m.dmem.get? x = none :=
  hx.elim .inl fun hx => .inr (stg_none hS hc (xs_in hS hc hi hk hx))

theorem xs_reg {m : MachineData} (hpre : Pre m) {d : DataMem} {c p : BitVec 64} (hS : Stg m d c p) (hc : c ≠ 0)
    {i k0 n : Nat} (hi : i < 64) (hk : k0 + n ≤ widthOf m) {x : BitVec 64} (hx : XS m p i k0 n x) :
    ¬InRange base size x := by
  rcases hx with hx | hx
  · exact g_reg hpre hx
  · have hin := xs_in hS hc hi hk hx
    have a := (hS.blk hc).2.2.2.1
    have hN := (hS.blk hc).2.1
    have b0 := base_nw (self := ‹AllocModel›)
    exact not_in hN b0 a hin

/-- A word whose bytes were data memory at the entry is missed by such a step. -/
theorem xs_word {m : MachineData} {d d' : DataMem} {c p : BitVec 64} (hS : Stg m d c p) (hc : c ≠ 0)
    {i k0 n : Nat} (hi : i < 64) (hk : k0 + n ≤ widthOf m) (hf : SameOutside d d' (XS m p i k0 n)) {a : BitVec 64}
    (hG : ∀ x, InRange (G m) 384 x → ¬InRange a 8 x) (hm : ∀ x, InRange a 8 x → (m.dmem.get? x).isSome) :
    word d' a = word d a :=
  word_keep hf fun x hx hx' => (xs_none hS hc hi hk hx).elim (fun h => hG x h hx') fun h => by
    have := hm x hx'
    rw [h] at this
    exact absurd this (by decide)

/-- A word of `staged` apart from the slots written, through such a step. -/
theorem xs_stg {m : MachineData} (hpre : Pre m) {d d' : DataMem} {c p : BitVec 64} (hS : Stg m d c p) (hc : c ≠ 0)
    {i k0 n : Nat} (hi : i < 64) (hk : k0 + n ≤ widthOf m) (hf : SameOutside d d' (XS m p i k0 n)) {a : Nat}
    (ha : a + 8 ≤ 8 * c.toNat) (hd : a + 8 ≤ 8 * (widthOf m * i + k0) ∨ 8 * (widthOf m * i + k0 + n) ≤ a) :
    word d' (p + BitVec.ofNat 64 a) = word d (p + BitVec.ofNat 64 a) := by
  have hg := hS.ge
  have h1 : widthOf m * (i + 1) ≤ widthOf m * 64 := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at h1
  refine word_keep hf fun x hx hx' => ?_
  rcases hx with hx | hx
  · have hin := blk_in (hS.blk hc).2.1 ha hx'
    have := g_some hpre hx
    rw [stg_none hS hc hin] at this
    exact absurd this (by decide)
  · rw [vP_add] at hx
    exact blk_dis (hS.blk hc).2.1 ha (by omega) (by omega) hx hx'

/-- **A row's `Fix` through a step** writing the frame and slots `k0 .. k0 + n` of row `i`. -/
theorem _root_.X86.Pilot.NC10RowCuts.Fix.slots {cv : Cv} {m : MachineData} (hpre : Pre m) (hb : BPc m) {t j : Nat}
    {c p : BitVec 64} {i : Nat} {st st' : MachineState} (h : Fix cv m t j c p i st) {k0 n : Nat}
    (hk : k0 + n ≤ widthOf m) (hf : SameOutside st.data.dmem st'.data.dmem (XS m p i k0 n))
    (hkp : Kept st.data.dmem st'.data.dmem) (hsp : rspOf st'.data = G m + BitVec.ofNat 64 8) :
    Fix cv m t j c p i st' := by
  have ht : InT m t := ⟨h.lo, h.hi⟩
  obtain ⟨s1, s2, s3⟩ := sl_le h.jlt
  have hi : i < 64 := by have := h.ilt; omega
  have hc := stg_c h.stg hb.wPos
  have hcol : ∀ t', InT m t' → ∀ k < nch m t', ∀ i', i' < colN m t' k →
      word st'.data.dmem (colP m t' k + BitVec.ofNat 64 (8 * i')) =
        word st.data.dmem (colP m t' k + BitVec.ofNat 64 (8 * i')) := fun t' ht' k hk' i' hi' =>
    xs_word h.stg hc hi hk hf (fun _ hx => g_col hpre ht' hk' hi' hx) fun _ hx => col_some hpre ht' hk' hi' hx
  refine ⟨h.lo, h.hi, h.jlt, h.ilt, hsp, h.stg.keep hkp (live_keep hf fun x hx => xs_reg hpre h.stg hc hi hk hx),
    (h.frame.trans hf).mono fun x hx => hx.elim id fun hx =>
      (xs_none h.stg hc hi hk hx).elim (g_xt hpre) fun h => .inr (.inr (.inl h)),
    fun t' h1 h2 k hk' i' hi' hl => ?_, fun k hk' i' hi' hl => ?_, fun i' hi' k hk' => ?_⟩
  · have ht' : InT m t' := ⟨h1, by have := h.hi; omega⟩
    have := hpre.colLen t' ht' k hk'
    exact (hcol t' ht' k hk' i' (by omega)).trans (h.done t' h1 h2 k hk' i' hi' hl)
  · have := hpre.colLen t ht k hk'
    exact (hcol t ht k hk' i' (by omega)).trans (h.cur k hk' i' hi' hl)
  · have hn := hb.nchW t ht
    have hg := h.stg.ge
    have h1 : widthOf m * (i' + 1) ≤ widthOf m * i := Nat.mul_le_mul_left _ (by omega)
    have h2 : widthOf m * (i + 1) ≤ widthOf m * 64 := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at h1 h2
    exact (xs_stg hpre h.stg hc hi hk hf (a := 8 * (widthOf m * i' + k)) (by omega) (.inl (by omega))).trans
      (h.stgd i' hi' k hk')

/-- **Slots written before, through a step** writing others. -/
theorem SlotsW.keep {cv : Cv} {m : MachineData} (hpre : Pre m) {t j : Nat} {c p : BitVec 64} {i : Nat}
    {st st' : MachineState} (h : Fix cv m t j c p i st) (hb : BPc m) {k0 n : Nat} (hk : k0 + n ≤ widthOf m)
    (hf : SameOutside st.data.dmem st'.data.dmem (XS m p i k0 n)) {R : Nat} {D : Nat → Prop}
    (hD : ∀ k, D k → k < k0 ∨ k0 + n ≤ k) (hs : SlotsW cv m R (vP m p i) D st.data.dmem) :
    SlotsW cv m R (vP m p i) D st'.data.dmem := fun k hkw hk' => by
  obtain ⟨s1, s2, s3⟩ := sl_le h.jlt
  have hi : i < 64 := by have := h.ilt; omega
  have hc := stg_c h.stg hb.wPos
  have hg := h.stg.ge
  have h2 : widthOf m * (i + 1) ≤ widthOf m * 64 := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at h2
  have hs' := hs k hkw hk'
  rw [vP_add] at hs' ⊢
  have hd : 8 * (widthOf m * i + k) + 8 ≤ 8 * (widthOf m * i + k0) ∨
      8 * (widthOf m * i + k0 + n) ≤ 8 * (widthOf m * i + k) := by
    rcases hD k hk' with h' | h'
    · exact .inl (by omega)
    · exact .inr (by omega)
  exact (xs_stg hpre h.stg hc hi hk hf (by omega) hd).trans hs'

omit [AllocModel] in
/-- **The next row staged** once every slot of row `i` holds its value. -/
theorem staged_next {cv : Cv} {m : MachineData} (hb : BPc m) {t j : Nat} {p : BitVec 64} {i : Nat} {d : DataMem}
    (ht : InT m t) (h : Staged cv m t j p i d) (hs : SlotsW cv m (rowOf t j i) (vP m p i) (fun _ => True) d) :
    Staged cv m t j p (i + 1) d := fun i' hi' k hk => by
  rcases Nat.lt_or_ge i' i with h' | h'
  · exact h i' h' k hk
  · rw [show i' = i by omega, ← vP_add]
    exact hs k (Nat.lt_of_lt_of_le hk (hb.nchW t ht)) trivial

end

end

end X86.Pilot.NC10RowKit

module

public import X86.Pilot.LayoutOfFinPDefs
public import X86.Pilot.LayoutOfFinMso

/-!
# `cpu::layout::layout_of`: the end's blocks through writes

A frame `X` whose bytes are data memory at the base, not data memory now, the registry's, or in a set `Z` the blocks
avoid, misses every block fresh at the base and data memory now (`miss_gen`); so the blocks are kept (`EB.keepG`,
`PB.keepG`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

variable [AllocModel]

/-- **A block fresh at the base misses such a frame.** -/
theorem miss_gen {d0 d : DataMem} {X Z : BitVec 64 → Prop}
    (hX : ∀ a, X a → (d0.get? a).isSome ∨ d.get? a = none ∨ InRange base size a ∨ Z a) {b : BitVec 64} {n : Nat}
    (hf0 : ∀ i < n, d0.get? (b + BitVec.ofNat 64 i) = none) (hmap : Mapped d b n) (hnw : NoWrap b n)
    (hrg : Apart b n base size) (hz : ∀ i < n, ¬Z (b + BitVec.ofNat 64 i)) : ∀ i < n, ¬X (b + BitVec.ofNat 64 i) :=
  fun i hi hx => by
    rcases hX _ hx with h | h | h | h
    · rw [hf0 i hi] at h; exact absurd h (by decide)
    · have := hmap i hi; rw [h] at this; exact absurd this (by decide)
    · exact not_inRange_of_apart hrg hnw AllocModel.base_nw hi h
    · exact hz i hi h

theorem OBk.keep {d0 : DataMem} {q cb : BitVec 64} {cc : Nat} {cs : List (BitVec 64)} {ob : BitVec 64}
    {d d' : DataMem} (h : OBk d0 q cb cc cs ob d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hb : ∀ i < 752, ¬X (ob + BitVec.ofNat 64 i)) (hlv : live d' ob = live d ob) (hl : cs.length = 94) :
    OBk d0 q cb cc cs ob d' :=
  ⟨h.ne, hlv.trans h.lv, fun i hi => by rw [hf _ (hb i hi)]; exact h.map i hi, h.nw, h.rg, h.f0, h.aq, h.ac,
    fun j hj => by
      rw [hf.word fun i hi => by rw [off2]; exact hb _ (by omega)]
      exact h.val j hj⟩

theorem PB.keep {d0 : DataMem} {q cb : BitVec 64} {cc : Nat} {ob pb : BitVec 64} {d d' : DataMem}
    (h : PB d0 q cb cc ob pb d) {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hb : ∀ i < 2528, ¬X (pb + BitVec.ofNat 64 i)) (hlv : live d' pb = live d pb) : PB d0 q cb cc ob pb d' :=
  ⟨h.ne, hlv.trans h.lv, fun i hi => by rw [hf _ (hb i hi)]; exact h.map i hi, h.nw, h.rg, h.f0, h.aq, h.ao, h.ac⟩

omit [AllocModel] in
theorem PW.keep {d d' : DataMem} {pb : BitVec 64} {ps : List (BitVec 64 × BitVec 64)} {j : Nat}
    (h : PW d pb ps j) {X : BitVec 64 → Prop} (hf : SameOutside d d' X) (hj : j ≤ 158)
    (hb : ∀ i < 2528, ¬X (pb + BitVec.ofNat 64 i)) : PW d' pb ps j := fun i hi hij => by
  have w : ∀ o, o + 8 ≤ 2528 → word d' (pb + BitVec.ofNat 64 o) = word d (pb + BitVec.ofNat 64 o) := fun o ho =>
    hf.word fun x hx => by rw [off2]; exact hb _ (by omega)
  obtain ⟨e0, e8⟩ := h i hi hij
  exact ⟨(w _ (by omega)).trans e0, (w _ (by omega)).trans e8⟩

/-- **The end's three first blocks kept** through such a frame. -/
theorem EB.keepG {m : MachineData} {d0 : DataMem} {q cb : BitVec 64} {cc : Nat} {ob : BitVec 64} {d d' : DataMem}
    (h : EB m d0 q cb cc ob d) {X Z : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ a, X a → (d0.get? a).isSome ∨ d.get? a = none ∨ InRange base size a ∨ Z a)
    (hzq : ∀ i < 16 * nCols, ¬Z (q + BitVec.ofNat 64 i)) (hzc : cc ≠ 0 → ∀ i < cc * 8, ¬Z (cb + BitVec.ofNat 64 i))
    (hzo : ∀ i < 752, ¬Z (ob + BitVec.ofNat 64 i))
    (hl : ∀ x, x = q ∨ (cc ≠ 0 ∧ x = cb) ∨ x = ob → live d' x = live d x) : EB m d0 q cb cc ob d' := by
  have mq := miss_gen hX h.kb.f0 h.kb.map h.kb.nw h.kb.rg hzq
  have mo := miss_gen hX h.obk.f0 h.obk.map h.obk.nw h.obk.rg hzo
  refine ⟨h.kb.keep hf mq (hl q (.inl rfl)), h.ks.keep hf (by rw [ks_len]; exact mq), h.cv.keep hf (fun hc => ?_)
    (fun hc => hl cb (.inr (.inl ⟨hc, rfl⟩))), h.obk.keep hf mo (hl ob (.inr (.inr rfl))) (cmt_len m)⟩
  obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := h.cv.own hc
  exact miss_gen hX o6 o3 o4 o5 (hzc hc)

theorem PB.keepG {d0 : DataMem} {q cb : BitVec 64} {cc : Nat} {ob pb : BitVec 64} {d d' : DataMem}
    (h : PB d0 q cb cc ob pb d) {X Z : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ a, X a → (d0.get? a).isSome ∨ d.get? a = none ∨ InRange base size a ∨ Z a)
    (hz : ∀ i < 2528, ¬Z (pb + BitVec.ofNat 64 i)) (hlv : live d' pb = live d pb) : PB d0 q cb cc ob pb d' :=
  h.keep hf (miss_gen hX h.f0 h.map h.nw h.rg hz) hlv

end

end X86.Pilot.LayoutOf

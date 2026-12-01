module

public import X86.Pilot.NewCall0CSd2
public import X86.Pilot.NewCall0CRs
public import X86.Pilot.TryMapLvDefs

/-!
# `New_call`: what the cuts past `try_map` keep through a change

The writes a step past `try_map` makes: bytes that were not data memory, the registry, or stack bytes off some frame
words. `cvok_of`: such a write keeps the copy (`CV`) when it misses frame 88..104 and 336..400. `lay_fresh`: it keeps
`try_map`'s layout `t` (`LayAt`, `LvL`) when it misses frame `2256..2352`.
-/

namespace X86.Pilot.NewCall0CCuts

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.NewCall0Model X86.Pilot.NewCall0CModel

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData} {i : Nat} {d0 : DataMem}

omit [XHostV] in
/-- **A write the copy does not depend on**. -/
theorem cvok_of (hpre : NewCall0Model.Pre m) {st : MachineState} (hB : CB m i d0 st) {pt : List E} {c : Nat}
    {d : DataMem} (hmR : Mapped d (R m) 3392) (hcv : CV m d0 pt c d) {q : BitVec 64}
    (hq : d.get? q = none ∨ InRange base size q ∨
      ((Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392 ∧
        ¬((R m).toNat + 88 ≤ q.toNat ∧ q.toNat < (R m).toNat + 104) ∧
        ¬((R m).toNat + 336 ≤ q.toNat ∧ q.toNat < (R m).toNat + 400))) : CVok m c d q := by
  rcases hq with h | h | h
  · have hn := nin_fr hpre hmR (.inr h)
    refine ⟨by omega, by omega, fun h0 hin => ?_⟩
    have := STKAt.mapped_in (hcv.blk h0).map hin
    rw [h] at this
    exact absurd this (by decide)
  · have hn := nin_fr hpre hmR (.inl h)
    refine ⟨by omega, by omega, fun h0 hin => ?_⟩
    have hF := hcv.blk h0
    have hnw := hF.nw
    have hrg := hF.rg
    have hbn := base_nw (self := ‹AllocModel›)
    unfold NoWrap at hnw hbn
    unfold Apart at hrg
    rw [inRange_iff hnw] at hin
    rw [inRange_iff hbn] at h
    omega
  · exact ⟨h.2.2.1, h.2.2.2, fun h0 hin => fresh_Z hpre hB (hcv.blk h0).fresh hin ⟨h.1, h.2.1⟩⟩

omit [XHostV] in
/-- **`try_map`'s layout `t` through a write** missing frame `2256..2352`: its words, its offsets' block (not data
memory at `try_map`'s call, so off the stack window), its liveness. -/
theorem lay_fresh (hpre : NewCall0Model.Pre m) {st : MachineState} (hB : CB m i d0 st) {m2 : MachineData}
    (hk2 : Kept d0 m2.dmem) {d d' : DataMem} (hmR : Mapped d (R m) 3392) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hk : Kept d d') (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q)
    (hX : ∀ q, X q → d.get? q = none ∨ InRange base size q ∨
      ((Z m).toNat ≤ q.toNat ∧ q.toNat < (R m).toNat + 3392 ∧
        ¬((R m).toNat + 2256 ≤ q.toNat ∧ q.toNat < (R m).toNat + 2352)))
    {t : Nat} (ht : t < 3)
    (h : TryMap.LayAt m2 d (vA m 2256 + BitVec.ofNat 64 (32 * t)) t ∧
      TryMapLv.LvL m2 d (vA m 2256 + BitVec.ofNat 64 (32 * t)) t) :
    TryMap.LayAt m2 d' (vA m 2256 + BitVec.ofNat 64 (32 * t)) t ∧
      TryMapLv.LvL m2 d' (vA m 2256 + BitVec.ofNat 64 (32 * t)) t := by
  obtain ⟨g0, -, g2, g3, -, -, g6⟩ := NewCall0Steps1.geo hpre
  have hK : KS = 65536 := rfl
  obtain ⟨hL, hV⟩ := h
  have hblk := hL.2.2.2
  obtain ⟨-, hnz, -⟩ := hblk
  -- the block's bytes are not written
  have hB' : ∀ q, X q → TryMap.nT m2 t ≠ 0 →
      ¬InRange (word d (vA m 2256 + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 8)) (8 * TryMap.nT m2 t) q := by
    intro q hq hn hin
    obtain ⟨-, -, pnw, pm, pap, pf⟩ := hnz hn
    rcases hX q hq with h | h | h
    · have := STKAt.mapped_in pm hin
      rw [h] at this
      exact absurd this (by decide)
    · have hbn := base_nw (self := ‹AllocModel›)
      have hnw := pnw
      unfold NoWrap at hnw hbn
      unfold Apart at pap
      rw [inRange_iff hnw] at hin
      rw [inRange_iff hbn] at h
      omega
    · refine fresh_Z hpre hB (p := word d (vA m 2256 + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 8))
        (n := 8 * TryMap.nT m2 t) (fun j hj => ?_) hin ⟨h.1, h.2.1⟩
      cases e : d0.get? (word d (vA m 2256 + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 8) + BitVec.ofNat 64 j) with
      | none => rfl
      | some _ =>
        have := hk2 _ (by rw [e]; rfl)
        rw [pf j hj] at this
        cases this
  have hA : ∀ j < 32, ¬X (vA m 2256 + BitVec.ofNat 64 (32 * t) + BitVec.ofNat 64 j) := fun j hj hx => by
    rw [vA_add, vA_add] at hx
    have hq : (vA m (2256 + 32 * t + j)).toNat = (R m).toNat + (2256 + 32 * t + j) :=
      NewCall0Steps1.r_off hpre (by omega)
    rcases hX _ hx with h | h | h
    · exact nin_fr hpre hmR (.inr h) (by rw [hq]; omega)
    · exact nin_fr hpre hmR (.inl h) (by rw [hq]; omega)
    · rw [hq] at h
      omega
  obtain ⟨hL', hw8⟩ := lay_keep hL hf hA hB' hk
  refine ⟨hL', fun hn => ?_⟩
  rw [hw8]
  obtain ⟨p0, -, -, pm, -, -⟩ := hnz hn
  have hm0 := pm 0 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hm0
  rw [hlv _ hm0]
  exact hV hn

end

end X86.Pilot.NewCall0CCuts

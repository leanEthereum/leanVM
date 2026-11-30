module

public import X86.Pilot.DRdCuts

/-!
# `round` from 167: bytes kept, elements copied

`out_sep`, `out_sub`, `out_new`: a range's bytes outside another (apart, inside a larger one apart, or a moved
block); `elV_shift`: elements from bytes copied; `vecAt_of`: a vector at a later memory from its header and its
block's facts.
-/

namespace X86.Pilot.DRd.F3

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.GrowKit
open X86.Pilot.ADCallees

@[expose] public section

/-- A range's bytes miss one it is separated from. -/
theorem out_sep {a b : BitVec 64} {n n' : Nat} (h : SepR (a, n) (b, n')) (ha : NoWrap a n) (hb : NoWrap b n') :
    ∀ i < n, ¬InRange b n' (a + BitVec.ofNat 64 i) := by
  intro i hi
  by_cases h0 : n' = 0
  · subst h0; intro hq; unfold InRange at hq; omega
  · exact not_inRange_of_apart (h (by omega) h0) ha hb hi

/-- ... and every part of it. -/
theorem out_sub {a b c : BitVec 64} {n n' n'' : Nat} (h : ∀ i < n, ¬InRange b n' (a + BitVec.ofNat 64 i))
    (hb : NoWrap b n') (hc : NoWrap c n'') (h1 : b.toNat ≤ c.toNat) (h2 : c.toNat + n'' ≤ b.toNat + n') :
    ∀ i < n, ¬InRange c n'' (a + BitVec.ofNat 64 i) := by
  intro i hi hq
  refine h i hi ?_
  unfold NoWrap at hb hc
  rw [inRange_iff hc] at hq
  rw [inRange_iff hb]
  omega

/-- Elements from bytes copied from `p` to `p'`. -/
theorem elV_shift {d d' : DataMem} {p p' : BitVec 64} {n : Nat}
    (h : ∀ i < 16 * n, d'.get? (p' + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    elV d' p' n = elV d p n := by
  unfold elV
  refine List.map_congr_left fun t ht => ?_
  have ht' := List.mem_range.mp ht
  have e : ∀ x : BitVec 64, ∀ i, x + BitVec.ofNat 64 (16 * t) + 8#64 + BitVec.ofNat 64 i =
      x + BitVec.ofNat 64 (16 * t + 8 + i) := fun x i => by
    rw [BitVec.add_assoc, BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]
  have e2 : ∀ x : BitVec 64, ∀ i, x + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 i =
      x + BitVec.ofNat 64 (16 * t + i) := fun x i => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have w1 : word d' (p' + BitVec.ofNat 64 (16 * t) + 8#64) = word d (p + BitVec.ofNat 64 (16 * t) + 8#64) :=
    word_shift fun i hi => by rw [e, e]; exact h _ (by omega)
  have w2 : word d' (p' + BitVec.ofNat 64 (16 * t)) = word d (p + BitVec.ofNat 64 (16 * t)) :=
    word_shift fun i hi => by rw [e2, e2]; exact h _ (by omega)
  unfold word128
  rw [w1, w2]

section
variable [AllocModel]

/-- A data range outside a moved block's old one misses its new one. -/
theorem out_new {d d' : DataMem} {p0 p a : BitVec 64} {n0 n al k : Nat} (hM : Moved d d' p0 n0 p n al)
    (hm : Mapped d a k) (h : ∀ i < k, ¬InRange p0 n0 (a + BitVec.ofNat 64 i)) :
    ∀ i < k, ¬InRange p n (a + BitVec.ofNat 64 i) := fun i hi => hM.not_new (hm i hi) (h i hi)

/-- A vector at `d'` from one at `d`: its header's words, its block live, data memory. -/
theorem vecAt_of {d d' : DataMem} {v : BitVec 64} (h : VecAt d v 16) (hc : word d' v = word d v)
    (hp : ptrAt d' v = ptrAt d v) (hl : lenAt d' v = lenAt d v)
    (hb : capAt d v ≠ 0 → live d' (ptrAt d v) = some (capAt d v * 16) ∧ Mapped d' (ptrAt d v) (capAt d v * 16)) :
    VecAt d' v 16 := by
  have hc' : capAt d' v = capAt d v := by unfold capAt; rw [hc]
  refine ⟨by rw [hl, hc']; exact h.le, by rw [hc']; exact h.capOk, fun h0 => ?_⟩
  rw [hc'] at h0 ⊢
  rw [hp]
  obtain ⟨o1, -, -, o4, o5, o6⟩ := h.own h0
  exact ⟨o1, (hb h0).1, (hb h0).2, o4, o5, o6⟩

end

end

end X86.Pilot.DRd.F3

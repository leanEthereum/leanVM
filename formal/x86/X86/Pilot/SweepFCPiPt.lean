module

public import X86.Pilot.SweepFCDefs
public import X86.Spec.Bytes

/-!
# `cpu::finish_claims`: `pi_point`'s bytes

`piPt_of`: a block of `n ≥ 1` `F128`s whose first is `r_pi` (its two words) and whose others are zero holds `piPt`'s
bytes.
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym

@[expose] public section

theorem byte_at {d : DataMem} {a v : BitVec 64} (hm : Mapped d a 8) (h : word d a = v) {j o : Nat} (hj : o ≤ j)
    (hj' : j < o + 8) {b : BitVec 64} (hb : b + BitVec.ofNat 64 o = a) :
    (d.get? (b + BitVec.ofNat 64 j)).getD 0 = UInt8.ofNat (v.toNat / 256 ^ (j - o)) := by
  have e : b + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j - o) := by
    rw [← hb, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hj]
  rw [e]
  exact byteOf_word hm h (by omega)

/-- **`pi_point`'s bytes** from its words. -/
theorem piPt_of {d : DataMem} {p c0 c1 : BitVec 64} {n : Nat} (hM : Mapped d p (16 * n)) (h0 : word d p = c0)
    (h1 : word d (p + BitVec.ofNat 64 8) = c1)
    (hz : ∀ t, 1 ≤ t → t < n → word d (p + BitVec.ofNat 64 (16 * t)) = 0 ∧
      word d (p + BitVec.ofNat 64 (16 * t + 8)) = 0) :
    bytesOf d p (16 * n) = (List.range (16 * n)).map (piByte c0 c1) := by
  unfold bytesOf
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.mp hi
  unfold piByte
  by_cases h8 : i < 8
  · simp only [h8, ↓reduceIte]
    have := byte_at (b := p) (o := 0) (hM.mono (by omega)) h0 (Nat.zero_le i) (by omega) (BitVec.add_zero _)
    rw [this, Nat.sub_zero]
  · simp only [h8, ↓reduceIte]
    by_cases h16 : i < 16
    · simp only [h16, ↓reduceIte]
      exact byte_at (o := 8) (hM.shift (o := 8) (n' := 8) (by omega)) h1 (by omega) (by omega) rfl
    · simp only [h16, ↓reduceIte]
      have ht1 : 1 ≤ i / 16 := by omega
      have htn : i / 16 < n := by omega
      obtain ⟨z0, z8⟩ := hz (i / 16) ht1 htn
      by_cases hj : i % 16 < 8
      · have := byte_at (j := i) (o := 16 * (i / 16)) (hM.shift (o := 16 * (i / 16)) (n' := 8) (by omega)) z0
          (by omega) (by omega) rfl
        rw [this, show (0 : BitVec 64).toNat = 0 from rfl, Nat.zero_div]
        rfl
      · have := byte_at (j := i) (o := 16 * (i / 16) + 8) (hM.shift (o := 16 * (i / 16) + 8) (n' := 8) (by omega))
          z8 (by omega) (by omega) rfl
        rw [this, show (0 : BitVec 64).toNat = 0 from rfl, Nat.zero_div]
        rfl

end

end X86.Pilot.SweepFC

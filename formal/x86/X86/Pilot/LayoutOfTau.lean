module

public import X86.Pilot.LayoutOfModel

/-!
# `table_logs`' turn as the binary computes it

Block 1 of `layout_of`: `64 - lzcnt(rows - 1)`, raised to the floor (`cmovbe`), the floor for `rows < 2` (`cmovb`).
`tauBin_eq`: that is `max(log2_ceil(rows), floor)`, the model's `tau`.
-/

namespace X86.Pilot.LayoutOf

@[expose] public section

theorem clz_lt {x : BitVec 64} (hx : x ≠ 0#64) : x.clz.toNat < 64 := by
  have h := BitVec.clz_lt_iff_ne_zero.mpr hx
  rw [BitVec.lt_def] at h
  simpa using h

/-- A nonzero word's bit length: `64 - clz`. -/
theorem clz_log2 {x : BitVec 64} (hx : x ≠ 0#64) : 64 - x.clz.toNat = x.toNat.log2 + 1 := by
  have h1 := BitVec.two_pow_sub_clz_le_toNat_of_ne_zero (by decide) hx
  have h2 := BitVec.toNat_lt_two_pow_sub_clz (x := x)
  have hc := clz_lt hx
  have hx0 : x.toNat ≠ 0 := fun h => hx (BitVec.eq_of_toNat_eq (by simpa using h))
  have hl : x.toNat.log2 = 63 - x.clz.toNat := by
    rw [Nat.log2_eq_iff hx0]
    refine ⟨by simpa using h1, ?_⟩
    rw [show 63 - x.clz.toNat + 1 = 64 - x.clz.toNat by omega]
    exact h2
  omega

/-- Block 1's value for `rows` `r` and floor `fl`. -/
def tauBin (r fl : BitVec 64) : BitVec 64 :=
  if r.toNat < 2 then fl
  else if (64#64 - (r - 1#64).clz).toNat ≤ fl.toNat then fl else 64#64 - (r - 1#64).clz

theorem tauBin_eq (r : BitVec 64) {f : Nat} (hf : f < 64) :
    tauBin r (BitVec.ofNat 64 f) = BitVec.ofNat 64 (max (log2CeilN r.toNat) f) := by
  unfold tauBin log2CeilN
  by_cases hr : r.toNat < 2
  · simp only [hr, ite_true, Nat.zero_max]
  · simp only [hr, ite_false]
    have hr1 : (r - 1#64).toNat = r.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
      simp
    have hne : r - 1#64 ≠ 0#64 := fun h => by
      have := congrArg BitVec.toNat h
      rw [hr1] at this
      simp at this
      omega
    have hl := clz_log2 hne
    rw [hr1] at hl
    have hc := clz_lt hne
    have hs : (64#64 - (r - 1#64).clz).toNat = 64 - (r - 1#64).clz.toNat := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
      simp
    have hft : (BitVec.ofNat 64 f).toNat = f := by simp; omega
    rw [hs, hft]
    by_cases hle : 64 - (r - 1#64).clz.toNat ≤ f
    · simp only [hle, ite_true]
      congr 1
      omega
    · simp only [hle, ite_false]
      apply BitVec.eq_of_toNat_eq
      rw [hs]
      simp only [BitVec.toNat_ofNat]
      omega

end

end X86.Pilot.LayoutOf

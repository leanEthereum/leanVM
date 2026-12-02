module

public import LeanCircuitFormal.Field

/-!
# Unrolling a path's node indices

A path's rows split the key index bit by bit: `index = 2 next + bit` in the field. With the top
index a word below `2^48`, the key is the integer whose bits are the rows' bits.
-/

@[expose] public section

namespace LeanCircuitFormal.Xmss

open LeanCircuit

theorem add_self_K (x : K) : x + x = 0 := by
  rw [show x = word (K.toUInt64 x) from rfl, ← word_xor, UInt64.xor_self]
  rfl

theorem add_add_cancel_left (x y : K) : x + (x + y) = y := by
  rw [← add_assoc, add_self_K, zero_add]

theorem add_add_cancel_right (x y : K) : y + (x + y) = x := by
  rw [add_comm x y, ← add_assoc, add_self_K, zero_add]

/-- Shifting in a low bit without overflow is `2 next + bit` in the field. -/
theorem word_two_mul_add {m β : Nat} (hβ : β < 2) (h : 2 * m + β < 2 ^ 64) :
    word (2 * m + β).toUInt64 = word m.toUInt64 * word 2 + word β.toUInt64 := by
  have hx : (2 * m + β).toUInt64 = (m * 2 ^ 1).toUInt64 ^^^ β.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_xor]
    simp only [UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    obtain rfl | rfl : β = 0 ∨ β = 1 := by omega
    all_goals simp [Nat.mul_comm]
  rw [hx, word_xor, word_mul_two_pow (by omega), pow_one]

/-- **Unrolling**: `index l = 2 index (l + 1) + bit l` on 16 levels with a top index `T < 2^48`
makes the bottom index the integer `m` whose bits are the levels' bits above `T`. -/
theorem unroll {nx b : Nat → K} {T : Nat} (hT : T < 2 ^ 48)
    (hb : ∀ l < 16, b l = 0 ∨ b l = 1)
    (hstep : ∀ l < 16, nx l = nx (l + 1) * word 2 + b l) (htop : nx 16 = word T.toUInt64) :
    ∃ m, m < 2 ^ 16 * (T + 1) ∧ m / 2 ^ 16 = T ∧ nx 0 = word m.toUInt64 ∧
      ∀ i < 16, nx (i + 1) = word (m / 2 ^ (i + 1)).toUInt64 ∧
        b i = if m.testBit i then 1 else 0 := by
  suffices H : ∀ d ≤ 16, ∃ m, m < 2 ^ d * (T + 1) ∧ m / 2 ^ d = T ∧ nx (16 - d) = word m.toUInt64 ∧
      ∀ i < d, nx (16 - d + i + 1) = word (m / 2 ^ (i + 1)).toUInt64 ∧
        b (16 - d + i) = if m.testBit i then 1 else 0 by
    simpa using H 16 le_rfl
  intro d hd
  induction d with
  | zero => exact ⟨T, by simp, by simp, htop, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
  | succ d ih =>
    obtain ⟨m, hm, hmT, hnx, hall⟩ := ih (by omega)
    obtain ⟨β, hβ, hbβ⟩ : ∃ β < 2, b (16 - (d + 1)) = word β.toUInt64 := by
      rcases hb (16 - (d + 1)) (by omega) with h | h
      · exact ⟨0, by omega, h⟩
      · exact ⟨1, by omega, h⟩
    have hP : 2 ^ (d + 1) * (T + 1) = 2 * (2 ^ d * (T + 1)) := by ring
    have h64 : 2 ^ (d + 1) * (T + 1) ≤ 2 ^ 64 :=
      calc 2 ^ (d + 1) * (T + 1) ≤ 2 ^ 16 * 2 ^ 48 :=
            Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hd) hT
        _ = 2 ^ 64 := by norm_num
    have hdiv2 : (2 * m + β) / 2 = m := by omega
    have hsh : ∀ k, (2 * m + β) / 2 ^ (k + 1) = m / 2 ^ k := fun k ↦ by
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv2]
    refine ⟨2 * m + β, by omega, by rw [hsh, hmT], ?_, fun i hi ↦ ?_⟩
    · rw [hstep _ (by omega), show 16 - (d + 1) + 1 = 16 - d by omega, hnx, hbβ,
        word_two_mul_add hβ (by omega)]
    · cases i with
      | zero =>
        refine ⟨by rw [show 16 - (d + 1) + 0 + 1 = 16 - d by omega, hnx, hsh, pow_zero,
          Nat.div_one], ?_⟩
        rw [show 16 - (d + 1) + 0 = 16 - (d + 1) by omega, hbβ]
        obtain rfl | rfl : β = 0 ∨ β = 1 := by omega
        · simp [Nat.testBit_zero, word_zero]
        · simp [Nat.testBit_zero, word_one]
      | succ k =>
        obtain ⟨h1, h2⟩ := hall k (by omega)
        rw [show 16 - (d + 1) + (k + 1) = 16 - d + k by omega, hsh, Nat.testBit_succ, hdiv2]
        exact ⟨h1, h2⟩

end LeanCircuitFormal.Xmss

end

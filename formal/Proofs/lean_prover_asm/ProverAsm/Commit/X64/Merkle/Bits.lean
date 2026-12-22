module

public import Elf.X64.Sym.Cfg.Rt

/-!
# The arithmetic `MerkleBuilder::new` computes

- `toNat_of_cpop_one`: a 64-bit value with one set bit (`popcnt` is `1`) is a power of two;
- `clz_two_pow`: `lzcnt` of `2^k` is `63 - k`;
- `div136`: `(x * 0xF0F0F0F0F0F0F0F1) >> 71` is `x / 136` below `2^64` (the zero blocks' count, a
  `RATE`-division by a multiply-high).
-/

namespace ProverAsm.Commit.X64.Merkle

open BitVec

public section

theorem cpopNatRec_zero_bits {w : Nat} {x : BitVec w} :
    ∀ n, x.cpopNatRec n 0 = 0 → ∀ j < n, x.getLsbD j = false
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, h, j, hj => by
    rw [cpopNatRec_succ, cpopNatRec_eq, Nat.zero_add] at h
    have hb : (x.getLsbD n).toNat = 0 := by omega
    have hr : x.cpopNatRec n 0 = 0 := by omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact cpopNatRec_zero_bits n hr j hj
    · cases hx : x.getLsbD j
      · rfl
      · rw [hx] at hb; cases hb

theorem cpopNatRec_one_bits {w : Nat} {x : BitVec w} :
    ∀ n, x.cpopNatRec n 0 = 1 → ∃ i < n, x.getLsbD i = true ∧ ∀ j < n, j ≠ i → x.getLsbD j = false
  | 0, h => by simp at h
  | n + 1, h => by
    rw [cpopNatRec_succ, cpopNatRec_eq, Nat.zero_add] at h
    cases hb : x.getLsbD n
    · rw [hb] at h
      obtain ⟨i, hi, hxi, hj⟩ := cpopNatRec_one_bits n (by simpa using h)
      refine ⟨i, by omega, hxi, fun j hj' hne => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hj' | rfl
      · exact hj j hj' hne
      · exact hb
    · rw [hb] at h
      have hz := cpopNatRec_zero_bits n (by simpa using h)
      refine ⟨n, by omega, hb, fun j hj' hne => hz j (by omega)⟩

/-- **One set bit is a power of two.** -/
theorem toNat_of_cpop_one {x : BitVec 64} (h : x.cpop.toNat = 1) : ∃ i < 64, x.toNat = 2 ^ i := by
  rw [toNat_cpop] at h
  obtain ⟨i, hi, hxi, hj⟩ := cpopNatRec_one_bits 64 h
  refine ⟨i, hi, ?_⟩
  have : x = twoPow 64 i := by
    apply eq_of_getLsbD_eq
    intro j hj64
    rw [getLsbD_twoPow]
    by_cases hji : j = i
    · subst hji; simp [hxi, hi]
    · rw [hj j (by omega) hji]
      simp [Ne.symm hji]
  rw [this, toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hi)]

/-- **`lzcnt` of `2^k`** is `63 - k`. -/
theorem clz_two_pow {x : BitVec 64} {i : Nat} (hi : i < 64) (hx : x.toNat = 2 ^ i) :
    x.clz.toNat = 63 - i := by
  have hne : x ≠ 0#64 := fun h => by
    rw [h] at hx
    simp at hx
    exact absurd hx.symm (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos i))
  have h1 := two_pow_sub_clz_le_toNat_of_ne_zero (by decide) hne
  have h2 := toNat_lt_two_pow_sub_clz (x := x)
  have h3 : x.clz.toNat ≤ 64 := by have := clz_le (x := x); rw [BitVec.le_def] at this; simpa using this
  rw [hx] at h1 h2
  have e1 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h1
  have e2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h2
  omega

/-- **The zero blocks' division**: the multiply-high by `0xF0F0F0F0F0F0F0F1` shifted by `7` is the
division by `136`, below `2^64`. -/
theorem div136 {x : Nat} (hx : x < 2 ^ 64) :
    x * 17361641481138401521 / 2 ^ 64 / 2 ^ 7 = x / 136 := by
  rw [Nat.div_div_eq_div_mul]
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 136 ∧ x = 136 * q + r := ⟨x / 136, x % 136, Nat.mod_lt _ (by decide),
    (Nat.div_add_mod x 136).symm⟩
  rw [show (136 * q + r) / 136 = q by omega]
  apply Nat.div_eq_of_lt_le <;> omega

end

end ProverAsm.Commit.X64.Merkle

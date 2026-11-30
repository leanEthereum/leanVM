module

public import X86Bridge.FieldMul
public import X86.Pilot.F64Inv

/-!
# The inverse in `K`: the x86 model is `formal/`'s

`F64Inv.invM` is `F64::inv` (`crates/stable_prover/primitives/src/field/gf2_64.rs`): an addition chain of squarings and
products to `x^(2^63 - 1)` (`tsOf`), then one squaring, so `x^(2^64 - 2)`. In `K`, of order `2^64`, that is the inverse,
`0` at `0` (`invM_eq`), which `fast_fields` computes as `invWords` (`invM_eq_invWords`). The chain's exponents are
`chainExp`; each step is one product in `K` (`kOf_mulF64`).
-/

@[expose] public section

namespace X86Bridge.Field

open LeanVM.Parameters
open X86.Pilot.XmulXAt (mulF64)
open X86.Pilot.F64Inv

/-- The exponents of the chain: `t[i] = x^(chainExp[i])`. -/
def chainExp : List ℕ := [1, 3, 7, 63, 4095, 2 ^ 24 - 1, 2 ^ 48 - 1, 2 ^ 60 - 1, 2 ^ 63 - 1]

theorem chainExp_step : ∀ i < 8, chainExp.getD (i + 1) 0 = chainExp.getD i 0 * 2 ^ stN i + chainExp.getD (stK i) 0 := by
  decide

theorem chainExp_zero : chainExp.getD 0 0 = 1 := rfl

theorem kOf_sq (a : BitVec 64) : BF64.ofBitVec (sq a) = BF64.ofBitVec a ^ 2 := by
  rw [X86.Pilot.F64Inv.sq, kOf_mulF64, pow_two]

theorem kOf_sqN (a : BitVec 64) : ∀ n, BF64.ofBitVec (sqN n a) = BF64.ofBitVec a ^ 2 ^ n
  | 0 => by rw [sqN, pow_zero, pow_one]
  | n + 1 => by rw [sqN, kOf_sq, kOf_sqN a n, ← pow_mul, pow_succ]

/-- **The chain's values are powers of `x`.** -/
theorem kOf_tsOf (x : BitVec 64) :
    ∀ i ≤ 8, ∀ j ≤ i, BF64.ofBitVec ((tsOf x i).getD j 0) = BF64.ofBitVec x ^ chainExp.getD j 0
  | 0, _, j, hj => by
    rw [Nat.le_zero.mp hj, chainExp_zero, pow_one]
    rfl
  | i + 1, hi, j, hj => by
    rcases Nat.lt_or_ge j (i + 1) with h | h
    · rw [tsOf_keep x (Nat.le_of_lt_succ h)]
      exact kOf_tsOf x i (by omega) j (by omega)
    · rw [show j = i + 1 by omega, tsOf_last, kOf_mulF64, kOf_sqN, kOf_tsOf x i (by omega) i le_rfl,
        kOf_tsOf x i (by omega) (stK i) (stK_le i (by omega)), chainExp_step i (by omega), ← pow_mul, ← pow_add]

/-- The inverse model is the power `2^64 - 2`. -/
theorem kOf_invM (x : BitVec 64) : BF64.ofBitVec (invM x) = BF64.ofBitVec x ^ (2 ^ 64 - 2) := by
  rw [invM, kOf_sq, kOf_tsOf x 8 le_rfl 8 le_rfl, ← pow_mul]
  rfl

/-- In `K`, `a^(2^64 - 1) = 1` for `a ≠ 0`. -/
theorem pow_card_sub_one {a : BF64} (ha : a ≠ 0) : a ^ (2 ^ 64 - 1) = 1 := by
  let _ : Fintype BF64 := Fintype.ofFinite BF64
  have hc : Fintype.card BF64 = 2 ^ 64 := by rw [← Nat.card_eq_fintype_card, BF64.nat_card_bf64]
  rw [← hc]
  exact FiniteField.pow_card_sub_one_eq_one a ha

/-- **The inverse model is `K`'s inverse**, `0` at `0`. -/
theorem invM_eq (x : BitVec 64) : BF64.ofBitVec (invM x) = (BF64.ofBitVec x)⁻¹ := by
  rw [kOf_invM]
  by_cases h : BF64.ofBitVec x = 0
  · rw [h, inv_zero, zero_pow (by norm_num)]
  · refine (eq_inv_of_mul_eq_one_left ?_)
    rw [← pow_succ, show 2 ^ 64 - 2 + 1 = 2 ^ 64 - 1 by norm_num, pow_card_sub_one h]

/-- **The inverse model is `fast_fields`' `invWords`.** -/
theorem invM_eq_invWords (x : BitVec 64) : invM x = (BF64.invWords (BF64.ofBitVec x)).toBitVec := by
  rw [← BF64.invItohTsujii_eq_invWords]
  exact congrArg BF64.toBitVec (invM_eq x)

end X86Bridge.Field

end

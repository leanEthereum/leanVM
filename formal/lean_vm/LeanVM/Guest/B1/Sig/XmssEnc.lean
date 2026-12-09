/-
  LeanVM.Guest.B1.Sig.XmssEnc

  `verify_lean_xmss`'s codeword digits, from the literals the guest stores into the message
  digest's two cells: the digest is the base-64 number of the arms its digit groups take.
-/

module

public import LeanVM.Guest.B1.Sig.XmssRef
public import LeanVM.Guest.B1.Sig.LxScheme

/-!
# The digest's digits

The message digest `D` is written in the window at byte `4` of two cells (`wcell 2 D`). The guest
pins the first cell to the sum of the literals `lxDigitsC p (A p)` of the first 16 digit groups,
the arm `A p < 64` of group `p` at bit `32 + 6 p`, and the second to those of the last 8, at bit
`6 (p - 16)`. Literals of disjoint bit fields add to the cell of their sum, so `D` is the base-64
number of the arms (`lx_digest_eq`), and its base-4 digit `i` is digit `i % 3` of arm `i / 3`.

* `lx_digest_eq`: `D = ∑ p < 24, A p · 64^p`;
* `base4_of_base64`, `lx_digest_digits`, `digestDigits_lx`: the digest's 72 base-4 digits, as
  numbers and as the scheme's `digestDigits`;
* `base64_expand`, `wcell_digest`: conversely, the digest's cells are the literals of its base-64
  digits.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Value LeanVM.Protocol.Verifier

@[expose] public section

private theorem lit_eq_eOfNat128' (c : ℕ) : lit c = eOfNat128 c := by
  simp only [lit, word, eOfNat128, K.ofBits_mod]

private theorem cellNat_e128 (n : ℕ) : cellNat (eOfNat128 n) = n % 2 ^ 128 := eToNat_eOfNat128 n

/-- Base-64 digits below `64` make a number below `64^n`. -/
private theorem base64_lt {d : ℕ → ℕ} :
    ∀ n, (∀ p < n, d p < 64) → ∑ p ∈ Finset.range n, d p * 64 ^ p < 64 ^ n
  | 0, _ => by simp
  | n + 1, hd => by
    rw [Finset.sum_range_succ, pow_succ]
    have ih := base64_lt n fun p hp => hd p (by omega)
    have hn : d n * 64 ^ n ≤ 63 * 64 ^ n := Nat.mul_le_mul_right _ (by have := hd n (by omega); omega)
    generalize ∑ p ∈ Finset.range n, d p * 64 ^ p = S at ih ⊢
    generalize d n * 64 ^ n = T at hn ⊢
    generalize 64 ^ n = P at ih hn ⊢
    omega

/-- **Base-64 digit `j`** of a number written in digits below `64`. -/
private theorem base64_digit {d : ℕ → ℕ} : ∀ n, (∀ p < n, d p < 64) →
    ∀ j < n, (∑ p ∈ Finset.range n, d p * 64 ^ p) / 64 ^ j % 64 = d j
  | 0, _, _, h => absurd h (by omega)
  | n + 1, hd, j, hj => by
    have hlt := base64_lt n fun p hp => hd p (by omega)
    rw [Finset.sum_range_succ]
    by_cases hjn : j = n
    · subst hjn
      rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, Nat.zero_add,
        Nat.mod_eq_of_lt (hd j (by omega))]
    · have e : d n * 64 ^ n = 64 ^ j * (64 * (d n * 64 ^ (n - j - 1))) := by
        rw [show 64 ^ n = 64 ^ j * 64 * 64 ^ (n - j - 1) by
          rw [mul_assoc, ← pow_succ', ← pow_add]; congr 1; omega]
        ring
      rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left,
        base64_digit n (fun p hp => hd p (by omega)) j (by omega)]

/-- **Literals of disjoint 6-bit fields add**: the fields `f p < 64` at bits `b + 6 p` sum to the
cell of their number. -/
private theorem sum_lit_fields (f : ℕ → ℕ) (b : ℕ) : ∀ n, (∀ p < n, f p < 64) →
    ∑ p ∈ Finset.range n, lit (f p * 2 ^ (b + 6 * p)) = eOfNat128 (2 ^ b * ∑ p ∈ Finset.range n, f p * 64 ^ p)
  | 0, _ => by simp [eOfNat128_zero]
  | n + 1, hf => by
    have hlt := base64_lt n fun p hp => hf p (by omega)
    have hX : 2 ^ b * ∑ p ∈ Finset.range n, f p * 64 ^ p < 2 ^ (b + 6 * n) := by
      rw [pow_add, pow_mul]
      exact Nat.mul_lt_mul_of_pos_left hlt (by positivity)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, sum_lit_fields f b n fun p hp => hf p (by omega),
      lit_eq_eOfNat128', ← eOfNat128_xor, Nat.xor_comm, show f n * 2 ^ (b + 6 * n) = 2 ^ (b + 6 * n) * f n by ring,
      two_pow_mul_xor hX, pow_add, pow_mul]
    congr 1
    ring

/-- **The digest is the base-64 number of the arms.** -/
theorem lx_digest_eq {D : ℕ} (hD : D < 2 ^ 144) {A : ℕ → ℕ} (hA : ∀ p < 24, A p < 64)
    (h0 : wcell 2 D 0 = ∑ p ∈ Finset.range 16, lit (lxDigitsC p (A p)))
    (h1 : wcell 2 D 1 = ∑ q ∈ Finset.range 8, lit (lxDigitsC (16 + q) (A (16 + q)))) :
    D = ∑ p ∈ Finset.range 24, A p * 64 ^ p := by
  have e0 : ∑ p ∈ Finset.range 16, lit (lxDigitsC p (A p)) =
      eOfNat128 (2 ^ 32 * ∑ p ∈ Finset.range 16, A p * 64 ^ p) := by
    rw [← sum_lit_fields A 32 16 fun p hp => hA p (by omega)]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [lxDigitsC, ite_eq_left (Finset.mem_range.mp hp)]
    rfl
  have e1 : ∑ q ∈ Finset.range 8, lit (lxDigitsC (16 + q) (A (16 + q))) =
      eOfNat128 (2 ^ 0 * ∑ q ∈ Finset.range 8, A (16 + q) * 64 ^ q) := by
    rw [← sum_lit_fields (fun q => A (16 + q)) 0 8 fun q hq => hA _ (by omega)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [lxDigitsC, ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.zero_add]
  have hM0 := base64_lt (d := A) 16 fun p hp => hA p (by omega)
  have hM1 := base64_lt (d := fun q => A (16 + q)) 8 fun q hq => hA _ (by omega)
  generalize hm0 : ∑ p ∈ Finset.range 16, A p * 64 ^ p = M0 at e0 hM0
  generalize hm1 : ∑ q ∈ Finset.range 8, A (16 + q) * 64 ^ q = M1 at e1 hM1
  have c0 := congrArg cellNat (h0.trans e0)
  have c1 := congrArg cellNat (h1.trans e1)
  unfold wcell at c0 c1
  rw [cellNat_e128, cellNat_e128, show 16 * 2 = 32 from rfl, show 128 * 0 = 0 from rfl, pow_zero,
    Nat.div_one] at c0
  rw [cellNat_e128, cellNat_e128, show 16 * 2 = 32 from rfl, show 128 * 1 = 128 from rfl, pow_zero,
    Nat.one_mul] at c1
  rw [show (64 : ℕ) ^ 16 = 2 ^ 96 by rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_mul]] at hM0
  rw [show (64 : ℕ) ^ 8 = 2 ^ 48 by rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_mul]] at hM1
  have hq : D * 2 ^ 32 / 2 ^ 128 < 2 ^ 128 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc D * 2 ^ 32 < 2 ^ 144 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hD (by positivity)
      _ ≤ 2 ^ 128 * 2 ^ 128 := by
        rw [← pow_add, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  rw [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (lt_of_lt_of_le hM1 (Nat.pow_le_pow_right (by norm_num)
    (by norm_num)))] at c1
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left hM0 (by positivity)) (by rw [← pow_add]))]
    at c0
  have hsplit := Nat.mod_add_div (D * 2 ^ 32) (2 ^ 128)
  rw [c0, c1] at hsplit
  have hD' : 2 ^ 32 * D = 2 ^ 32 * (M0 + 2 ^ 96 * M1) := by
    rw [show 2 ^ 32 * D = D * 2 ^ 32 from mul_comm _ _, ← hsplit,
      show (2 : ℕ) ^ 128 = 2 ^ 32 * 2 ^ 96 by rw [← pow_add]]
    generalize (2 : ℕ) ^ 32 = X
    generalize (2 : ℕ) ^ 96 = Y
    ring
  rw [Nat.eq_of_mul_eq_mul_left (by positivity) hD', ← hm0, ← hm1, show 24 = 16 + 8 from rfl,
    Finset.sum_range_add, show (2 : ℕ) ^ 96 = 64 ^ 16 by rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_mul],
    Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun q _ => ?_)
  rw [pow_add, mul_left_comm]

/-- **A base-4 digit is a digit of a base-64 digit**: digit `i` of `D` is digit `i % 3` of its
base-64 digit `i / 3`. -/
theorem base4_of_base64 (D i : ℕ) : D / 4 ^ i % 4 = D / 64 ^ (i / 3) % 64 / 4 ^ (i % 3) % 4 := by
  have hp : 4 ^ i = 64 ^ (i / 3) * 4 ^ (i % 3) := by
    rw [show (64 : ℕ) = 4 ^ 3 from rfl, ← pow_mul, ← pow_add, Nat.div_add_mod]
  have hdvd : 4 ^ (i % 3) * 4 ∣ 64 := by
    rcases (show i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 by omega) with h | h | h <;> rw [h] <;> norm_num
  rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_right_div_self (D / 64 ^ (i / 3)) (4 ^ (i % 3)) 4,
    ← Nat.mod_mul_right_div_self (D / 64 ^ (i / 3) % 64) (4 ^ (i % 3)) 4, Nat.mod_mod_of_dvd _ hdvd]

/-- **The digest's base-4 digits**: digit `i < 72` is digit `i % 3` of the arm of group `i / 3`. -/
theorem lx_digest_digits {D : ℕ} (hD : D < 2 ^ 144) {A : ℕ → ℕ} (hA : ∀ p < 24, A p < 64)
    (h0 : wcell 2 D 0 = ∑ p ∈ Finset.range 16, lit (lxDigitsC p (A p)))
    (h1 : wcell 2 D 1 = ∑ q ∈ Finset.range 8, lit (lxDigitsC (16 + q) (A (16 + q)))) :
    ∀ i < 72, D / 4 ^ i % 4 = A (i / 3) / 4 ^ (i % 3) % 4 := by
  intro i hi
  have hdig := base64_digit (d := A) 24 hA (i / 3) (by omega)
  rw [← lx_digest_eq hD hA h0 h1] at hdig
  rw [base4_of_base64, hdig]

/-- **The scheme's digits of the digest**: chain `i`'s digit is digit `i % 3` of the arm of group
`i / 3`. -/
theorem digestDigits_lx {D : ℕ} (hD : D < 2 ^ 144) {A : ℕ → ℕ} (hA : ∀ p < 24, A p < 64)
    (h0 : wcell 2 D 0 = ∑ p ∈ Finset.range 16, lit (lxDigitsC p (A p)))
    (h1 : wcell 2 D 1 = ∑ q ∈ Finset.range 8, lit (lxDigitsC (16 + q) (A (16 + q)))) (i : LeanXmss.ChainIndex) :
    (HashSig.digestDigits (BitVec.ofNat 144 D : HashSig.Digest) i).val = A (i.val / 3) / 4 ^ (i.val % 3) % 4 := by
  have e : (BitVec.ofNat 144 D).toNat = D := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hD]
  refine (digestDigits_val _ i).trans ((congrArg (· / 4 ^ i.val % 4) e).trans ?_)
  exact lx_digest_digits hD hA h0 h1 i.val i.isLt

/-! ## The digest's cells from its digits -/

/-- **Base-64 expansion**: a number modulo `64^n` is the sum of its first `n` base-64 digits. -/
theorem base64_expand (N : ℕ) : ∀ n, N % 64 ^ n = ∑ p ∈ Finset.range n, N / 64 ^ p % 64 * 64 ^ p
  | 0 => by simp [Nat.mod_one]
  | n + 1 => by
    rw [pow_succ, Nat.mod_mul, base64_expand N n, Finset.sum_range_succ, mul_comm (64 ^ n)]

private theorem eOfNat128_mod' (n : ℕ) : eOfNat128 (n % 2 ^ 128) = eOfNat128 n := by
  rw [← cellNat_e128, eOfNat128_cellNat]

/-- **The digest's cells are its digits' literals**: the window at byte `4` of `D` is the sum of
the literals of its base-64 digits, as the guest stores the arms its groups take. -/
theorem wcell_digest {D : ℕ} (hD : D < 2 ^ 144) :
    wcell 2 D 0 = ∑ p ∈ Finset.range 16, lit (lxDigitsC p (D / 64 ^ p % 64)) ∧
      wcell 2 D 1 = ∑ q ∈ Finset.range 8, lit (lxDigitsC (16 + q) (D / 64 ^ (16 + q) % 64)) := by
  have hA : ∀ p, D / 64 ^ p % 64 < 64 := fun p => Nat.mod_lt _ (by norm_num)
  have e0 : ∑ p ∈ Finset.range 16, lit (lxDigitsC p (D / 64 ^ p % 64)) =
      eOfNat128 (2 ^ 32 * ∑ p ∈ Finset.range 16, D / 64 ^ p % 64 * 64 ^ p) := by
    rw [← sum_lit_fields (fun p => D / 64 ^ p % 64) 32 16 fun p _ => hA p]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [lxDigitsC, ite_eq_left (Finset.mem_range.mp hp)]
    rfl
  have e1 : ∑ q ∈ Finset.range 8, lit (lxDigitsC (16 + q) (D / 64 ^ (16 + q) % 64)) =
      eOfNat128 (2 ^ 0 * ∑ q ∈ Finset.range 8, D / 64 ^ (16 + q) % 64 * 64 ^ q) := by
    rw [← sum_lit_fields (fun q => D / 64 ^ (16 + q) % 64) 0 8 fun q _ => hA _]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [lxDigitsC, ite_eq_right (by omega), Nat.add_sub_cancel_left, Nat.zero_add]
  have h96 : (64 : ℕ) ^ 16 = 2 ^ 96 := by rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_mul]
  have hhi : ∑ q ∈ Finset.range 8, D / 64 ^ (16 + q) % 64 * 64 ^ q = D / 2 ^ 96 := by
    have e : ∀ q, D / 64 ^ (16 + q) = D / 64 ^ 16 / 64 ^ q := fun q => by
      rw [pow_add, Nat.div_div_eq_div_mul]
    simp only [e]
    rw [← base64_expand, Nat.mod_eq_of_lt, h96]
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
      show (64 : ℕ) ^ (8 + 16) = 2 ^ 144 by rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_mul]]
    exact hD
  rw [e0, e1, ← base64_expand, hhi, pow_zero, Nat.one_mul, h96]
  unfold wcell
  rw [show 16 * 2 = 32 from rfl, show 128 * 0 = 0 from rfl, show 128 * 1 = 128 from rfl, pow_zero,
    Nat.div_one]
  refine ⟨?_, ?_⟩
  · rw [← eOfNat128_mod' (D * 2 ^ 32), show (2 : ℕ) ^ 128 = 2 ^ 32 * 2 ^ 96 by rw [← pow_add], mul_comm D,
      Nat.mul_mod_mul_left]
  · rw [show (2 : ℕ) ^ 128 = 2 ^ 96 * 2 ^ 32 by rw [← pow_add], Nat.mul_div_mul_right _ _ (by positivity)]

end
end LeanVM.Guest.B1.Sig

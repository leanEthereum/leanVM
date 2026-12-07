/-
  LeanVM.Guest.B1.Sig.XmssGroups

  leanXMSS's codeword digits, dispatched four at a time (`verify_lean_xmss`, `walk_group`,
  `lean_ethereum.py`): sixteen groups of four, their digit sums and their encoding.
-/

module

import LeanVM.Guest.B1.Sig.Codeword
public import LeanVM.Guest.B1.Sig.Shapes
import LeanVM.Guest.B1.Sig.WotsSound
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.Positivity

/-!
# The codeword's groups of four

The codeword's `64` digits are hinted as `LX_DIGIT_DISPATCHES = 16` groups in the exponent
(`lx_digits`), group `p` the digits `4p, …, 4p + 3`, dispatched over `4^4` arms each. Arm `k` of
group `p` walks chain `4p + r` at digit `k / 4^r % 4`, folds `DIGIT_SUMS[k]` into the product, in
the exponent, and `k · 4^(4p)` into the encoding.

* `lxDigit K i`: chain `i`'s digit when group `p` takes arm `K p`;
* `digitSum_four`, `lx_digitSum_le`: a group's digit sum, at most `3` per digit;
* `lx_digitSum_total`: the groups' digit sums add up to the digits' sum;
* `lx_enc_total`, `lx_enc_lt`, `lx_enc_step`: the encodings of groups below `4^4` add up, without
  carries, to the digits' base-4 number, a `lit` of each running sum.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Guest LeanVM.Guest.Value

@[expose] public section

/-- Chain `i`'s digit when each group `p` takes arm `K p`. -/
def lxDigit (K : Nat → Nat) (i : Nat) : Nat := K (i / 4) / 4 ^ (i % 4) % 4

theorem lxDigit_lt (K : Nat → Nat) (i : Nat) : lxDigit K i < 4 := Nat.mod_lt _ (by norm_num)

theorem digitSum_four (k : Nat) : digitSum k 4 = k % 4 + k / 4 % 4 + k / 16 % 4 + k / 64 % 4 := by
  simp [digitSum]; omega

theorem lx_digitSum_le (k n : Nat) : digitSum k n ≤ 3 * n := by
  induction n with
  | zero => simp [digitSum]
  | succ n ih =>
      simp only [digitSum]
      have : k / 4 ^ n % 4 < 4 := Nat.mod_lt _ (by norm_num)
      omega

/-- A sum over `4m` chains, by groups of four. -/
theorem sum_range_four_mul {M : Type} [AddCommMonoid M] (g : Nat → M) :
    ∀ m, ∑ i ∈ Finset.range (4 * m), g i =
      ∑ p ∈ Finset.range m, (g (4 * p) + g (4 * p + 1) + g (4 * p + 2) + g (4 * p + 3))
  | 0 => by simp
  | m + 1 => by
      rw [Finset.sum_range_succ (n := m), ← sum_range_four_mul g m,
        show 4 * (m + 1) = 4 * m + 3 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [add_assoc]

/-- **The groups' digit sums add up to the digits' sum.** -/
theorem lx_digitSum_total (K : Nat → Nat) :
    ∑ p ∈ Finset.range 16, digitSum (K p) 4 = ∑ i ∈ Finset.range 64, lxDigit K i := by
  rw [show (64 : Nat) = 4 * 16 from rfl, sum_range_four_mul]
  apply Finset.sum_congr rfl
  intro p _
  simp only [digitSum_four, lxDigit,
    show (4 * p) / 4 = p by omega, show (4 * p + 1) / 4 = p by omega,
    show (4 * p + 2) / 4 = p by omega, show (4 * p + 3) / 4 = p by omega,
    show (4 * p) % 4 = 0 by omega, show (4 * p + 1) % 4 = 1 by omega,
    show (4 * p + 2) % 4 = 2 by omega, show (4 * p + 3) % 4 = 3 by omega]
  norm_num

/-- Group `p`'s term of the encoding. -/
def lxEncTerm (K : Nat → Nat) (p : Nat) : Nat := K p * 4 ^ (4 * p)

theorem group_enc4 {k : Nat} (hk : k < 256) (X : Nat) :
    k * X = k / 4 ^ 0 % 4 * 4 ^ 0 * X + k / 4 ^ 1 % 4 * 4 ^ 1 * X +
      k / 4 ^ 2 % 4 * 4 ^ 2 * X + k / 4 ^ 3 % 4 * 4 ^ 3 * X := by
  have e : k = k / 4 ^ 0 % 4 * 4 ^ 0 + k / 4 ^ 1 % 4 * 4 ^ 1 + k / 4 ^ 2 % 4 * 4 ^ 2 +
      k / 4 ^ 3 % 4 * 4 ^ 3 := by norm_num; omega
  conv_lhs => rw [e]
  ring

/-- **The groups' encodings add up to the digits' base-4 number**, the arms below `4^4`. -/
theorem lx_enc_total {K : Nat → Nat} (hK : ∀ p, K p < 256) :
    ∑ p ∈ Finset.range 16, lxEncTerm K p = ∑ i ∈ Finset.range 64, lxDigit K i * 4 ^ i := by
  rw [show (64 : Nat) = 4 * 16 from rfl, sum_range_four_mul]
  have hd : ∀ p r, r < 4 → lxDigit K (4 * p + r) * 4 ^ (4 * p + r) = K p / 4 ^ r % 4 * 4 ^ r * 4 ^ (4 * p) := by
    intro p r hr
    simp only [lxDigit, show (4 * p + r) / 4 = p by omega, show (4 * p + r) % 4 = r by omega, pow_add]
    ring
  apply Finset.sum_congr rfl
  intro p _
  rw [show 4 * p = 4 * p + 0 from rfl, hd p 0 (by omega), hd p 1 (by omega), hd p 2 (by omega),
    hd p 3 (by omega)]
  exact group_enc4 (hK p) _

theorem lxEncTerm_lt {K : Nat → Nat} (hK : ∀ p, K p < 256) (p : Nat) :
    lxEncTerm K p < 2 ^ 8 * 2 ^ (8 * p) := by
  unfold lxEncTerm
  rw [show (4 : Nat) ^ (4 * p) = 2 ^ (8 * p) by rw [pow_mul, pow_mul]; norm_num]
  exact Nat.mul_lt_mul_of_pos_right (hK p) (by positivity)

/-- The running encodings are below `2^(8p)`. -/
theorem lx_enc_lt {K : Nat → Nat} (hK : ∀ p, K p < 256) :
    ∀ p, ∑ q ∈ Finset.range p, lxEncTerm K q < 2 ^ (8 * p)
  | 0 => by simp
  | p + 1 => by
      rw [Finset.sum_range_succ]
      have ih := lx_enc_lt hK p
      have h : K p * 2 ^ (8 * p) + 2 ^ (8 * p) ≤ 2 ^ 8 * 2 ^ (8 * p) := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (hK p)
      rw [show lxEncTerm K p = K p * 2 ^ (8 * p) by
          rw [lxEncTerm, show (4 : Nat) ^ (4 * p) = 2 ^ (8 * p) by rw [pow_mul, pow_mul]; norm_num],
        show 8 * (p + 1) = 8 + 8 * p by ring, pow_add]
      omega

/-- **One group folded into the encoding**: the `lit` of the running sum plus the group's
`lit`. -/
theorem lx_enc_step {K : Nat → Nat} (hK : ∀ p, K p < 256) {p : Nat} (hp : p < 16) :
    lit (∑ q ∈ Finset.range p, lxEncTerm K q) + lit (lxEncTerm K p) =
      lit (∑ q ∈ Finset.range (p + 1), lxEncTerm K q) := by
  have h128 : ∀ q ≤ 16, 2 ^ (8 * q) ≤ 2 ^ 128 := fun q hq =>
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hs := lx_enc_lt hK p
  have hs1 := lx_enc_lt hK (p + 1)
  have ht : lxEncTerm K p < 2 ^ 128 :=
    lt_of_lt_of_le (lxEncTerm_lt hK p) (by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
  have hc : lxEncTerm K p = 2 ^ (8 * p) * K p := by
    rw [lxEncTerm, show (4 : Nat) ^ (4 * p) = 2 ^ (8 * p) by rw [pow_mul, pow_mul]; norm_num, mul_comm]
  rw [lit_eq _ (by have := h128 p (by omega); omega), lit_eq _ ht,
    lit_eq _ (by have := h128 (p + 1) (by omega); omega), Finset.sum_range_succ, hc,
    eOfNat128_add_shift hs]

end
end LeanVM.Guest.B1.Sig

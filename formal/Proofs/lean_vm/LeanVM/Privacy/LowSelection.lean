module

public import LeanVM.Privacy.Relax
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

/-!
# Selection bounds for the low range

`low_selection` applies the common-oracle retry bound at the cap in
`doc/zk/recursion/light.md`. The probability estimates on the strict one-attempt
and two-attempt experiments and on extra relaxed successes remain hypotheses.
The comparison law here uses honest algebraic messages.

The rational expressions in `LowSelection` check the arithmetic in
`doc/zk/recursion/twice.py` and `doc/zk/recursion/light.py`. Applying them to a
particular sampler requires proofs that they bound the corresponding errors.
-/

@[expose] public section

namespace LeanVM.Privacy

noncomputable section

namespace LowSelection

/-- The reciprocal of a power of two, as in the two probability calculations. -/
def loss (k : ℕ) : ℚ := (1 / 2) ^ k

/-- The charge for fresh draws in the one-attempt and two-attempt comparisons
of `doc/zk/recursion/twice.md`, including the relative normalization factor. -/
def clean : ℚ :=
  let a : ℚ := 7 / 2048
  let n : ℚ := 2 ^ 34
  let m : ℚ := 2 ^ 35
  let collision := n ^ 2 * (loss 512 + loss 239) + 20 * n * loss 239 / a ^ 6 +
    (2 + 2 ^ 29) * loss 256 + n ^ 2 * loss 1344
  let marks := (n * a ^ 6) ^ 45
  let tail := 12 * (4 / 5 : ℚ) ^ 1024
  let hidden := 32 * m ^ 2 * loss 256 + m * 2 ^ 28 * loss 1344
  let completion := 4 * m ^ 2 * loss 1600
  16 * (collision + marks + tail + hidden + completion)

/-- The moment error budget of `doc/zk/recursion/twice.py`. A reused draw costs
the reciprocal of the comparison pass lower bound. -/
def delta : ℚ :=
  let a : ℚ := 7 / 2048
  let afterNonce := 9 * 64 * loss 576 * a ^ 6 + 2 ^ 33 * loss 576 * a ^ 54
  let twoReturns := 2 ^ 132 * loss 1152
  let oneReturn := 2 ^ 40 * 64 * loss 576 * loss 192
  let shared := loss 384 * (loss 768 + loss 3072 + 2 ^ 66 * loss 512 +
    (2 ^ 33 * 60 * loss 256) ^ 2)
  clean + 2 * (afterNonce + twoReturns + oneReturn + shared) / (a ^ 57 / 4)

/-- The four charges for one extra pass in `doc/zk/recursion/light.py`,
before multiplication by the cap. -/
def extra : ℚ :=
  let initial := 2 ^ 65 * loss 807
  let paired := 2 ^ (6 * 192 + 2 * 28 + 4 + 3) * loss (1024 + 807)
  let single := (clean + initial) * 2 ^ (26 + 33) * loss 575
  let fresh := 2 * (7 / 2048 : ℚ) ^ 57 * clean
  initial + paired + single + fresh

/-- The real probability comparisons use the same reciprocal powers of two. -/
private theorem cast_loss (n : ℕ) : (loss n : ℝ) = (1 / 2 : ℝ) ^ n := by
  rw [loss, Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]

/-- The proposed strict moment budget fits the dyadic bound used in `low_selection`. -/
theorem delta_le : (delta : ℝ) ≤ (1 / 2 : ℝ) ^ 140 := by
  rw [← cast_loss, Rat.cast_le]
  decide +kernel

/-- The proposed relaxation budget fits the single-attempt bound in `low_selection`. -/
theorem extra_le : (extra : ℝ) ≤ (1 / 2 : ℝ) ^ 613 := by
  rw [← cast_loss, Rat.cast_le]
  decide +kernel

end LowSelection

/-- Retaining at least a quarter of the restricted lists of 57 positions gives
the dyadic lower bound on the pass probability in `doc/zk/recursion/twice.md`. -/
theorem low_pass {p : ℝ} (h : (7 / 2048 : ℝ) ^ 57 / 4 ≤ p) :
    (1 / 2 : ℝ) ^ 469 ≤ p := by
  refine le_trans ?_ h
  have hr : (1 / 2 : ℚ) ^ 469 ≤ (7 / 2048 : ℚ) ^ 57 / 4 := by decide +kernel
  simpa only [Rat.cast_pow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    (Rat.cast_le (K := ℝ)).mpr hr

/-- If a block of `n` independent draws has expected successes at least `b - 1`,
exhaustion in `k` blocks has probability at most `(1 / b) ^ k` for positive `b`. -/
theorem block_bound {x b : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (n k : ℕ)
    (hb : 0 < b) (hsize : b ≤ 1 + n * x) : (1 - x) ^ (n * k) ≤ (1 / b) ^ k := by
  have h := sub_nonneg.mpr hx.2
  have h₁ := one_add_mul_le_pow ((by norm_num : (-2 : ℝ) ≤ 0).trans hx.1) n
  rw [pow_mul]
  refine pow_le_pow_left₀ (pow_nonneg h n) ((le_div_iff₀ hb).mpr ?_) k
  refine (mul_le_mul_of_nonneg_left (hsize.trans h₁) (pow_nonneg h n)).trans ?_
  rw [← mul_pow]
  refine pow_le_one₀ (mul_nonneg h (add_nonneg zero_le_one hx.1)) ?_
  rw [mul_comm, ← sq_sub_sq, one_pow]
  exact sub_le_self _ (sq_nonneg x)

/-- A grind with 17 independent work bits per draw has the tail bound charged
in `LowSelection.clean` at the private cap of `2 ^ 25` draws. -/
theorem low_grind :
    (1 - (1 / 2 : ℝ) ^ 17) ^ (2 ^ 25 : ℕ) ≤ (4 / 5 : ℝ) ^ 1024 := by
  rw [show 25 = 15 + 10 from rfl, pow_add, show (4 / 5 : ℝ) = 1 / (5 / 4) by norm_num]
  exact block_bound (by norm_num) (2 ^ 15) 1024 (by norm_num) (by norm_num)

/-- At the low cap there are 1024 blocks, each with exhaustion factor at most one half. -/
theorem low_tail {p : ℝ} (hl : (1 / 2 : ℝ) ^ 469 ≤ p) (hu : p ≤ 1) :
    (1 - p / 2) ^ (2 ^ 480 : ℕ) ≤ (1 / 2 : ℝ) ^ 1024 := by
  have h₀ : (0 : ℝ) ≤ p / 2 :=
    div_nonneg (le_trans (by positivity) hl) (by norm_num)
  have h₁ : p / 2 ≤ 1 := (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    (hu.trans (by norm_num))
  have h₂ : 2 ≤ 1 + ((2 ^ 470 : ℕ) : ℝ) * (p / 2) := by
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hl (by norm_num : (0 : ℝ) ≤ 2))
      (Nat.cast_nonneg (2 ^ 470))) 1)
    rw [Nat.cast_pow, Nat.cast_ofNat, one_div, div_eq_mul_inv, ← pow_succ, inv_pow,
      mul_inv_cancel₀ (by positivity)]
    norm_num
  rw [show 480 = 470 + 10 from rfl, pow_add, show (2 ^ 10 : ℕ) = 1024 by decide]
  exact block_bound ⟨h₀, h₁⟩ (2 ^ 470) 1024 (by norm_num) h₂

/-- At the low cap, a pass probability of at least `(1 / 2) ^ 469`, strict moment error
at most `(1 / 2) ^ 140` and extra pass probability at most `(1 / 2) ^ 613` suffice for
the distance and exhaustion bounds if strict successes retain the same proof. -/
theorem low_selection {C R X Y : Type*} [Fintype C] [Fintype R] [Fintype X] [Fintype Y]
    [DecidableEq X] (oracle : Law C) (coins : Law R) (strict relaxed : C → R → Option X)
    (observe : C → Option X → Law Y) (sim : Law Y) {p δ : ℝ}
    (hl : (1 / 2 : ℝ) ^ 469 ≤ p) (hu : p ≤ 1) (hd : δ ≤ (1 / 2 : ℝ) ^ 140)
    (hm : AttemptMoments oracle (fun q ↦ trial coins (strict q)) observe sim p δ)
    (keep : ∀ q r x, strict q r = some x → relaxed q r = some x)
    (hb : extraPass oracle coins strict relaxed ≤ (1 / 2 : ℝ) ^ 613) :
    tv (attempts oracle (fun q ↦ trial coins (relaxed q)) observe (2 ^ 480)) sim <
        (1 / 2 : ℝ) ^ 132 ∧
      reject (step oracle fun q ↦ retry (trial coins (relaxed q)) (2 ^ 480)) <
        (1 / 2 : ℝ) ^ 135 := by
  have hp : 0 < p ∧ p ≤ 1 := ⟨lt_of_lt_of_le (by positivity) hl, hu⟩
  have tail : (1 - p / 2) ^ (2 ^ 480 : ℕ) ≤ (1 / 2 : ℝ) ^ 140 :=
    (low_tail hl hu).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide))
  constructor
  · refine (tv_relaxed oracle coins strict relaxed observe sim hp hm keep hb _).trans_lt ?_
    refine lt_of_le_of_lt (add_le_add_right (add_le_add
      (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 18)) tail) _) ?_
    rw [Nat.cast_pow, Nat.cast_ofNat, show 613 = 480 + 133 from rfl, pow_add, ← mul_assoc,
      ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow]
    norm_num
  refine (reject_attempts_relax oracle coins strict relaxed keep _).trans_lt ?_
  refine (reject_attempts oracle _ observe sim hp hm _).trans_lt ?_
  refine lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 12)) tail) ?_
  norm_num

end

end LeanVM.Privacy

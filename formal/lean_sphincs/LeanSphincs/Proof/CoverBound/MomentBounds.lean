module

public import LeanSphincs.Proof.CoverBound.SecondMoment
public import LeanSphincs.Proof.Checkers.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.List.GetD
public import LeanSphincs.Proof.CoverBound.FirstMoment

@[expose] public section

/-! Rational upper bounds of the per-tree moments. `Ψ1(n)` and `Ψ2(n)` are exact fractions over `A^n` and
`A^(n+1)`, `A = 2^a`. The kernel computes their numerators over `2^128`, rounded up: in `ℕ` for `Ψ1`
(`cdiv`), in `ℤ` for `Ψ2` (`cdivZ`), whose numerator is an alternating sum. -/

open ENNReal

namespace leanSphincs.Security.H0

set_option linter.unusedSectionVars false

theorem getD_map_range {α : Type} (f : ℕ → α) (d : α) (N i : ℕ) (hi : i < N) :
    ((List.range N).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

theorem list_sum_range {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∀ n,
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => rfl
  | n + 1 => by
      rw [List.range_succ, List.map_append, List.sum_append, list_sum_range f n,
        Finset.sum_range_succ]
      simp

/-! ### Rounding up -/

theorem self_le_cdiv_mul (a b : ℕ) (hb : 0 < b) : a ≤ cdiv a b * b := by
  unfold cdiv
  have h1 := Nat.lt_div_mul_add (a := a + b - 1) hb
  have h2 := Nat.div_mul_le_self (a + b - 1) b
  generalize (a + b - 1) / b = q at *
  omega

theorem le_cdiv {a b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ (cdiv a b : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast self_le_cdiv_mul a b hb

theorem div_le_cdiv_div {x d : ℕ} (hd : 0 < d) :
    (x : ℝ) / d ≤ ((cdiv (2 ^ 128 * x) d : ℕ) : ℝ) / 2 ^ 128 := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 128)]
  calc (x : ℝ) / d * 2 ^ 128 = ((2 ^ 128 * x : ℕ) : ℝ) / d := by push_cast; ring
    _ ≤ _ := le_cdiv hd

theorem div_le_cdivZ_div {x d : ℤ} (hd : 0 < d) :
    (x : ℝ) / d ≤ (((cdivZ (2 ^ 128 * x) d).toNat : ℕ) : ℝ) / 2 ^ 128 := by
  set y : ℤ := 2 ^ 128 * x with hy
  have h : (y : ℚ) / d ≤ (cdivZ y d : ℚ) := le_cdivZ hd
  have h' : (y : ℝ) / d ≤ ((cdivZ y d : ℤ) : ℝ) := by exact_mod_cast h
  have h'' : ((cdivZ y d : ℤ) : ℝ) ≤ (((cdivZ y d).toNat : ℕ) : ℝ) := by
    exact_mod_cast Int.self_le_toNat (cdivZ y d)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 128)]
  calc (x : ℝ) / d * 2 ^ 128 = (y : ℝ) / d := by rw [hy]; push_cast; ring
    _ ≤ _ := le_trans h' h''

/-! ### The moment bounds -/

/-- The upper bounds of `Ψ1(n)` and `Ψ2(n)`, numerators over `2^128`. -/
def P1Q (a n : ℕ) : ℚ := (p1N a n : ℚ) / 2 ^ 128

def P2Q (a n : ℕ) : ℚ := (p2N a n : ℚ) / 2 ^ 128

variable [Params]

open Concrete

theorem Ψ1R_frac (n : ℕ) :
    Ψ1R n = (((2 ^ forsHeight) ^ n - (2 ^ forsHeight - 1) ^ n : ℕ) : ℝ) /
      (((2 ^ forsHeight) ^ n : ℕ) : ℝ) := by
  have hL : leavesR ≠ 0 := ne_of_gt leavesR_pos
  have hA : 1 ≤ 2 ^ forsHeight := Nat.one_le_two_pow
  have hnum : (((2 ^ forsHeight) ^ n - (2 ^ forsHeight - 1) ^ n : ℕ) : ℝ) =
      leavesR ^ n - (leavesR - 1) ^ n := by
    simp only [leavesR]
    push_cast [Nat.cast_sub (Nat.pow_le_pow_left (Nat.sub_le (2 ^ forsHeight) 1) n),
      Nat.cast_sub hA]
    ring
  have hden : (((2 ^ forsHeight) ^ n : ℕ) : ℝ) = leavesR ^ n := by
    simp only [leavesR]
    push_cast
    ring
  rw [hnum, hden, Ψ1R_eq, show (1 : ℝ) - 1 / leavesR = (leavesR - 1) / leavesR by field_simp,
    div_pow]
  field_simp

theorem Ψ2R_frac (n : ℕ) :
    Ψ2R n = ((z2N forsHeight n : ℤ) : ℝ) / (((2 ^ forsHeight : ℤ) ^ (n + 1) : ℤ) : ℝ) := by
  have hL : leavesR ≠ 0 := ne_of_gt leavesR_pos
  have hden : (((2 ^ forsHeight : ℤ) ^ (n + 1) : ℤ) : ℝ) = leavesR ^ (n + 1) := by
    rw [leavesR]; push_cast; ring
  rw [hden, Ψ2R_eq, show (1 : ℝ) - 1 / leavesR = (leavesR - 1) / leavesR by field_simp,
    show (1 : ℝ) - 2 / leavesR = (leavesR - 2) / leavesR by field_simp, div_pow, div_pow, z2N]
  push_cast
  rw [show ((2 : ℝ) ^ forsHeight) = leavesR from rfl]
  field_simp
  ring

theorem Ψ1R_le (n : ℕ) : Ψ1R n ≤ ((P1Q forsHeight n : ℚ) : ℝ) := by
  have hcast : ((P1Q forsHeight n : ℚ) : ℝ) = ((p1N forsHeight n : ℕ) : ℝ) / 2 ^ 128 := by
    rw [P1Q]; push_cast; ring
  rw [hcast, Ψ1R_frac, p1N]
  exact div_le_cdiv_div (by positivity)

theorem Ψ2R_le (n : ℕ) : Ψ2R n ≤ ((P2Q forsHeight n : ℚ) : ℝ) := by
  have hcast : ((P2Q forsHeight n : ℚ) : ℝ) = ((p2N forsHeight n : ℕ) : ℝ) / 2 ^ 128 := by
    rw [P2Q]; push_cast; ring
  rw [hcast, Ψ2R_frac, p2N]
  exact div_le_cdivZ_div (by positivity)

end leanSphincs.Security.H0

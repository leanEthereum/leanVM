module

public import Mathlib.Analysis.Normed.Field.Lemmas

@[expose] public section

/-! Checkers: rounding and exponential bounds, the integer moment tables and the Poisson table, evaluated by
the certificates with `decide +kernel`. No proof is imported; each section names the module that has them. -/

set_option exponentiation.threshold 512

/-! ### From `Base/SplitCert.lean` -/

namespace leanSphincs.Base.H0

def rdown (x : ℚ) (P : ℕ) : ℚ := ((⌊x * 2 ^ P⌋ : ℤ) : ℚ) / 2 ^ P

def rup (x : ℚ) (P : ℕ) : ℚ := ((⌈x * 2 ^ P⌉ : ℤ) : ℚ) / 2 ^ P

/-- Iterated squaring, rounded up: an upper bound for `x^(2^s)`. -/
def sqUp (P : ℕ) : ℕ → ℚ → ℚ
  | 0, x => x
  | s + 1, x => sqUp P s (rup (x * x) P)

/-- `sqUp` on the numerators over `2^P` (`sqUp_intCast_div`). -/
def sqUpZ (P : ℕ) : ℕ → ℤ → ℤ
  | 0, m => m
  | s + 1, m => sqUpZ P s (-(-(m * m) / ((2 ^ P : ℕ) : ℤ)))

/-- `sqUp P s (rup (1 / (1 - u / 2 ^ s)) P)` (`expUp_def`), computed by `sqUpZ`: the kernel evaluates the
squarings in integers, several times faster than in `ℚ`. -/
def expUp (u : ℚ) (s P : ℕ) : ℚ := (sqUpZ P s ⌈1 / (1 - u / 2 ^ s) * 2 ^ P⌉ : ℚ) / 2 ^ P

def expLowGo (u : ℚ) (P : ℕ) : ℕ → ℕ → ℚ → ℚ → ℚ
  | 0, _, t, acc => acc + t
  | r + 1, j, t, acc => expLowGo u P r (j + 1) (rdown (t * u / (j + 1)) P) (acc + t)

/-- `expLowGo u P` on the numerators over `2^P` of `t` and `acc`, for `u = p / q` (`expLowGo_intCast_div`). -/
def expLowGoZ (p : ℤ) (q : ℕ) : ℕ → ℕ → ℤ → ℤ → ℤ
  | 0, _, t, acc => acc + t
  | r + 1, j, t, acc => expLowGoZ p q r (j + 1) (t * p / ((q * (j + 1) : ℕ) : ℤ)) (acc + t)

/-- Lower bound for `e^u` from `J + 1` terms of the series: `expLowGo u P J 0 1 0` (`expLow_def`),
computed by `expLowGoZ` in integers. -/
def expLow (u : ℚ) (J P : ℕ) : ℚ := (expLowGoZ u.num u.den J 0 (2 ^ P : ℕ) 0 : ℚ) / 2 ^ P

def eLowQ : ℚ := 27182818283 / 10 ^ 10

theorem le_rup (x : ℚ) (P : ℕ) : x ≤ rup x P := by
  unfold rup
  rw [le_div_iff₀ (by positivity)]
  exact Int.le_ceil _

theorem sqUp_intCast_div (P : ℕ) :
    ∀ (s : ℕ) (m : ℤ), sqUp P s ((m : ℚ) / 2 ^ P) = (sqUpZ P s m : ℚ) / 2 ^ P
  | 0, _ => rfl
  | s + 1, m => by
      simp only [sqUp, sqUpZ]
      rw [← sqUp_intCast_div P s]
      congr 1
      unfold rup
      congr 2
      have e : (m : ℚ) / 2 ^ P * ((m : ℚ) / 2 ^ P) * 2 ^ P = ((m * m : ℤ) : ℚ) / ((2 ^ P : ℕ) : ℚ) := by
        push_cast; field_simp
      rw [e, Rat.ceil_intCast_div_natCast]

theorem expUp_def (u : ℚ) (s P : ℕ) : expUp u s P = sqUp P s (rup (1 / (1 - u / 2 ^ s)) P) := by
  rw [rup, sqUp_intCast_div, expUp]

theorem expLowGo_intCast_div (u : ℚ) (P : ℕ) :
    ∀ (r j : ℕ) (t acc : ℤ), expLowGo u P r j ((t : ℚ) / 2 ^ P) ((acc : ℚ) / 2 ^ P) =
      (expLowGoZ u.num u.den r j t acc : ℚ) / 2 ^ P
  | 0, _, t, acc => by simp only [expLowGo, expLowGoZ]; push_cast; ring
  | r + 1, j, t, acc => by
      simp only [expLowGo, expLowGoZ]
      rw [← expLowGo_intCast_div u P r (j + 1)]
      congr 1
      · unfold rdown
        congr 2
        have hd : (0 : ℚ) < u.den := by exact_mod_cast u.den_pos
        have e : (t : ℚ) / 2 ^ P * u / ((j : ℚ) + 1) * 2 ^ P =
            ((t * u.num : ℤ) : ℚ) / ((u.den * (j + 1) : ℕ) : ℚ) := by
          conv_lhs => rw [← Rat.num_div_den u]
          push_cast; field_simp
        rw [e, Rat.floor_intCast_div_natCast]
      · push_cast; ring

theorem expLow_def (u : ℚ) (J P : ℕ) : expLow u J P = expLowGo u P J 0 1 0 := by
  have h := expLowGo_intCast_div u P J 0 ((2 ^ P : ℕ) : ℤ) 0
  rw [expLow, ← h]
  congr 1
  · push_cast; exact div_self (by positivity)
  · simp

end leanSphincs.Base.H0

/-! ### From `CoverBound/MomentBounds.lean` -/

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- `⌈x / y⌉` for `y > 0`. -/
def cdivZ (x y : ℤ) : ℤ := -((-x) / y)

theorem le_cdivZ {x y : ℤ} (hy : 0 < y) : (x : ℚ) / y ≤ cdivZ x y := by
  have h := Int.ediv_mul_le (-x) (ne_of_gt hy)
  have h' : x ≤ cdivZ x y * y := by unfold cdivZ; linarith
  rw [div_le_iff₀ (by exact_mod_cast hy)]
  exact_mod_cast h'

theorem le_cdivZ_div {q : ℚ} {x y : ℤ} {P : ℕ} (hy : 0 < y) (h : q * 2 ^ P = x / y) :
    q ≤ (cdivZ x y : ℚ) / 2 ^ P := by
  rw [le_div_iff₀ (by positivity), h]
  exact le_cdivZ hy

/-- The numerator over `2^128` of the bound of `Ψ1(n)`, for trees of height `a`. -/
def p1N (a n : ℕ) : ℕ := cdiv (2 ^ 128 * ((2 ^ a) ^ n - (2 ^ a - 1) ^ n)) ((2 ^ a) ^ n)

/-- The exact numerator of `Ψ2(n)` over `A^(n+1)`, `A = 2^a`. -/
def z2N (a n : ℕ) : ℤ :=
  (2 ^ a : ℤ) ^ (n + 1) - 2 * 2 ^ a * (2 ^ a - 1) ^ n + (2 ^ a - 1) ^ n +
    (2 ^ a - 1) * (2 ^ a - 2) ^ n

def p2N (a n : ℕ) : ℕ := (cdivZ (2 ^ 128 * z2N a n) ((2 ^ a : ℤ) ^ (n + 1))).toNat

end leanSphincs.Security.H0

/-! ### From `CoverBound/MomentTable.lean` -/

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

/-- The numerators over `2^128` of the upper bounds of `Ψ1(n)`, `n ≤ 255`. -/
def P1L (a : ℕ) : List ℕ := (List.range 256).map (p1N a)

/-- Upper bounds of `Ψ1(n)`, `n ≤ 255`. -/
def P1tab (a : ℕ) : List ℚ := (P1L a).map fun x : ℕ => (x : ℚ) / 2 ^ 128

def P2L (a : ℕ) : List ℕ := (List.range 256).map (p2N a)

def P2tab (a : ℕ) : List ℚ := (P2L a).map fun x : ℕ => (x : ℚ) / 2 ^ 128

end leanSphincs.Security.H0

/-! ### From `CoverBound/HTermCertificate.lean` -/

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

/-- A Poisson table: rate bound `m / 2^64`, weight bounds `pm[n] / 2^P` for `n ≤ n1 + 1`, and `J`
series terms for `e^μ̄`. -/
structure PoisT where
  m : ℕ
  P : ℕ
  J : ℕ
  pm : List ℕ

end leanSphincs.Security.H0

namespace leanSphincs.Security.H0.PoisT

open leanSphincs.Base.H0

def mu (t : PoisT) : ℚ := (t.m : ℚ) / 2 ^ 64

def n1 (t : PoisT) : ℕ := t.pm.length - 2

def pb (t : PoisT) (n : ℕ) : ℚ := (t.pm.getD n 0 : ℚ) / 2 ^ t.P

def r (t : PoisT) : ℚ := t.mu / (t.n1 + 2)

end leanSphincs.Security.H0.PoisT

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

/-- The check of a Poisson table: its entries bound the Poisson weights from above, and `μ / (n1 + 2) < 1`. -/
def checkPT (t : PoisT) : Bool :=
  decide (2 ≤ t.pm.length) &&
    decide ((2 : ℚ) ^ t.P ≤ (t.pm.getD 0 0 : ℚ) * expLow t.mu t.J t.P) &&
    decide (∀ n < t.pm.length - 1, t.pm.getD n 0 * t.m ≤ t.pm.getD (n + 1) 0 * ((n + 1) * 2 ^ 64)) &&
    decide (t.r < 1)

/-- The table is nonnegative, increasing and convex, and the slope `J` is at least its last increment. -/
def checkLeaf (tab : List ℚ) (J : ℚ) : Bool :=
  decide (2 ≤ tab.length) && decide (0 ≤ tab.getD 0 0) &&
    decide (∀ n < tab.length - 1, tab.getD n 0 ≤ tab.getD (n + 1) 0) &&
    decide (∀ n < tab.length - 2, 2 * tab.getD (n + 1) 0 ≤ tab.getD n 0 + tab.getD (n + 2) 0) &&
    decide (tab.getD (tab.length - 1) 0 - tab.getD (tab.length - 2) 0 ≤ J)

end leanSphincs.Security.H0

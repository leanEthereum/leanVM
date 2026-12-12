module

public import LeanSphincs.Proof.Checkers.Covers

@[expose] public section

section

/-! Helpers for the certificates rebuilt from their scalars: the entries of a Poisson table (`poisGo`). -/

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

/-- The entries of a Poisson table after the first: `p (n + 1) = ⌈p n · m / ((n + 1) 2^64)⌉`. -/
def poisGo (m : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, n, p =>
      ((p * m + ((n + 1) * 2 ^ 64 - 1)) / ((n + 1) * 2 ^ 64)) ::
        poisGo m k (n + 1) ((p * m + ((n + 1) * 2 ^ 64 - 1)) / ((n + 1) * 2 ^ 64))

end leanSphincs.Security.H0

end

section

/-! The Poisson tables rebuilt by `poisOf`, which pass `checkPT` given `buildOkPT`. -/

namespace leanSphincs.Security.H0

open leanSphincs.Base.H0

theorem length_poisGo (m : ℕ) : ∀ (k n p : ℕ), (poisGo m k n p).length = k
  | 0, _, _ => rfl
  | k + 1, n, _ => by simp only [poisGo, List.length_cons, length_poisGo m k (n + 1)]

theorem poisGo_step (m : ℕ) : ∀ (k n p i : ℕ), i < k →
    (p :: poisGo m k n p).getD i 0 * m ≤ (p :: poisGo m k n p).getD (i + 1) 0 * ((n + i + 1) * 2 ^ 64)
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, n, p, 0, _ => by
      simp only [poisGo, List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero]
      exact le_ceilDiv _ _ (by positivity)
  | k + 1, n, p, i + 1, h => by
      have := poisGo_step m k (n + 1) ((p * m + ((n + 1) * 2 ^ 64 - 1)) / ((n + 1) * 2 ^ 64)) i (by omega)
      simp only [poisGo, List.getD_cons_succ] at this ⊢
      rwa [show n + (i + 1) + 1 = n + 1 + i + 1 by omega]

/-- The Poisson table of rate `m / 2^64` with entries `0, …, n1 + 1` and first weight `p0`. -/
def poisOf (m P J n1 p0 : ℕ) : PoisT := ⟨m, P, J, p0 :: poisGo m (n1 + 1) 0 p0⟩

/-- What `checkPT` needs beyond the construction: the first weight, through `expLowN`. -/
def buildOkPT (t : PoisT) : Bool :=
  decide (2 ^ t.P * 2 ^ t.P ≤ t.pm.getD 0 0 * expLowN t.m (2 ^ 64) t.P t.J 0 (2 ^ t.P) 0) && decide (t.r < 1)

/-- A rebuilt Poisson table passes `checkPT`. -/
theorem checkPT_poisOf {m P J n1 p0 : ℕ} (h : buildOkPT (poisOf m P J n1 p0) = true) :
    checkPT (poisOf m P J n1 p0) = true := by
  simp only [buildOkPT, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [checkPT, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_⟩, fun n hn => ?_⟩, h.2⟩
  · show 2 ≤ (_ :: poisGo _ _ _ _).length
    simp only [List.length_cons, length_poisGo]; omega
  · rw [expLow_eq (by positivity) (show (poisOf m P J n1 p0).mu = (m : ℚ) / ((2 ^ 64 : ℕ) : ℚ) by
      simp only [PoisT.mu, poisOf, Nat.cast_pow, Nat.cast_ofNat])]
    have h1 : ((2 ^ (poisOf m P J n1 p0).P * 2 ^ (poisOf m P J n1 p0).P : ℕ) : ℚ) ≤
        (((poisOf m P J n1 p0).pm.getD 0 0 * expLowN (poisOf m P J n1 p0).m (2 ^ 64) (poisOf m P J n1 p0).P
          (poisOf m P J n1 p0).J 0 (2 ^ (poisOf m P J n1 p0).P) 0 : ℕ) : ℚ) := by exact_mod_cast h.1
    push_cast at h1
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    exact h1
  · have hl : (poisOf m P J n1 p0).pm.length = n1 + 2 := by
      show (_ :: poisGo _ _ _ _).length = _
      simp only [List.length_cons, length_poisGo]
    have := poisGo_step m (n1 + 1) 0 p0 n (by omega)
    rw [show 0 + n + 1 = n + 1 by omega] at this
    exact this

end leanSphincs.Security.H0

end

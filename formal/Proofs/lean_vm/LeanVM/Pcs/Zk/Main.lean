module

public import LeanVM.Pcs.Zk.Simulator
public import LeanVM.Pcs.Zk.Steps.CoinsCommute
public import LeanVM.Pcs.Zk.Steps.Close

/-!
# leanPCS is zero knowledge

`zeroKnowledge_holds : LeanPcs.ZeroKnowledge zkSimulator`, from the steps of `Transfer.lean`,
`Steps/` and `Simulator.lean`:

| step | from | to | error |
| --- | --- | --- | --- |
| `real_close_rom2'` | the real world | `romWorld` | `(Q + 2^82)² / 2^508` |
| `merkleLazy_close` | `romWorld` | `hybrid2` | `lazyError Q` |
| `commit_coins_commute` | `hybrid2` | `hybrid2' realPick` | `0` |
| `words_close` | `hybrid2' realPick` | `hybrid2' fakePick` | `trimError Q` |
| `ideal_eq` | `hybrid2' fakePick` | the ideal world | `0` |

The errors sum to at most `zeroKnowledgeBound Q` (`errors_le`), and the chain of bounds of `ℝ≥0∞`
is one of `Rat` (`assemble`).
-/

@[expose] public section

namespace LeanPcs.Zk

open OracleComp OracleSpec
open scoped ENNReal

/-! ## The errors -/

/-- The transfer's error, of `ℝ≥0∞`, is the statement's second term, of `Rat`. -/
theorem transferError_eq (Q : Nat) :
    ((Q + 2 ^ 82 : ℕ) ^ 2 : ℝ≥0∞) / 2 ^ 508 =
      ENNReal.ofReal ((((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508 : Rat) : ℝ) := by
  rw [Rpm.ofReal_ratCast_div_two_pow, Rpm.ofReal_ratCast_pow _ (by positivity),
    Rpm.ofReal_ratCast_add (by positivity) (by positivity), Rpm.ofReal_ratCast_natCast,
    Rpm.ofReal_ratCast_pow _ (by positivity), Rpm.ofReal_ratCast_ofNat, div_eq_mul_inv,
    ENNReal.inv_pow, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]

/-- The Merkle-lazy step and the words' step cost at most the statement's first term. -/
theorem lazyError_add_trimError_le (Q : Nat) :
    lazyError Q + trimError Q ≤ ((Q : Rat) + 2 ^ 52) / 2 ^ 128 := by
  have hQ : (0 : Rat) ≤ Q := Nat.cast_nonneg Q
  have h1 : lazyError Q ≤ ((Q : Rat) + 2 ^ 52) / 2 ^ 129 := by
    unfold lazyError
    exact div_le_div₀ (by positivity) (by gcongr <;> norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h2 : trimError Q ≤ ((Q : Rat) + 2 ^ 52) / 2 ^ 129 := by
    unfold trimError
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : (2 : Rat) ^ 189 = 2 ^ 129 * 2 ^ 60 := by rw [← pow_add]
    have e2 : (2 : Rat) ^ 82 = 2 ^ 52 * 2 ^ 30 := by rw [← pow_add]
    have h60 : (1 : Rat) ≤ 2 ^ 60 := one_le_pow₀ (by norm_num)
    have h30 : (2 : Rat) ^ 30 ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [e1, e2]
    calc ((Q : Rat) + 2 ^ 52 * 2 ^ 30) * 2 ^ 129
        ≤ ((Q : Rat) * 2 ^ 60 + 2 ^ 52 * 2 ^ 60) * 2 ^ 129 := by
          gcongr
          exact le_mul_of_one_le_right hQ h60
      _ = ((Q : Rat) + 2 ^ 52) * (2 ^ 129 * 2 ^ 60) := by ring
  have e129 : (2 : Rat) ^ 129 = 2 ^ 128 * 2 := pow_succ 2 128
  calc lazyError Q + trimError Q
      ≤ ((Q : Rat) + 2 ^ 52) / 2 ^ 129 + ((Q : Rat) + 2 ^ 52) / 2 ^ 129 := add_le_add h1 h2
    _ = ((Q : Rat) + 2 ^ 52) / 2 ^ 128 := by
        rw [e129]
        field_simp
        ring

/-- **The errors of the steps sum to at most the zero-knowledge bound.** -/
theorem errors_le (Q : Nat) :
    ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508 + (lazyError Q + trimError Q) ≤ zeroKnowledgeBound Q := by
  unfold zeroKnowledgeBound
  calc ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508 + (lazyError Q + trimError Q)
      ≤ ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508 + ((Q : Rat) + 2 ^ 52) / 2 ^ 128 :=
        add_le_add le_rfl (lazyError_add_trimError_le Q)
    _ = _ := add_comm _ _

/-! ## The chain -/

/-- Three bounds in a row. -/
theorem chain {a p1 p2 b e1 e2 e3 : ℝ≥0∞} (h1 : a ≤ p1 + e1) (h2 : p1 ≤ p2 + e2)
    (h3 : p2 ≤ b + e3) : a ≤ b + (e1 + (e2 + e3)) :=
  calc a ≤ p1 + e1 := h1
    _ ≤ p2 + e2 + e1 := by gcongr
    _ ≤ b + e3 + e2 + e1 := by gcongr
    _ = b + (e1 + (e2 + e3)) := by ring

/-- A bound of `ℝ≥0∞` between probabilities of `Rat` is one of `Rat`. -/
theorem rat_le_of_ofReal_le {a b e1 e2 e3 : Rat} (hb : 0 ≤ b) (h1 : 0 ≤ e1) (h2 : 0 ≤ e2)
    (h3 : 0 ≤ e3)
    (h : ENNReal.ofReal (a : ℝ) ≤ ENNReal.ofReal (b : ℝ) +
      (ENNReal.ofReal (e1 : ℝ) + (ENNReal.ofReal (e2 : ℝ) + ENNReal.ofReal (e3 : ℝ)))) :
    a ≤ b + (e1 + (e2 + e3)) := by
  rw [← Rpm.ofReal_ratCast_add h2 h3, ← Rpm.ofReal_ratCast_add h1 (add_nonneg h2 h3),
    ← Rpm.ofReal_ratCast_add hb (add_nonneg h1 (add_nonneg h2 h3)),
    ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr
      (add_nonneg hb (add_nonneg h1 (add_nonneg h2 h3))))] at h
  exact_mod_cast h

/-- **The chain of the steps**: two probabilities of `Rat` joined through two of `ℝ≥0∞`, with
errors `t`, `l` and `τ`, differ by at most a bound on the errors' sum, both ways. -/
theorem assemble {real ideal t l τ bound : Rat} {p1 p2 : ℝ≥0∞} (hreal : 0 ≤ real)
    (hideal : 0 ≤ ideal) (ht : 0 ≤ t) (hl : 0 ≤ l) (hτ : 0 ≤ τ)
    (h1 : ENNReal.ofReal (real : ℝ) ≤ p1 + ENNReal.ofReal (t : ℝ) ∧
      p1 ≤ ENNReal.ofReal (real : ℝ) + ENNReal.ofReal (t : ℝ))
    (h2 : p1 ≤ p2 + ENNReal.ofReal (l : ℝ) ∧ p2 ≤ p1 + ENNReal.ofReal (l : ℝ))
    (h3 : p2 ≤ ENNReal.ofReal (ideal : ℝ) + ENNReal.ofReal (τ : ℝ) ∧
      ENNReal.ofReal (ideal : ℝ) ≤ p2 + ENNReal.ofReal (τ : ℝ))
    (hbound : t + (l + τ) ≤ bound) :
    real - ideal ≤ bound ∧ ideal - real ≤ bound := by
  have hri := rat_le_of_ofReal_le hideal ht hl hτ (chain h1.1 h2.1 h3.1)
  have hir := rat_le_of_ofReal_le hreal hτ hl ht (chain h3.2 h2.2 h1.2)
  constructor <;> linarith

/-! ## Zero knowledge -/

/-- **leanPCS is zero knowledge in the random-permutation model**, for the simulator
`zkSimulator`. -/
theorem zeroKnowledge_holds : ZeroKnowledge zkSimulator := by
  intro distinguisher Q hD
  have h1 := real_close_rom2' distinguisher Q hD
  rw [transferError_eq] at h1
  have h2 := merkleLazy_close distinguisher Q hD
  rw [commit_coins_commute] at h2
  have h3 := words_close distinguisher Q hD
  rw [← ideal_eq] at h3
  exact assemble (Rpm.Pr_nonneg _ _) (Rpm.Pr_nonneg _ _) (by positivity)
    (by unfold lazyError; positivity) (by unfold trimError; positivity) h1 h2 h3 (errors_le Q)

end LeanPcs.Zk

end

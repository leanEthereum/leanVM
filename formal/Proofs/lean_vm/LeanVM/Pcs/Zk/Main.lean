module

public import LeanVM.Pcs.Zk.Simulator
public import LeanVM.Pcs.Zk.Calls
public import LeanVM.Pcs.Zk.Step.RomCloseLazy
public import LeanVM.Pcs.Zk.Step.EverBad
public import LeanVM.Pcs.Zk.Step.RefuseClose

/-!
# leanPCS is zero knowledge

`zeroKnowledge_holds : LeanPcs.ZeroKnowledge zkSimulator`, from the steps of `Calls.lean`,
`Step/` and `Simulator.lean` (`zeroKnowledge_of_steps`):

| step | from | to | error |
| --- | --- | --- | --- |
| `RealCloseRom` | the real world | `romWorld` | `(Q + 2^82)² / 2^508` |
| `RomCloseLazy` | `romWorld` | `lazyWorld false realPick` | `lazyError Q` |
| `LazyCloseFake` | `lazyWorld false realPick` | `lazyWorld false fakePick` | `wordsError Q` |
| `RefuseClose` | `lazyWorld false fakePick` | `lazyWorld true fakePick` | `refuseError Q` |
| `IdealEq` | `lazyWorld true fakePick` | the ideal world | `0` |

The errors sum to at most `zeroKnowledgeBound Q` (`errors_le`).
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

/-- The three steps after the transfer cost at most `(Q + 2^82) / 2^188` together. -/
theorem stepErrors_le (Q : Nat) :
    lazyError Q + wordsError Q + refuseError Q ≤ ((Q : Rat) + 2 ^ 82) / 2 ^ 188 := by
  unfold lazyError wordsError refuseError
  have hx : (0 : Rat) ≤ ((Q : Rat) + 2 ^ 82) / 2 ^ 188 := by positivity
  have e189 : (2 : Rat) ^ 189 = 2 ^ 188 * 2 := pow_succ 2 188
  have e190 : (2 : Rat) ^ 190 = 2 ^ 188 * 4 := by
    rw [show (4 : Rat) = 2 ^ 2 by norm_num, ← pow_add]
  have e191 : (2 : Rat) ^ 191 = 2 ^ 188 * 8 := by
    rw [show (8 : Rat) = 2 ^ 3 by norm_num, ← pow_add]
  have e : ((Q : Rat) + 2 ^ 82) / (2 ^ 188 * 2) + ((Q : Rat) + 2 ^ 82) / (2 ^ 188 * 8) +
      ((Q : Rat) + 2 ^ 82) / (2 ^ 188 * 4) = ((Q : Rat) + 2 ^ 82) / 2 ^ 188 * (7 / 8) := by
    field_simp
    ring
  rw [e189, e190, e191, e]
  linarith

/-- **The errors of the steps sum to at most the zero-knowledge bound.** -/
theorem errors_le (Q : Nat) :
    ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508 + (lazyError Q + wordsError Q + refuseError Q) ≤
      zeroKnowledgeBound Q := by
  have hQ : (0 : Rat) ≤ Q := Nat.cast_nonneg Q
  have h : ((Q : Rat) + 2 ^ 82) / 2 ^ 188 ≤ ((Q : Rat) + 2 ^ 52) / 2 ^ 128 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : (2 : Rat) ^ 188 = 2 ^ 128 * 2 ^ 60 := by rw [← pow_add]
    have e2 : (2 : Rat) ^ 82 = 2 ^ 52 * 2 ^ 30 := by rw [← pow_add]
    have h60 : (1 : Rat) ≤ 2 ^ 60 := one_le_pow₀ (by norm_num)
    have h30 : (2 : Rat) ^ 30 ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [e1, e2]
    calc ((Q : Rat) + 2 ^ 52 * 2 ^ 30) * 2 ^ 128
        ≤ ((Q : Rat) * 2 ^ 60 + 2 ^ 52 * 2 ^ 60) * 2 ^ 128 := by
          gcongr
          exact le_mul_of_one_le_right hQ h60
      _ = ((Q : Rat) + 2 ^ 52) * (2 ^ 128 * 2 ^ 60) := by ring
  rw [zeroKnowledgeBound, add_comm]
  exact add_le_add ((stepErrors_le Q).trans h) le_rfl

/-! ## The chain -/

/-- Four bounds in a row. -/
theorem chain {a p1 p2 p3 b e1 e2 e3 e4 : ℝ≥0∞} (h1 : a ≤ p1 + e1) (h2 : p1 ≤ p2 + e2)
    (h3 : p2 ≤ p3 + e3) (h4 : p3 ≤ b + e4) : a ≤ b + (e1 + (e2 + e3 + e4)) :=
  calc a ≤ p1 + e1 := h1
    _ ≤ p2 + e2 + e1 := by gcongr
    _ ≤ p3 + e3 + e2 + e1 := by gcongr
    _ ≤ b + e4 + e3 + e2 + e1 := by gcongr
    _ = b + (e1 + (e2 + e3 + e4)) := by ring

/-- A bound of `ℝ≥0∞` between probabilities of `Rat` is one of `Rat`. -/
theorem rat_le_of_ofReal_le {a b e1 e2 e3 e4 : Rat} (hb : 0 ≤ b) (h1 : 0 ≤ e1) (h2 : 0 ≤ e2)
    (h3 : 0 ≤ e3) (h4 : 0 ≤ e4)
    (h : ENNReal.ofReal (a : ℝ) ≤ ENNReal.ofReal (b : ℝ) +
      (ENNReal.ofReal (e1 : ℝ) + (ENNReal.ofReal (e2 : ℝ) + ENNReal.ofReal (e3 : ℝ) +
        ENNReal.ofReal (e4 : ℝ)))) :
    a ≤ b + (e1 + (e2 + e3 + e4)) := by
  rw [← Rpm.ofReal_ratCast_add h2 h3, ← Rpm.ofReal_ratCast_add (add_nonneg h2 h3) h4,
    ← Rpm.ofReal_ratCast_add h1 (add_nonneg (add_nonneg h2 h3) h4),
    ← Rpm.ofReal_ratCast_add hb (add_nonneg h1 (add_nonneg (add_nonneg h2 h3) h4)),
    ENNReal.ofReal_le_ofReal_iff (Rat.cast_nonneg.mpr
      (add_nonneg hb (add_nonneg h1 (add_nonneg (add_nonneg h2 h3) h4))))] at h
  exact_mod_cast h

/-- Two chains of bounds, one each way, within a bound on the errors' sum. -/
theorem bounds_of_chain {real ideal t l w r bound : Rat}
    (hri : real ≤ ideal + (t + (l + w + r))) (hir : ideal ≤ real + (r + (w + l + t)))
    (hbound : t + (l + w + r) ≤ bound) : real - ideal ≤ bound ∧ ideal - real ≤ bound := by
  constructor <;> linarith

/-! ## Zero knowledge -/

/-- **leanPCS is zero knowledge in the random-permutation model**, for the simulator
`zkSimulator`, from the steps. -/
theorem zeroKnowledge_of_steps (hreal : RealCloseRom) (hlazy : RomCloseLazy)
    (hwords : LazyCloseFake) (hrefuse : RefuseClose) (hideal : IdealEq) :
    ZeroKnowledge zkSimulator := by
  intro distinguisher Q hD
  have h1 := hreal distinguisher Q hD
  rw [transferError_eq] at h1
  have h2 := hlazy distinguisher Q hD
  have h3 := hwords distinguisher Q hD
  have h4 := hrefuse distinguisher Q hD
  rw [← hideal distinguisher] at h4
  have hl : (0 : Rat) ≤ lazyError Q := by unfold lazyError; positivity
  have hw : (0 : Rat) ≤ wordsError Q := by unfold wordsError; positivity
  have hr : (0 : Rat) ≤ refuseError Q := by unfold refuseError; positivity
  have ht : (0 : Rat) ≤ ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508 :=
    div_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)
  have hri := rat_le_of_ofReal_le (Rpm.Pr_nonneg _ _) ht hl hw hr
    (chain h1.1 h2.1 h3.1 h4.1)
  have hir := rat_le_of_ofReal_le (Rpm.Pr_nonneg _ _) hr hw hl ht
    (chain h4.2 h3.2 h2.2 h1.2)
  exact bounds_of_chain hri hir (errors_le Q)

/-- **leanPCS is zero knowledge in the random-permutation model**, for the simulator
`zkSimulator`. -/
theorem zeroKnowledge_holds : ZeroKnowledge zkSimulator :=
  zeroKnowledge_of_steps real_close_rom rom_close_lazy lazy_close_fake refuse_close ideal_eq

end LeanPcs.Zk

end

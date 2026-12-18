module

public import LeanVM.Pcs.Zk.Simulator
public import LeanVM.Pcs.Zk.Calls
public import LeanVM.Pcs.Zk.Step.RomCloseLazy
public import LeanVM.Pcs.Zk.Step.EverBad
public import LeanVM.Pcs.Zk.Step.RefuseClose

/-!
# leanPCS is zero knowledge

`zeroKnowledge_holds : LeanPcs.ZeroKnowledge zkSimulator`, from the steps of `Calls.lean`,
`Step/` and `Simulator.lean` (`zeroKnowledge_tight_of_steps`), at the bound the steps give:

| step | from | to | error |
| --- | --- | --- | --- |
| `RealCloseRom` | the real world | `romWorld` | `(Q + 2^82)² / 2^508` |
| `RomCloseLazy` | `romWorld` | `lazyWorld false realPick` | `lazyError Q` |
| `LazyCloseFake` | `lazyWorld false realPick` | `lazyWorld false fakePick` | `wordsError Q` |
| `RefuseClose` | `lazyWorld false fakePick` | `lazyWorld true fakePick` | `refuseError Q` |
| `IdealEq` | `lazyWorld true fakePick` | the ideal world | `0` |

The errors sum to at most `zeroKnowledgeBoundTight Q` (`errorsTight_le`), which is within the
statement's `zeroKnowledgeBound Q` (`zeroKnowledgeBoundTight_le`).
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

/-- **The bound the steps give**: the sum of the errors of the five steps, term by term. The first
part is a fold challenge of level `0` in `K`, `6 / 2^128`, paid by two steps, and the freshness
of the oracles' answers, each linear in the calls; the second is the transfer's, for building
Keccak-256, SHAKE256-320 and Keccak-f[1600] from one permutation. -/
def zeroKnowledgeBoundTight (Q : Nat) : Rat :=
  ((Q : Rat) + 2 ^ 65) / 2 ^ 189 + ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508

set_option exponentiation.threshold 1100 in
/-- **The errors of the steps sum to at most the bound the steps give.** -/
theorem errorsTight_le (Q : Nat) :
    ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508 + (lazyError Q + wordsError Q + refuseError Q) ≤
      zeroKnowledgeBoundTight Q := by
  have hQ : (0 : Rat) ≤ Q := Nat.cast_nonneg Q
  unfold lazyError m1Error leafBadError m2Error wordsError refuseError zeroKnowledgeBoundTight
    foldInKError
  linarith [show (12 : Rat) / 2 ^ 128 + (2 ^ 38 + 2 ^ 37) / 2 ^ 191 + 2 * (2 ^ 37 / 2 ^ 309) +
    2 ^ 82 / 2 ^ 1000 + 1 / 2 ^ 200 + 2 ^ 41 / 2 ^ 200 ≤ 2 ^ 65 / 2 ^ 189 by norm_num,
    show (Q : Rat) * (2 / 2 ^ 191 + 2 / 2 ^ 309 + 1 / 2 ^ 1000 + 1 / 2 ^ 200) ≤ (Q : Rat) / 2 ^ 189 by
      have : (2 : Rat) / 2 ^ 191 + 2 / 2 ^ 309 + 1 / 2 ^ 1000 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 189 := by
        norm_num
      calc (Q : Rat) * (2 / 2 ^ 191 + 2 / 2 ^ 309 + 1 / 2 ^ 1000 + 1 / 2 ^ 200)
          ≤ (Q : Rat) * (1 / 2 ^ 189) := mul_le_mul_of_nonneg_left this hQ
        _ = (Q : Rat) / 2 ^ 189 := by ring]

set_option exponentiation.threshold 400 in
/-- **The bound the steps give is within the statement's.** -/
theorem zeroKnowledgeBoundTight_le (Q : Nat) :
    zeroKnowledgeBoundTight Q ≤ zeroKnowledgeBound Q := by
  have hQ : (0 : Rat) ≤ Q := Nat.cast_nonneg Q
  unfold zeroKnowledgeBoundTight zeroKnowledgeBound
  have h : ((Q : Rat) + 2 ^ 65) / 2 ^ 189 ≤ ((Q : Rat) + 2 ^ 52) / 2 ^ 128 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e1 : (2 : Rat) ^ 189 = 2 ^ 128 * 2 ^ 61 := by rw [← pow_add]
    have e2 : (2 : Rat) ^ 65 = 2 ^ 52 * 2 ^ 13 := by rw [← pow_add]
    have h61 : (2 : Rat) ^ 13 ≤ 2 ^ 61 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h1 : (1 : Rat) ≤ 2 ^ 61 := one_le_pow₀ (by norm_num)
    rw [e1, e2]
    calc ((Q : Rat) + 2 ^ 52 * 2 ^ 13) * 2 ^ 128
        ≤ ((Q : Rat) * 2 ^ 61 + 2 ^ 52 * 2 ^ 61) * 2 ^ 128 := by
          gcongr
          exact le_mul_of_one_le_right hQ h1
      _ = ((Q : Rat) + 2 ^ 52) * (2 ^ 128 * 2 ^ 61) := by ring
  exact add_le_add h le_rfl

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
`zkSimulator`, from the steps, at the bound they give. -/
theorem zeroKnowledge_tight_of_steps (hreal : RealCloseRom) (hlazy : RomCloseLazy)
    (hwords : LazyCloseFake) (hrefuse : RefuseClose) (hideal : IdealEq) :
    ∀ (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat), distinguisher.CallsAtMost Q →
      Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true) -
          Rpm.Pr (idealWorld zkSimulator distinguisher) (· = true) ≤
            zeroKnowledgeBoundTight Q ∧
        Rpm.Pr (idealWorld zkSimulator distinguisher) (· = true) -
          Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true) ≤ zeroKnowledgeBoundTight Q := by
  intro distinguisher Q hD
  have h1 := hreal distinguisher Q hD
  rw [transferError_eq] at h1
  have h2 := hlazy distinguisher Q hD
  have h3 := hwords distinguisher Q hD
  have h4 := hrefuse distinguisher Q hD
  rw [← hideal distinguisher] at h4
  have hl : (0 : Rat) ≤ lazyError Q := by
    unfold lazyError m1Error leafBadError foldInKError m2Error; positivity
  have hw : (0 : Rat) ≤ wordsError Q := by unfold wordsError foldInKError; positivity
  have hr : (0 : Rat) ≤ refuseError Q := by unfold refuseError; positivity
  have ht : (0 : Rat) ≤ ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508 :=
    div_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)
  have hri := rat_le_of_ofReal_le (Rpm.Pr_nonneg _ _) ht hl hw hr
    (chain h1.1 h2.1 h3.1 h4.1)
  have hir := rat_le_of_ofReal_le (Rpm.Pr_nonneg _ _) hr hw hl ht
    (chain h4.2 h3.2 h2.2 h1.2)
  exact bounds_of_chain hri hir (errorsTight_le Q)

/-- **leanPCS is zero knowledge in the random-permutation model**, for the simulator
`zkSimulator`, at the bound the steps give. -/
theorem zeroKnowledge_tight :
    ∀ (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat), distinguisher.CallsAtMost Q →
      Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true) -
          Rpm.Pr (idealWorld zkSimulator distinguisher) (· = true) ≤
            zeroKnowledgeBoundTight Q ∧
        Rpm.Pr (idealWorld zkSimulator distinguisher) (· = true) -
          Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true) ≤ zeroKnowledgeBoundTight Q :=
  zeroKnowledge_tight_of_steps real_close_rom rom_close_lazy lazy_close_fake refuse_close ideal_eq

/-- **leanPCS is zero knowledge in the random-permutation model**, for the simulator
`zkSimulator`. -/
theorem zeroKnowledge_holds : ZeroKnowledge zkSimulator := fun distinguisher Q hD ↦
  ⟨(zeroKnowledge_tight distinguisher Q hD).1.trans (zeroKnowledgeBoundTight_le Q),
    (zeroKnowledge_tight distinguisher Q hD).2.trans (zeroKnowledgeBoundTight_le Q)⟩

end LeanPcs.Zk

end

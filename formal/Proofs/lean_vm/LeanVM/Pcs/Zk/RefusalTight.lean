module

public import LeanVM.Pcs.Zk.Refusal

/-!
# Leaving the real world, with the tight error of the Merkle-lazy step

`lazyLeReal_tight`: the Merkle-lazy world on the honest table says `true` at most
`leaveErrorTight ε Q` more often than the real world, for any error `ε` of the bad histories of
the leaves (`LeafBadPlainLe`). The error is the transfer's `(Q + 2^82)² / 2^508`, then the
Merkle-lazy step's: the bad histories, the calls of `H` that meet a hidden leaf (`M1`, at most
`Q + 2^82` calls, each at `leafProb`), and two equal leaves (`M2`).
-/

@[expose] public section

namespace LeanPcs.Zk

open OracleComp OracleSpec
open scoped ENNReal

/-- **The error of the Merkle-lazy step, tight**: the bad histories `ε Q`, the calls of `H`
(`Q + 2^82` of them) that meet a hidden leaf, three leaves at most each at `2^31 / 2^1088`, and
two equal leaves. -/
def lazyErrorTight (ε : ℕ → ℚ) (Q : ℕ) : ℚ :=
  ε Q + 3 * ((Q : ℚ) + 2 ^ 82) * (2 ^ 31 / 2 ^ 1088) + m2Error

/-- **The error of leaving the real world** for the Merkle-lazy world on the honest table, with
the tight error of the Merkle-lazy step. -/
def leaveErrorTight (ε : ℕ → ℚ) (Q : ℕ) : ℚ :=
  ((Q : ℚ) + 2 ^ 82) ^ 2 / 2 ^ 508 + lazyErrorTight ε Q

set_option exponentiation.threshold 1100 in
/-- `M1` and `M2` together have probability at most `lazyErrorTight ε Q`. -/
theorem m1_or_m2_le_tight {ε : ℕ → ℚ} (hε : ∀ Q, 0 ≤ ε Q)
    (hbad : LeafBadPlainLe fun Q ↦ ENNReal.ofReal (ε Q))
    (distinguisher : ZeroKnowledgeDistinguisher) (Q : ℕ) (hD : distinguisher.CallsAtMost Q) :
    Pr{let z ← lazyWorldLogged distinguisher}[M1 z.2 ∨ M2 z.2] ≤
      ENNReal.ofReal (lazyErrorTight ε Q) := by
  refine (prEvent_or_le _ _ _).trans ?_
  refine (add_le_add (m1_le_weak hbad hashed_le_proved distinguisher Q hD)
    (m2_le_proved distinguisher)).trans (le_of_eq ?_)
  have hleaf : leafProb = ENNReal.ofReal ((2 : ℝ) ^ 31 / 2 ^ 1088) := by
    rw [leafProb, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
  have hterm : (3 : ℝ≥0∞) * ((Q + 2 ^ 82 : ℕ) : ℝ≥0∞) * leafProb =
      ENNReal.ofReal (3 * (((Q + 2 ^ 82 : ℕ) : ℝ)) * ((2 : ℝ) ^ 31 / 2 ^ 1088)) := by
    rw [hleaf, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
  have h0 : (0 : ℝ) ≤ ε Q := by exact_mod_cast hε Q
  have h1 : (0 : ℝ) ≤ 3 * (((Q + 2 ^ 82 : ℕ) : ℝ)) * ((2 : ℝ) ^ 31 / 2 ^ 1088) := by positivity
  have h2 : (0 : ℝ) ≤ (m2Error : ℝ) := by unfold m2Error; positivity
  rw [m1Bound, hterm, ← ENNReal.ofReal_add h0 h1, ← ENNReal.ofReal_add (add_nonneg h0 h1) h2]
  congr 1
  unfold lazyErrorTight
  push_cast
  ring

/-- **The Merkle-lazy world says `true` at most `leaveErrorTight ε Q` more often than the real
world**, if the histories of the leaves turn bad with probability at most `ε Q`. -/
theorem lazyLeReal_tight {ε : ℕ → ℚ} (hε : ∀ Q, 0 ≤ ε Q)
    (hbad : LeafBadPlainLe fun Q ↦ ENNReal.ofReal (ε Q)) :
    Complete.LazyLeReal lazyTrue (leaveErrorTight ε) := by
  intro distinguisher Q hD
  have h1 := (real_close_rom distinguisher Q hD).2
  rw [transferError_eq] at h1
  have hm := m1_or_m2_le_tight hε hbad distinguisher Q hD
  have h2 : lazyTrue distinguisher ≤
      Pr{let b ← romWorld distinguisher}[b = true] + ENNReal.ofReal (lazyErrorTight ε Q) :=
    (merkleLazy_untilBad distinguisher).2.trans (by gcongr)
  have ht : (0 : ℝ) ≤ ((((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508 : Rat) : ℝ) :=
    Rat.cast_nonneg.mpr (div_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _))
  have hl : (0 : ℝ) ≤ ((lazyErrorTight ε Q : Rat) : ℝ) := by
    refine Rat.cast_nonneg.mpr ?_
    unfold lazyErrorTight
    have := hε Q
    unfold m2Error
    positivity
  calc lazyTrue distinguisher
      ≤ Pr{let b ← romWorld distinguisher}[b = true] +
          ENNReal.ofReal (lazyErrorTight ε Q) := h2
    _ ≤ ENNReal.ofReal (Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true)) +
          ENNReal.ofReal ((((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508 : Rat) : ℝ) +
          ENNReal.ofReal (lazyErrorTight ε Q) := by gcongr
    _ = ENNReal.ofReal (Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true)) +
          ENNReal.ofReal (leaveErrorTight ε Q) := by
        rw [add_assoc, ← ENNReal.ofReal_add ht hl, leaveErrorTight, Rat.cast_add]

end LeanPcs.Zk

end

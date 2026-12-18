module

public import LeanVM.Pcs.Zk.Main
public import LeanVM.Pcs.Complete.ZkRefusalLazy

/-!
# What the zero-knowledge proof gives the refusals' bound of completeness

The completeness of the zero-knowledge layout bounds the honest prover's refusals from two facts
on the Merkle-lazy world on the honest table (`LeanPcs.Complete.zkRefusal_le_of_zk`).

* `lazyLeReal`: the Merkle-lazy world says `true` at most `leaveError Q` more often than the real
  world, from the transfer and the Merkle-lazy step.
-/

@[expose] public section

namespace LeanPcs.Zk

open OracleComp OracleSpec
open scoped ENNReal

/-- The probability that the Merkle-lazy world on the honest table says `true`. -/
noncomputable def lazyTrue (distinguisher : ZeroKnowledgeDistinguisher) : ℝ≥0∞ :=
  Pr{let b ← lazyWorld false realPick distinguisher}[b = true]

/-- **The error of leaving the real world** for the Merkle-lazy world on the honest table: the
transfer's and the Merkle-lazy step's. -/
def leaveError (Q : Nat) : Rat := ((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508 + lazyError Q

/-- **The Merkle-lazy world says `true` at most `leaveError Q` more often than the real
world.** -/
theorem lazyLeReal : Complete.LazyLeReal lazyTrue leaveError := by
  intro distinguisher Q hD
  have h1 := (real_close_rom distinguisher Q hD).2
  rw [transferError_eq] at h1
  have h2 := (rom_close_lazy distinguisher Q hD).2
  have ht : (0 : ℝ) ≤ ((((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508 : Rat) : ℝ) :=
    Rat.cast_nonneg.mpr (div_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _))
  have hl : (0 : ℝ) ≤ ((lazyError Q : Rat) : ℝ) :=
    Rat.cast_nonneg.mpr
      (by unfold lazyError m1Error leafBadError foldInKError m2Error; positivity)
  calc lazyTrue distinguisher
      ≤ Pr{let b ← romWorld distinguisher}[b = true] + ENNReal.ofReal (lazyError Q) := h2
    _ ≤ ENNReal.ofReal (Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true)) +
          ENNReal.ofReal ((((Q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508 : Rat) : ℝ) +
          ENNReal.ofReal (lazyError Q) := by gcongr
    _ = ENNReal.ofReal (Rpm.Pr (Rpm.run (realWorld distinguisher)) (· = true)) +
          ENNReal.ofReal (leaveError Q) := by
        rw [add_assoc, ← ENNReal.ofReal_add ht hl, leaveError, Rat.cast_add]

end LeanPcs.Zk

end

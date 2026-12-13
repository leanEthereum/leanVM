module

public import HashSignatures.Statement.HashSignatures
public import Mathlib.Data.Fintype.EquivFin
public import VCVio.OracleComp.Constructions.SampleableType.Measure

@[expose] public section

/-!
# Guessing uniform bytes

There are `2^(8n)` strings of `n` bytes (`card_bytes`), so an event that at most one of them
satisfies holds of uniform bytes with probability at most `2^-(8n)` (`probEvent_uniformBytes_le`):
the bound on guessing a secret key.
-/

open OracleComp
open scoped ENNReal

namespace HashSig

theorem card_bytes (n : ℕ) : Fintype.card (Vector UInt8 n) = 2 ^ (8 * n) := by
  rw [Fintype.card_congr (arrayVectorEquivFin UInt8 n), Fintype.card_fun, Fintype.card_fin,
    pow_mul, ← FinEnum.card_eq_fintypeCard]
  rfl

/-- **One guess at `n` uniform bytes**: an event at most one byte string satisfies holds with
probability at most `2^-(8n)`. -/
theorem probEvent_uniformBytes_le (n : ℕ) (p : Vector UInt8 n → Prop)
    (hp : ∀ x y, p x → p y → x = y) :
    Pr{let x ← ($ᵗ Vector UInt8 n : ProbComp (Vector UInt8 n))}[p x] ≤
      1 / ((2 ^ (8 * n) : ℕ) : ℝ≥0∞) := by
  classical
  rw [SampleableType.prEvent_uniformSample, card_bytes]
  have hcard : (Finset.univ.filter p).card ≤ 1 :=
    Finset.card_le_one.mpr fun x hx y hy ↦ hp x y (Finset.mem_filter.mp hx).2
      (Finset.mem_filter.mp hy).2
  exact ENNReal.div_le_div_right (by exact_mod_cast hcard) _

end HashSig

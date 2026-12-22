module

public import ProverAsm.Model.KeccakGkr.Power.Value
public import ProverAsm.Model.KeccakGkr.Layer.Product
import Mathlib.Tactic.FinCases

/-!
# `quad_sums` in a round

`Round::add` calls `quad_sums` on rows of `BITS` positions, a run per lane of `64` positions,
reading `T1` and `T2` from `along(j, 1)` and `along(j, 2)`. There its sums are Layer's
`quadSums`.
-/

namespace ProverAsm.Model.KeccakGkr.Power

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverAsm.Model.KeccakGkr.Layer (RoundData Row quadSums sumRange_eq sum_range_mul)

@[expose] public section

/-- `Round::add`'s sources (`shifted`): lane `i` reads `T1` and `T2` from `along(64i, 1)` and
`along(64i, 2)`. -/
def roundSources (idx : Nat) : Nat × Nat := (keccakAlong (64 * idx) 1, keccakAlong (64 * idx) 2)

/-- Along a lane, `along` moves every position of the lane alike. -/
theorem keccakAlong_lane {idx o : Nat} (ho : o < 64) (k : Nat) :
    keccakAlong (64 * idx) k + o = keccakAlong (64 * idx + o) k := by
  simp only [keccakAlong]; omega

/-- **`Round::add`'s `quad_sums` are `quadSums`**: on word rows whose entries are, at `s`, the
weights, the constants and the four rows of `rd` and `T`, sum `m` is `quadSums rd T m`. -/
theorem PowerField.quadSumsPortable_eq_quadSums {F : PowerField} {s : E} (hv : F.Valid s)
    {w c : Nat → Nat} {t : Fin 4 → Nat → Nat} (hw : Words (3 * keccakBits) w)
    (hc : Words (3 * keccakBits) c) (ht : ∀ i, Words (3 * keccakBits) (t i)) (rd : RoundData)
    (T : Fin 4 → Row) (hW : ∀ j < keccakBits, rd.weights.getD j 0 = entryAt w keccakBits j s)
    (hC : ∀ j < keccakBits, rd.constant j = entryAt c keccakBits j s)
    (hT : ∀ i, ∀ j < keccakBits, (T i).getD j 0 = entryAt (t i) keccakBits j s) (m : Fin 8) :
    wordsAt 6 (F.quadSumsPortable (F.splitRow w keccakBits) c t keccakBits 64 roundSources m) s =
      quadSums rd T m := by
  have hsrc : ∀ idx < keccakBits / 64,
      (roundSources idx).1 + 64 ≤ keccakBits ∧ (roundSources idx).2 + 64 ≤ keccakBits := by
    intro idx hidx
    simp only [roundSources, keccakAlong, keccakBits] at hidx ⊢
    omega
  rw [F.quadSumsPortable_at hv hw hc ht hsrc m, quadSums, sumRange_eq, sumRange_eq,
    show Finset.range keccakBits = Finset.range (25 * 64) from rfl, sum_range_mul,
    show keccakBits / 64 = 25 from rfl]
  refine Finset.sum_congr rfl fun idx hidx ↦ ?_
  rw [sumRange_eq]
  refine Finset.sum_congr rfl fun o ho ↦ ?_
  have ho' := Finset.mem_range.mp ho
  have hj : 64 * idx + o < 1600 := by have := Finset.mem_range.mp hidx; omega
  simp only [roundSources, keccakAlong_lane ho', ← hW _ hj, ← hC _ hj,
    ← hT _ _ (Layer.along_lt' hj 1), ← hT _ _ (Layer.along_lt' hj 2)]
  fin_cases m <;> rfl

end

end ProverAsm.Model.KeccakGkr.Power

module

public import Spec.Verifier.Parameters

/-!
# `derive_config`, as the verifier's Rust computes it

`verifier::whir::{whir_queries, derive_config}` (`crates/verifier/src/whir.rs`), which the prover's
commitment and opening call (`lean_vm_core::pcs`, `pcs::whir`): the query counts looked up in
`WHIR_QUERIES` by rate and stack size, and the ladder's folds and rate exponents, by the `while`
loop that folds `SUBSEQUENT_FOLDING_FACTOR` variables (or what remains) while more than
`RESIDUAL_MAX_LOG` remain.

`deriveConfigRs_eq` proves it the specification's `Whir.ladder`, level by level, on every size and
rate: `none` (the Rust's `Err`) outside the admitted window or when the table's counts do not match
the levels.
-/

@[expose] public section

namespace ProverAsm.Model.Layout.Verifier

open LeanVM.Parameters

/-- `MIN_LOG_INV_RATE`, `MIN_STACKED_LOG`. -/
def minLogInvRateRs : Nat := 1
def minStackedLogRs : Nat := 16

/-- `INITIAL_FOLDING_FACTOR`, `SUBSEQUENT_FOLDING_FACTOR`, `RS_DOMAIN_INITIAL_REDUCTION_FACTOR`,
`RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR`, `RESIDUAL_MAX_LOG`. -/
def initialFoldRs : Nat := 6
def subsequentFoldRs : Nat := 4
def initialReductionRs : Nat := 3
def subsequentReductionRs : Nat := 1
def residualMaxLogRs : Nat := 5

/-- `WHIR_QUERIES`: a row per rate exponent from `MIN_LOG_INV_RATE`, an entry per stack size from
`MIN_STACKED_LOG`. -/
def whirQueriesTableRs : List (List (List Nat)) := [
  [[223,56,30], [223,56,31], [223,56,32], [223,56,32], [223,56,32,22], [223,56,32,22], [224,56,32,23],
    [224,56,32,23], [224,56,32,23,17], [224,56,32,23,17], [224,56,32,23,18], [225,56,32,23,18],
    [225,56,32,23,18,14], [225,56,32,23,18,14], [226,56,32,23,18,14]],
  [[112,45,27], [112,45,28], [112,45,28], [112,45,28], [112,45,28,20], [112,45,28,20], [112,45,28,21],
    [112,45,28,21], [112,45,28,21,16], [112,45,28,21,16], [112,45,28,21,16], [112,45,28,21,16],
    [112,45,28,21,16,13], [113,45,28,21,16,14], [113,45,28,21,17,14]],
  [[75,37,24], [75,37,25], [75,38,25], [75,38,25], [75,38,25,18], [75,38,25,19], [75,38,25,19],
    [75,38,25,19], [75,38,25,19,15], [75,38,25,19,15], [75,38,25,19,15], [75,38,25,19,15],
    [75,38,25,19,15,13], [75,38,25,19,15,13], [75,38,25,19,16,13]],
  [[56,32,22], [56,32,22], [56,32,23], [56,32,23], [56,32,23,17], [56,32,23,17], [56,32,23,18],
    [56,32,23,18], [56,32,23,18,14], [56,32,23,18,14], [56,32,23,18,14], [56,32,23,18,15],
    [56,32,23,18,15,12], [57,32,23,18,15,12], [57,33,23,18,15,12]]]

/-- `whir_queries`: `checked_sub` then `get` on each index. -/
def whirQueriesRs (logN logInvRate : Nat) : Option (List Nat) :=
  if logInvRate < minLogInvRateRs ∨ logN < minStackedLogRs then none
  else
    match whirQueriesTableRs[logInvRate - minLogInvRateRs]? with
    | none => none
    | some row => row[logN - minStackedLogRs]?

/-- `whir::WhirConfig`. -/
structure WhirConfigRs where
  logInvRates : List Nat
  folds : List Nat
  queries : List Nat
  deriving DecidableEq

/-- The `while remaining > RESIDUAL_MAX_LOG` loop of `derive_config`, `fuel` bounding it (each turn
folds at least one variable). -/
def deriveLoop : (fuel : Nat) → (folds logInvRates : List Nat) → (remaining : Nat) → List Nat × List Nat
  | 0, folds, logInvRates, _ => (folds, logInvRates)
  | fuel + 1, folds, logInvRates, remaining =>
    if remaining > residualMaxLogRs then
      let reduction := if folds.length = 1 then initialReductionRs else subsequentReductionRs
      let logInvRates := logInvRates ++ [logInvRates.getLastD 0 + folds.getLastD 0 - reduction]
      let fold := min subsequentFoldRs remaining
      deriveLoop fuel (folds ++ [fold]) logInvRates (remaining - fold)
    else (folds, logInvRates)

/-- `derive_config`: `None` for the Rust's `Err` (no tabulated counts, or as many as the levels). -/
def deriveConfigRs (logN logInvRate : Nat) : Option WhirConfigRs :=
  match whirQueriesRs logN logInvRate with
  | none => none
  | some queries =>
    let (folds, logInvRates) := deriveLoop logN [initialFoldRs] [logInvRate] (logN - initialFoldRs)
    if queries.length = folds.length then some ⟨logInvRates, folds, queries⟩ else none

/-- The specification's ladder as the Rust's config: the rate exponents, the folds, the counts. -/
def WhirConfigRs.ofLadder (levels : List Whir.Level) : WhirConfigRs :=
  ⟨levels.map (·.logInvRate), levels.map (·.fold), levels.map (·.queries)⟩

/-- Inside the window, by evaluation: the sizes `16…30` and the rates `1…4`. -/
private theorem deriveConfigRs_eq_admissible :
    ∀ logN < 31, ∀ logInvRate < 5, Whir.Admissible logN logInvRate →
      deriveConfigRs logN logInvRate = (Whir.ladder logN logInvRate).map WhirConfigRs.ofLadder := by
  decide

/-- Outside the window there are no counts. -/
private theorem whirQueriesRs_none {logN logInvRate : Nat} (h : ¬Whir.Admissible logN logInvRate) :
    whirQueriesRs logN logInvRate = none := by
  have hrows : whirQueriesTableRs.length = 4 := rfl
  have hrow : ∀ row ∈ whirQueriesTableRs, row.length = 15 := by decide
  unfold whirQueriesRs
  unfold Whir.Admissible Whir.minLogStack Whir.maxLogStack at h
  unfold minLogInvRateRs minStackedLogRs
  by_cases hlo : logInvRate < 1 ∨ logN < 16
  · simp only [hlo, ↓reduceIte]
  · simp only [hlo, ↓reduceIte]
    by_cases hr : logInvRate ≤ 4
    · have hi : logInvRate - 1 < whirQueriesTableRs.length := by omega
      rw [List.getElem?_eq_getElem hi]
      exact List.getElem?_eq_none (by rw [hrow _ (List.getElem_mem hi)]; omega)
    · rw [List.getElem?_eq_none (by omega)]

/-- **`derive_config` is `Whir.ladder`**, level by level, on every size and rate. -/
theorem deriveConfigRs_eq (logN logInvRate : Nat) :
    deriveConfigRs logN logInvRate = (Whir.ladder logN logInvRate).map WhirConfigRs.ofLadder := by
  by_cases h : Whir.Admissible logN logInvRate
  · have hb : logN < 31 ∧ logInvRate < 5 := by
      unfold Whir.Admissible Whir.minLogStack Whir.maxLogStack at h; omega
    exact deriveConfigRs_eq_admissible logN hb.1 logInvRate hb.2 h
  · simp only [Whir.ladder, h, ↓reduceIte, deriveConfigRs, whirQueriesRs_none h, Option.map_none]

end ProverAsm.Model.Layout.Verifier

end

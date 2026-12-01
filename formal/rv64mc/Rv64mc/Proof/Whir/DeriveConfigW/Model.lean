/-
  Rv64mc.Proof.Whir.DeriveConfigW.Model

  `Model.deriveConfigRust`'s answer in closed form, wherever it has one (`shape`): the folds `6, 4, ..., 4`
  (`foldsOf`), the rates `r, r + 3, r + 6, ...` (`ratesOf`), the variables left at the last level between `2` and
  `5`, at most six levels, the size and rate admissible. The closed form is what `derive_config`'s loop computes (it
  reads back the last rate and fold it pushed); the bounds are what the no-abort campaign needs at WHIR's last level:
  the last fold at most `2 ^ mu` (`last_fold_le`). Wherever `whir_queries` answers, so does `derive_config`, with the
  closed form and the counts it was given (`of_queries`).

  ## Main definitions

  * `foldsOf`, `ratesOf`

  ## Main results

  * `shape`, `last_fold_le`, `of_queries`
-/

import Rv64mc.Model.Whir

namespace Rv64mc.Proof.Whir.DeriveConfigW

/-- The folds of the ladder of size `logN`: `6`, then `4` at each later level. -/
def foldsOf (logN : Nat) : List Nat := 6 :: List.replicate ((logN - 12) / 4 + 1) 4

/-- The rates of the ladder of size `logN` from `r`: `r + 3 k` at level `k`. -/
def ratesOf (logN r : Nat) : List Nat := (List.range ((logN - 12) / 4 + 2)).map fun k => r + 3 * k

private def shapeOk (logN r : Nat) : Bool :=
  match Model.deriveConfigRust logN r with
  | none => true
  | some c => c.folds == foldsOf logN && c.logInvRates == ratesOf logN r &&
      decide (2 ≤ logN - c.folds.sum ∧ logN - c.folds.sum ≤ 5 ∧ c.folds.length ≤ 6)

private theorem shapeOk_window : ∀ logN < 31, ∀ r < 5, shapeOk logN r = true := by
  decide +kernel

/-- **`derive_config`'s answer in closed form**, and its bounds. -/
theorem shape {logN r : Nat} {c : Model.WhirConfigRust} (h : Model.deriveConfigRust logN r = some c) :
    c.folds = foldsOf logN ∧ c.logInvRates = ratesOf logN r ∧ 2 ≤ logN - c.folds.sum ∧ logN - c.folds.sum ≤ 5 ∧
      c.folds.length ≤ 6 ∧ 16 ≤ logN ∧ logN ≤ 30 ∧ 1 ≤ r ∧ r ≤ 4 := by
  have hA : LeanVM.Parameters.Whir.Admissible logN r := by
    by_contra hA
    rw [Model.deriveConfigRust, Model.whirQueriesRust_none hA] at h
    cases h
  have hA' := hA
  unfold LeanVM.Parameters.Whir.Admissible LeanVM.Parameters.Whir.minLogStack LeanVM.Parameters.Whir.maxLogStack at hA'
  have hb := shapeOk_window logN (by omega) r (by omega)
  rw [shapeOk, h] at hb
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
  exact ⟨hb.1.1, hb.1.2, hb.2.1, hb.2.2.1, hb.2.2.2, hA'.1, hA'.2.1, hA'.2.2.1, hA'.2.2.2⟩

/-- **The last level folds at most `2 ^ mu`**, `mu` the variables left there (`novel_basis`' bound at WHIR's last
    level): it folds four, and `mu ≥ 2`. -/
theorem last_fold_le {logN r : Nat} {c : Model.WhirConfigRust} (h : Model.deriveConfigRust logN r = some c) :
    c.folds.getLastD 0 = 4 ∧ c.folds.getLastD 0 ≤ 2 ^ (logN - c.folds.sum) := by
  obtain ⟨hf, -, h2, -⟩ := shape h
  have e : c.folds.getLastD 0 = 4 := by
    rw [hf, foldsOf, List.replicate_succ', ← List.cons_append, List.getLastD_eq_getLast?, List.getLast?_concat]
    rfl
  refine ⟨e, e ▸ ?_⟩
  calc 4 = 2 ^ 2 := rfl
    _ ≤ 2 ^ (logN - c.folds.sum) := Nat.pow_le_pow_right (by decide) h2

private def queriesOk (logN r : Nat) : Bool :=
  match Model.whirQueriesRust logN r with
  | none => true
  | some qs => Model.deriveConfigRust logN r == some ⟨ratesOf logN r, foldsOf logN, qs⟩ &&
      qs.length == (foldsOf logN).length

private theorem queriesOk_window : ∀ logN < 31, ∀ r < 5, queriesOk logN r = true := by
  decide +kernel

/-- **Wherever `whir_queries` answers `qs`**, `derive_config` answers the closed form with `qs`, as many counts as
    folds, and the size and rate are admissible. -/
theorem of_queries {logN r : Nat} {qs : List Nat} (h : Model.whirQueriesRust logN r = some qs) :
    Model.deriveConfigRust logN r = some ⟨ratesOf logN r, foldsOf logN, qs⟩ ∧ qs.length = (foldsOf logN).length ∧
      16 ≤ logN ∧ logN ≤ 30 ∧ 1 ≤ r ∧ r ≤ 4 := by
  have hA : LeanVM.Parameters.Whir.Admissible logN r := by
    by_contra hA
    rw [Model.whirQueriesRust_none hA] at h
    cases h
  unfold LeanVM.Parameters.Whir.Admissible LeanVM.Parameters.Whir.minLogStack LeanVM.Parameters.Whir.maxLogStack at hA
  have hb := queriesOk_window logN (by omega) r (by omega)
  rw [queriesOk, h] at hb
  simp only [Bool.and_eq_true, beq_iff_eq] at hb
  exact ⟨hb.1, hb.2, hA⟩

end Rv64mc.Proof.Whir.DeriveConfigW

/-- info: 'Rv64mc.Proof.Whir.DeriveConfigW.shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.DeriveConfigW.shape

/-- info: 'Rv64mc.Proof.Whir.DeriveConfigW.last_fold_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.DeriveConfigW.last_fold_le

/-- info: 'Rv64mc.Proof.Whir.DeriveConfigW.of_queries' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.DeriveConfigW.of_queries

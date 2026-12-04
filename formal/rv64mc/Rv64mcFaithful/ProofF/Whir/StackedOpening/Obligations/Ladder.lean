/-
  Rv64mcFaithful.ProofF.Whir.StackedOpening.Obligations.Ladder

  **The WHIR ladder over the window**: `derive_config` returns at every `16 ≤ stack_log ≤ 30` and rate from 1 to
  4, and its ladder has the shape `verify_stacked_opening`'s obligations use (`NotVsoFail`, `VsoPLe`). The facts
  are decided once, over the 60 pairs, by `decide +kernel`.

  The final level's `novel_eval` bound `2^mu + f ≤ 2^(mu+1)` is tight at `mu = 2`, the smallest final `mu` the
  ladder leaves.

  ## Main definitions

  * `LadderFacts`

  ## Main results

  * `ladder_facts`
-/

import Rv64mc.Model.Whir

namespace Rv64mc.ProofF.Whir.StackedOpening.Obligations

/-- **The ladder's facts** at `logN`: as many rates and query counts as folds, one to six levels, folds at most 6,
query counts from 1 to 230, the folds summing to `logN - 5` up to `logN`; a non-final level leaves `mu ≥ 1`
variables and at most `2^(mu+1)` coefficients to `novel_eval`'s `f`, the final level `2^mu + f`. -/
structure LadderFacts (logN : Nat) (c : Model.WhirConfigRust) : Prop where
  rates : c.logInvRates.length = c.folds.length
  queries : c.queries.length = c.folds.length
  pos : 1 ≤ c.folds.length
  levels : c.folds.length ≤ 6
  folds : ∀ f ∈ c.folds, f ≤ 6
  count : ∀ q ∈ c.queries, 1 ≤ q
  queryMax : ∀ q ∈ c.queries, q ≤ 230
  sum : c.folds.sum ≤ logN
  sumLow : logN ≤ c.folds.sum + 5
  nonFinal : ∀ i < c.folds.length, i + 1 < c.folds.length → 1 ≤ logN - (c.folds.take (i + 1)).sum ∧
    c.folds.getD i 0 ≤ 2 ^ (logN - (c.folds.take (i + 1)).sum + 1)
  final : 2 ^ (logN - c.folds.sum) + c.folds.getD (c.folds.length - 1) 0 ≤ 2 ^ (logN - c.folds.sum + 1)

/-- `LadderFacts` as a decision at one pair: `false` where `derive_config` fails. -/
private def ladderOk (logN rate : Nat) : Bool :=
  match Model.deriveConfigRust logN rate with
  | none => false
  | some c => decide (c.logInvRates.length = c.folds.length ∧ c.queries.length = c.folds.length ∧
      1 ≤ c.folds.length ∧ c.folds.length ≤ 6 ∧ (∀ f ∈ c.folds, f ≤ 6) ∧ (∀ q ∈ c.queries, 1 ≤ q) ∧
      (∀ q ∈ c.queries, q ≤ 230) ∧ c.folds.sum ≤ logN ∧ logN ≤ c.folds.sum + 5 ∧
      (∀ i < c.folds.length, i + 1 < c.folds.length → 1 ≤ logN - (c.folds.take (i + 1)).sum ∧
        c.folds.getD i 0 ≤ 2 ^ (logN - (c.folds.take (i + 1)).sum + 1)) ∧
      2 ^ (logN - c.folds.sum) + c.folds.getD (c.folds.length - 1) 0 ≤ 2 ^ (logN - c.folds.sum + 1))

private theorem ladderOk_window : ∀ n < 15, ∀ r < 4, ladderOk (n + 16) (r + 1) = true := by
  decide +kernel

/-- **`derive_config` returns a ladder with `LadderFacts`** on the window. -/
theorem ladder_facts {logN rate : Nat} (h1 : 16 ≤ logN) (h2 : logN ≤ 30) (h3 : 1 ≤ rate) (h4 : rate ≤ 4) :
    ∃ c, Model.deriveConfigRust logN rate = some c ∧ LadderFacts logN c := by
  have hb := ladderOk_window (logN - 16) (by omega) (rate - 1) (by omega)
  rw [show logN - 16 + 16 = logN by omega, show rate - 1 + 1 = rate by omega] at hb
  unfold ladderOk at hb
  split at hb
  · cases hb
  · rename_i c hc
    obtain ⟨a, b, c', d, e, f, g, h, i, j, k⟩ := of_decide_eq_true hb
    exact ⟨c, hc, a, b, c', d, e, f, g, h, i, j, k⟩

/--
info: 'Rv64mc.ProofF.Whir.StackedOpening.Obligations.ladder_facts' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ladder_facts

end Rv64mc.ProofF.Whir.StackedOpening.Obligations

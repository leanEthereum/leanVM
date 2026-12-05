/-
  LeanVM.Guest.B1.Whir.CHonNames

  The kinds of open_stacked's callees by index at a configuration, as one decidable proposition.
-/

module

public import LeanVM.Guest.B1.Place.OsMean
public import LeanVM.Guest.Data.NameStrings

/-!
# The callees' kinds, decided

`HonNames c`: the names the body calls at each level map to their kinds (`osKindOf`): the
closing rounds, `fold_final_msg`, each level's message and out-of-domain squeeze;
the helpers it dispatches into (`level_positions`, `level_queries`, `level_residual`,
`level_residual_slow`) to none.
`Whir/CHonNames{0..3}.lean` decide it for the 11 arms at each rate.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Guest.B1

@[expose] public section

/-- **The callees' kinds at a configuration.** -/
def HonNames (c : OsCfg) : Prop :=
  let lv := fun l ↦ c.levels.getD l default
  osKindOf fn_idx% «opening_tail_round» = some .tail ∧
  osKindOf (foldFinalMsgName c.yrLog) = some (.ffm c.yrLog) ∧
  osKindOf (omName (c.yrLen + (lv c.yrLevel).folds, 1)) =
    some (.msg (c.yrLen + (lv c.yrLevel).folds) 1) ∧
  (∀ l < c.yrLevel,
    osKindOf (omName (2 + (lv l).folds, 1)) = some (.msg (2 + (lv l).folds) 1) ∧
    osKindOf (spfName (lv l).logCols) = some (.spf (lv l).logCols) ∧
    osKindOf (osResidualName (lv l)) = none ∧ osKindOf (osSlowName c (lv l)) = none) ∧
  (∀ l < c.levels.length,
    osKindOf (osPositionsName (lv l)) = none ∧ osKindOf (osQueriesName c l (lv l)) = none) ∧
  osKindOf fn_idx% «opening_echo_round» = some .echo ∧
  osKindOf fn_idx% «assert_small_g_power» = none

instance (c : OsCfg) : Decidable (HonNames c) := by
  unfold HonNames; dsimp only; infer_instance

end
end LeanVM.Guest.B1.Whir

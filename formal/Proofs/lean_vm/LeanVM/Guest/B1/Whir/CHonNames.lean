/-
  LeanVM.Guest.B1.Whir.CHonNames

  The kinds of open_stacked's callees by index at a configuration, as one decidable proposition.
-/

module

public import LeanVM.Guest.B1.Place.OsMean
public import LeanVM.Guest.Data.NameStrings

/-!
# The callees' kinds, decided

`HonNames c`: the names the body calls map to their kinds (`osKindOf`): the fold and closing rounds
(`plain_round`), `fold_final_msg`, the final level's message and each other level's out-of-domain
squeeze; the helpers it dispatches into (`level_positions`, `level_queries`, `level_residual`,
`level_residual_slow`) to none. `Whir/CHonNamesAll.lean` decides it for the 11 arms at each rate.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Core LeanVM.Guest.B1

@[expose] public section

/-- **The callees' kinds at a configuration.** -/
def HonNames (c : OsCfg) : Prop :=
  let lv := fun l ↦ c.levels.getD l default
  osKindOf fn_idx% «plain_round» = some .plain ∧
  osKindOf (foldFinalMsgName c.yrLog) = some (.ffm c.yrLog) ∧
  osKindOf (omName (c.yrLen, 1)) = some (.msg c.yrLen 1) ∧
  (∀ l < c.yrLevel,
    osKindOf (spfName (lv l).logCols) = some (.spf (lv l).logCols) ∧
    osKindOf (osResidualName (lv l)) = none ∧ osKindOf (osSlowName c (lv l)) = none) ∧
  (∀ l < c.levels.length,
    osKindOf (osPositionsName (lv l)) = none ∧ osKindOf (osQueriesName c l (lv l)) = none) ∧
  osKindOf fn_idx% «assert_small_g_power» = none

instance (c : OsCfg) : Decidable (HonNames c) := by
  unfold HonNames; dsimp only; infer_instance

end
end LeanVM.Guest.B1.Whir

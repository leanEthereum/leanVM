module

public import LeanSphincs.Proof.SmallBudget.SampleEvents
public import LeanSphincs.Proof.LargeBudget.Covers

@[expose] public section

/-! A budget over a power of two as a real number (`budget_div_ofReal`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner HiddenReveal
  leanSphincs.Base.Domination
open HiddenBridge PotentialA

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

open Completeness SeedModel _root_.leanSphincs.Security.Graph Assembly Reduce Internalize in
attribute [local instance] sampleCellFintypeInst sampleCellDecEq hiddenTableSampleable highsSampleable
  remainingSampleable

theorem budget_div_ofReal (q bits : ℕ) :
    (q : ℝ≥0∞) / ((2 ^ bits : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((q : ℝ) / 2 ^ bits) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]
  push_cast
  norm_num

end leanSphincs.Security.ForsPotential

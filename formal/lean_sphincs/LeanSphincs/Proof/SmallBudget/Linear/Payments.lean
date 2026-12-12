module

public import LeanSphincs.Proof.LazyRun.Interpreter

@[expose] public section

section

/-! The mass of an interpreted run is one (`interp_mass`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenDebt

variable [Params]

open HiddenCost HiddenBridge HiddenOutside HiddenReveal

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

variable {D R A ι : Type} [Fintype ι] [SampleableType R]
variable (tg : Targeting D R ι) (initial : Cache D R) (model : HiddenRows.Model D R A ι)

theorem interp_mass {α : Type} (computation : OracleComp (SourceCostSpec D R ι) α) (budget : ℕ)
    (state : DebtState D R ι) :
    ∑' out, Pr{let x ← interp tg initial model computation budget state}[x = out] = 1 := by
  simp

end leanSphincs.Security.HiddenDebt

end

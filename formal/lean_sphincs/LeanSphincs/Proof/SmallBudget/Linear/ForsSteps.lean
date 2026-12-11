module

public import LeanSphincs.Proof.SmallBudget.Linear.Run
public import LeanSphincs.Proof.SmallBudget.Linear.Start

@[expose] public section

/-! The FORS leaf inputs of a public parameter (`IsFleafIn`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.HiddenBridge

variable [Params]

/-- The FORS leaf inputs of a public parameter: hashes of a FORS secret. -/
def IsFleafIn (parameter : PublicParameter) (input : HashInput) : Prop :=
  ∃ f : PotentialA.FIn, input = f.input parameter

end leanSphincs.Security.HiddenBridge

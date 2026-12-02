/-
  Guest.Functions.Whir.IsZeroDef

  `is_zero`'s meaning, apart from its proof so that per-function proofs reading it import no core IR.
-/

module

public import Guest.Functions.Common.Basic

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value Common.Parameters

@[expose] public section

/-- **`is_zero(w)`**: `1` at `w = 0`, else `0`. -/
def MeaningIsZero : List E → List E → Prop
  | [w], rets => rets = [if w = 0 then 1 else 0]
  | _, _ => False

end
end LeanVM.Guest.Functions

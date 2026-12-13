/-
  Guest.Functions.Digest.PairComplete

  A load that holds reads its word.
-/

module

public import Guest.Functions.ForwardEval.Eval

/-!
# Loads on an evaluated valuation

`rdAt_of_load`: a load that holds reads its word.
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core Common.Parameters
open LeanVM.Guest.Functions.ForwardEval

@[expose] public section

variable {rd : Reader}

theorem rdAt_of_load {p : E} {k : ℕ} {v : E} (h : LoadHolds rd p k v) : rdAt rd p k = v := by
  unfold rdAt; rw [h.2]; rfl

end
end LeanVM.Guest.Functions.Digest

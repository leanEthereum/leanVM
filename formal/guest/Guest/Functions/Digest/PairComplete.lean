/-
  Guest.Functions.Digest.PairComplete

  A load that holds reads its word.
-/

module

public import Guest.Functions.Digest.Basic
public import Guest.Functions.ForwardEval.Canon

/-!
# Loads on an evaluated valuation

`rdAt_of_load`: a load that holds reads its word.
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
  LeanVM.Guest.Value.Keccak Common.Parameters
open LeanVM.Guest.Functions.ForwardEval

@[expose] public section

variable {rd : Reader}

theorem rdAt_of_load {p : E} {k : ℕ} {v : E} (h : LoadHolds rd p k v) : rdAt rd p k = v := by
  unfold rdAt; rw [h.2]; rfl

end
end LeanVM.Guest.Functions.Digest

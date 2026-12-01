/-
  Zkvm.EndToEnd.Complete.Statement

  The statement's completeness error (`Zkvm/Statement/LeanVm.lean`) is the random-oracle theorem's.
-/

module

public import Zkvm.EndToEnd.Complete.Rom
public import Zkvm.FiatShamir.WithHash

/-!
# The statement's completeness error

The statement's completeness error is the random-oracle theorem's `completenessError` evaluated (`completenessError_eq`):

  `completenessError fuel = (13710 + 54825 · (2^29 + 2·fuel + 2)) · (1 - 2^-27 · (1 - 2^-64))^fuel`,

below `2^-257` at a fuel of `2^35` nonces per proof of work (`completenessError_two_pow_35_le`). The `2^29` is the prover's factor `2^(costHeight + 1)`, `costHeight = 28`; the `27` bits are the widest grind the honest prover meets, the bus's (`busGrindLE_twentySeven`).
-/

namespace LeanVM.Protocol.EndToEnd.Complete

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol.Compile Snark
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.KeccakHash
open scoped ENNReal

@[expose] public section

/-- The statement's completeness error is `completenessError`, evaluated. -/
theorem completenessError_eq (fuel : ℕ) :
    LeanVM.completenessError fuel = completenessError fuel := by
  have hc : leanVmCost = 54825 := by decide
  have hQ : completenessQueries fuel = 13710 + 54825 * (2 ^ 29 + 2 * fuel + 2) := by
    rw [completenessQueries, proverFactor, costHeight, hc, leanVmQueryBound_eq]
    ring
  rw [LeanVM.completenessError, completenessError, hQ]
  rfl

end
end LeanVM.Protocol.EndToEnd.Complete

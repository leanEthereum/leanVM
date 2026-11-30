module

public import Mathlib.Basic.ENNReal.Inv

/-!
# The random-permutation transfer's cost

`rpmError q = q² / 2^508`: building Keccak-256 and Keccak-f[1600] from one random permutation
rather than taking them independent random functions, for an experiment of `q` permutation calls
(`Common.keccak256_transfer2`).
-/

namespace LeanVM

open scoped ENNReal

@[expose] public section

/-- The cost of building Keccak-256 and Keccak-f[1600] from one random permutation rather than
taking them independent random functions, for an experiment of `q` permutation calls:
`q² / 2^508` (`Common.keccak256_transfer2`). -/
noncomputable def rpmError (q : ℕ) : ℝ≥0∞ := (q ^ 2 : ℝ≥0∞) / 2 ^ 508

end

end LeanVM

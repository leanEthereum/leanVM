module

public import Common.RandomPermutation

/-!
# The random permutation model

Keccak-f[1600] is modelled as a uniformly random permutation `π` of its state, which every party
queries and the adversary also inverts (`π⁻¹`). The lazily sampled permutation, the oracles of the
model, the run of a computation in it and its cost in calls of `π` and `π⁻¹` are `common`'s
(`Common/RandomPermutation.lean`), so that the proofs here and the statement's game in VCVio
(`Common.SufCma`) share one model; this file names them in `leanSphincs.Model` and adds the eagerly
sampled counterpart (`uniformPermutation`, `permutationImpl`).
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

namespace leanSphincs.Model

/-- A Keccak state: `25` lanes of `64` bits, lane `x + 5y` at index `x + 5y`. -/
abbrev KeccakState := Vector UInt64 25

export Common (PermutationQuery permutationOracleSpec PermutationEdges forwardLookup inverseLookup
  uniformAvoiding lazyRandomPermutation QueryCostAtMost RandomPermutationOracles permutationCallCost
  queryPermutation lazyRandomPermutationOracles runWithRandomPermutation)

/-! ## The eagerly sampled random permutation

Sampling a uniformly random bijection of `KeccakState` at the start and answering `π` and `π⁻¹`
with it gives the same output distribution as `runWithRandomPermutation`
(`Proof/Spec/Eager.lean`). -/

/-- The model's oracles answered by a fixed permutation: coins as they are, `π` and `π⁻¹` its values. -/
def permutationImpl (σ : Equiv.Perm KeccakState) : QueryImpl RandomPermutationOracles ProbComp
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr (.forward x) => pure (σ x)
  | .inr (.inverse y) => pure (σ.symm y)

/-- A uniformly random permutation of the Keccak state. -/
noncomputable def uniformPermutation : ProbComp (Equiv.Perm KeccakState) :=
  letI := SampleableType.ofFintype (Equiv.Perm KeccakState)
  $ᵗ (Equiv.Perm KeccakState)

end leanSphincs.Model

end

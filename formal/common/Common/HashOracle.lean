module

public import Common.RandomPermutation
public import Common.DigestBytes

@[expose] public section

/-!
# The model with a Keccak-256 oracle, a proof device

The statement's model has coins, `π` and `π⁻¹` and nothing else (`RandomPermutationOracles`): every party hashes
with Keccak-256 over `π` (`keccak256OverPermutation`). The proofs of `common`, `lean_xmss`, `lean_sphincs` and
`lean_da` reason with Keccak-256 as one more oracle, answered by the sponge over the same lazily
sampled permutation (`KSpecH`, `kImplH`, `runKH`), a hash of `n` bytes costing its `⌊n / 136⌋ + 1`
permutation calls (`permCallsH`). `Common.PiOnly` proves that the statement's games are these games
with each hash call expanded into its permutation calls, with one distribution and one cost.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Common

open LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- The oracles of the model with a hash oracle: coins, Keccak-256 (its digest's 32 bytes), `π`
and `π⁻¹`. -/
abbrev KSpecH := unifSpec + ((List UInt8 →ₒ DigestBytes) + permutationOracleSpec KeccakState)

/-- Calls of the permutation: a hash of `n` bytes costs `⌊n / 136⌋ + 1` (one per block of the
padded message), a call of `π` or `π⁻¹` one. -/
def permCallsH : KSpecH.Domain → ℕ
  | .inl _ => 0
  | .inr (.inl m) => m.length / 136 + 1
  | .inr (.inr _) => 1

/-- The answers: coins forwarded, Keccak-256 over the lazily sampled permutation, `π` and `π⁻¹`
the lazily sampled permutation. -/
noncomputable def kImplH : QueryImpl KSpecH (StateT (PermutationEdges KeccakState) ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr (.inl m) => Digest256.toBytes <$> keccak256With (fun x ↦ lazyRandomPermutation (.forward x)) m
  | .inr (.inr q) => lazyRandomPermutation q

/-- A game with the hash oracle, run against the lazily sampled random permutation from no
edge. -/
noncomputable def runKH {α : Type} (G : OracleComp KSpecH α) : ProbComp α :=
  (simulateQ kImplH G).run' []

end Common

module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.WriterCost
public import VCVio.EvalDist.Monad.UniformTable
public import EthLib.Cryptography.Hash.Keccak
public import EthLib.Cryptography.Hash.Keccak.Lanes
public import EthLib.Cryptography.Hash.Keccak.Rounds
public import EthLib.Cryptography.Hash.Keccak.State
public import EthLib.Cryptography.Hash.Keccak.Steps
public import EthLib.Cryptography.Proofs.Hash.Keccak.StateSpace
public import EthLib.Cryptography.Proofs.LazyPermutation

/-!
# The random-permutation model

The model (namespace `Common`) over EthLib's Keccak state (`State`): EthLib's permutation oracles
`π` and `π⁻¹` (`PermSpec`), sampled lazily (`lazyPermImpl`), a query cost bounded on every path,
the model's oracles and a game's run, and a computation's queries recorded.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal
open EthLib.Cryptography.Hash.Keccak (State)
open EthLib.Cryptography.LazyPermutation (PermSpec lazyPermImpl)

namespace Common

/-! ## A query cost bounded on every path of a computation -/

/-- **`oa` makes queries of total cost at most `Q` on every path**: whatever the oracles answer, the
costs of the queries `oa` makes add up to at most `Q`, a query `t` costing `cost t`. A worst-case
count, not an expected one. With `permutationCallCost` (below) it counts the calls of `π` and
`π⁻¹`, coins free. -/
def QueryCostAtMost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (oa : OracleComp spec α)
    (cost : ι → ℕ) (Q : ℕ) : Prop :=
  IsQueryBound oa Q (fun t b ↦ cost t ≤ b) (fun t b ↦ b - cost t)

/-! ## The oracles of the model and a game's run -/

/-- **The oracles of the random-permutation model**: coins, then EthLib's `π` and `π⁻¹` on the
Keccak state (`PermSpec`: a query `.inl x` asks `π x`, a query `.inr y` asks `π⁻¹ y`), and nothing
else. Every party hashes with Keccak-256 over `π`: `keccak256ToLanesWith queryPermutation`, or for
leanXMSS and leanSPHINCS EthLib's sponge over `π` (`LeanXmss.xmssHash`,
`LeanSphincs.sphincsHash`). -/
abbrev RandomPermutationOracles := unifSpec + PermSpec State

/-- **The cost that counts permutation calls**: a call of `π` or `π⁻¹` costs one, a coin nothing. -/
def permutationCallCost : RandomPermutationOracles.Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- A call `π x` of the permutation. Keccak-256 over `π` makes one per block of the padded message
(`⌊n / 136⌋ + 1` for `n` bytes). -/
def queryPermutation (x : State) : OracleComp RandomPermutationOracles State :=
  liftM (RandomPermutationOracles.query (.inr (.inl x)))

/-- **A game in the random-permutation model, run** against EthLib's lazily sampled random
permutation (`lazyPermImpl`), from no pair. -/
noncomputable def runWithRandomPermutation {α : Type}
    (game : OracleComp RandomPermutationOracles α) : ProbComp α :=
  (simulateQ lazyPermImpl game).run' []

/-- A transcript: the queries of the model's oracles with their answers, in order (VCVio's
`QueryLog`): coins, `π` and `π⁻¹`. -/
abbrev OracleQueryLog := QueryLog RandomPermutationOracles

/-- **A computation's queries, recorded**: each query asked of the model's oracles, and appended
with its answer to the transcript. -/
def loggedOracles :
    QueryImpl RandomPermutationOracles
      (StateT OracleQueryLog (OracleComp RandomPermutationOracles)) := fun t ↦ do
  let u ← liftM (RandomPermutationOracles.query t)
  modify (· ++ [⟨t, u⟩])
  pure u

end Common

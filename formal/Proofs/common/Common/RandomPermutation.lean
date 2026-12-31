module

public import VCVio.OracleComp.QueryTracking.RandomOracle.Simulation
public import VCVio.OracleComp.Constructions.SampleableType.Measure
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic
public import VCVio.OracleComp.SimSemantics.StateT.StateProjection
public import VCVio.EvalDist.ProbabilityBounds
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Core
public import VCVio.OracleComp.QueryTracking.WriterCost
public import VCVio.EvalDist.Monad.UniformTable
public import Spec.Keccak
public import Common.MonadMorphism

/-!
# The random-permutation model in VCVio

The model (namespace `Common`) in VCVio, over the state of Keccak-f[1600] (`KeccakState`,
`Spec/Keccak.lean`): `π` and `π⁻¹` lazily sampled, a query cost bounded on every path, the model's
oracles and a game's run, a computation's queries recorded, and Keccak-256 over `π` through a
simulation (`simulateQ_keccak256With`). The statement's model is `Security/Probability.lean`'s;
`Common/Probability.lean` proves it this one.
-/

@[expose] public section

open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

/-! ## The random permutation: `π` and `π⁻¹`, lazily sampled -/

namespace Common

/-- A query to a permutation `π` of `S`: forward `π x` or inverse `π⁻¹ y`. -/
inductive PermutationQuery (S : Type) where
  | forward (x : S)
  | inverse (y : S)
  deriving DecidableEq

abbrev permutationOracleSpec (S : Type) : OracleSpec (PermutationQuery S) := PermutationQuery S →ₒ S

/-- The state of a lazily sampled permutation: the edges `(x, π x)` fixed so far, newest first. -/
abbrev PermutationEdges (S : Type) := List (S × S)

variable {S : Type} [DecidableEq S]

def forwardLookup : PermutationEdges S → S → Option S
  | [], _ => none
  | (a, b) :: E, x => if a = x then some b else forwardLookup E x

def inverseLookup : PermutationEdges S → S → Option S
  | [], _ => none
  | (a, b) :: E, y => if b = y then some a else inverseLookup E y

variable [Fintype S] [SampleableType S]

/-- A uniform draw from the points outside the list `excludedPoints`, or from all of `S` when
`excludedPoints` covers `S` (which the lazy permutation never needs: a full range is a full domain).
-/
noncomputable def uniformAvoiding (excludedPoints : List S) : ProbComp S :=
  if h : ∃ y : S, y ∉ excludedPoints then
    letI : Nonempty {y // y ∉ excludedPoints} := ⟨⟨h.choose, h.choose_spec⟩⟩
    letI : SampleableType {y // y ∉ excludedPoints} :=
      SampleableType.subtype S (· ∉ excludedPoints)
    Subtype.val <$> ($ᵗ {y // y ∉ excludedPoints})
  else $ᵗ S

/-- **The lazily sampled random permutation.** A recorded point is answered from the log; a
fresh forward query `π x` draws `π x` uniformly outside the current range and records `(x, π x)`;
a fresh inverse query `π⁻¹ y` draws `π⁻¹ y` uniformly outside the current domain and records
`(π⁻¹ y, y)`. -/
noncomputable def lazyRandomPermutation :
    QueryImpl (permutationOracleSpec S) (StateT (PermutationEdges S) ProbComp)
  | .forward x => StateT.mk fun E =>
      match forwardLookup E x with
      | some y => pure (y, E)
      | none => (fun y ↦ (y, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.snd)
  | .inverse y => StateT.mk fun E =>
      match inverseLookup E y with
      | some x => pure (x, E)
      | none => (fun x ↦ (x, (x, y) :: E)) <$> uniformAvoiding (E.map Prod.fst)

/-! ## A query cost bounded on every path of a computation -/

/-- **`oa` makes queries of total cost at most `Q` on every path**: whatever the oracles answer, the
costs of the queries `oa` makes add up to at most `Q`, a query `t` costing `cost t`. A worst-case
count, not an expected one. With `permutationCallCost` (below) it counts the calls of `π` and
`π⁻¹`, coins free. -/
def QueryCostAtMost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type} (oa : OracleComp spec α)
    (cost : ι → ℕ) (Q : ℕ) : Prop :=
  IsQueryBound oa Q (fun t b ↦ cost t ≤ b) (fun t b ↦ b - cost t)

/-! ## The oracles of the model and a game's run -/

section

open LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- **The oracles of the random-permutation model**: coins, `π` and `π⁻¹` on Keccak states, and
nothing else. Every party hashes with Keccak-256 over `π` (`keccak256With queryPermutation`). -/
abbrev RandomPermutationOracles := unifSpec + permutationOracleSpec KeccakState

def permutationCallCost : RandomPermutationOracles.Domain → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- A call `π x` of the permutation. Keccak-256 over `π`, `keccak256With queryPermutation`, makes
one per block of the padded message (`⌊n / 136⌋ + 1` for `n` bytes). -/
def queryPermutation (x : KeccakState) : OracleComp RandomPermutationOracles KeccakState :=
  liftM (RandomPermutationOracles.query (.inr (.forward x)))

noncomputable def lazyRandomPermutationOracles :
    QueryImpl RandomPermutationOracles (StateT (PermutationEdges KeccakState) ProbComp)
  | .inl n => liftM (unifSpec.query n : ProbComp (Fin (n + 1)))
  | .inr q => lazyRandomPermutation q

noncomputable def runWithRandomPermutation {α : Type}
    (game : OracleComp RandomPermutationOracles α) : ProbComp α :=
  (simulateQ lazyRandomPermutationOracles game).run' []

/-- A game mapped, then run, is the game run, then mapped. -/
theorem runWithRandomPermutation_map {α β : Type} (f : α → β)
    (oa : OracleComp RandomPermutationOracles α) :
    runWithRandomPermutation (f <$> oa) = f <$> runWithRandomPermutation oa := by
  simp only [runWithRandomPermutation, simulateQ_map, StateT.run'_eq, StateT.run_map,
    Functor.map_map]

abbrev OracleQueryLog := QueryLog RandomPermutationOracles

def loggedOracles :
    QueryImpl RandomPermutationOracles
      (StateT OracleQueryLog (OracleComp RandomPermutationOracles)) := fun t ↦ do
  let u ← liftM (RandomPermutationOracles.query t)
  modify (· ++ [⟨t, u⟩])
  pure u

/-- **Keccak-256 over `π` commutes with a simulation.** -/
theorem simulateQ_keccak256With {ι : Type} {spec : OracleSpec ι} {m : Type → Type} [Monad m]
    [LawfulMonad m] (impl : QueryImpl spec m)
    (π : LeanVM.Semantics.KeccakState → OracleComp spec LeanVM.Semantics.KeccakState)
    (d : List UInt8) :
    simulateQ impl (LeanVM.Protocol.KeccakHash.keccak256With π d) =
      LeanVM.Protocol.KeccakHash.keccak256With (fun x ↦ simulateQ impl (π x)) d :=
  LeanVM.Protocol.KeccakHash.keccak256With_natural (fun x ↦ simulateQ impl x)
    (fun _ ↦ simulateQ_pure ..) (fun _ _ ↦ simulateQ_bind ..) π d

end

end Common

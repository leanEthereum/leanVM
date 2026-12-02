module

public import Snark.Statement.Compiler.Transcript
public import Snark.Sponge.WithHashBridge
public import Snark.Rom.Bridge
import Snark.Prover.Refine
import Common.PiOnly
public import CompPoly.Fields.Binary.AdditiveNTT.NovelPolynomialBasis
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.LinearAlgebra.Lagrange
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad

@[expose] public section

/-!
# The statement's experiments are the experiments with the two calls

The statement's experiments are games in the model's oracles (coins, `π`, `π⁻¹`), the verifier and
the prover over `π` (`Common.queryPermutation`), run against the lazily sampled permutation; the
proofs' are the experiments in which Keccak-256 and Keccak-f[1600] are two calls answered by the
model (`keccakCallsOverRandomPermutation`), after the adversary's run with its permutation queries
recorded (`Rpm.runAdversaryThen`).

* `keccakCallsOverQueryPermutation`: the two calls answered over `π` in the model's oracles; the
  lazy permutation after it answers the two calls as the model does
  (`lazy_comp_keccakCallsOverQueryPermutation`), and a computation that commutes with simulation
  is so answered (leanVM's prover: `simulateQ_proveWithHash`). An argument's verifier and compiled script over `π`
  are the two-call ones so answered (`Snark.Argument.verifier_queryPermutation`,
  `Snark/Compiler/Bcs/Calls.lean`; `Snark.Argument.prover_queryPermutation`).
* `logged_run`: the adversary run with its queries recorded (`Common.loggedOracles`), then against
  the lazy permutation, is its run with its permutation queries recorded, the coins left out;
  hence an argument's knowledge-soundness experiment is the two-call one
  (`Snark.Argument.map_knowledgeExperiment`, `Snark/Compiler/Bcs/Rpm.lean`).
* `logged_run_forget`: the adversary run with its permutation queries recorded, the record
  forgotten, is its run against the lazy permutation.
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Snark

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common (RandomPermutationOracles OracleQueryLog PermutationEdges queryPermutation
  loggedOracles lazyRandomPermutationOracles runWithRandomPermutation)

/-! ## The two calls over `π` -/

/-- **The two calls answered over `π`** in the model's oracles: Keccak-256 the sponge over `π`,
Keccak-f[1600] `π`. -/
def keccakCallsOverQueryPermutation : QueryImpl KeccakCalls (OracleComp RandomPermutationOracles)
  | .inl x => keccak256With queryPermutation x
  | .inr s => queryPermutation s

/-- The lazy permutation after the two calls over `π` answers them as the model does. -/
theorem lazy_comp_keccakCallsOverQueryPermutation :
    lazyRandomPermutationOracles ∘ₛ keccakCallsOverQueryPermutation =
      keccakCallsOverRandomPermutation := by
  funext t
  rcases t with x | s
  · show simulateQ lazyRandomPermutationOracles (keccak256With queryPermutation x) =
      keccak256With lazyPermutationForward x
    rw [Common.simulateQ_keccak256With]
    congr 1
    funext s
    simp only [queryPermutation, simulateQ_spec_query]
    rfl
  · simp only [QueryImpl.apply_compose, keccakCallsOverQueryPermutation, queryPermutation,
      simulateQ_spec_query]
    rfl

/-- A computation over the two calls over `π`, run against the lazy permutation, is its run with the
model's answers. -/
theorem simulateQ_lazy_keccakCallsOverQueryPermutation {α : Type} (oa : OracleComp KeccakCalls α) :
    simulateQ lazyRandomPermutationOracles (simulateQ keccakCallsOverQueryPermutation oa) =
      simulateQ keccakCallsOverRandomPermutation oa := by
  rw [← QueryImpl.simulateQ_compose, lazy_comp_keccakCallsOverQueryPermutation]

section Commute

variable {r : Type → Type} [Monad r] [LawfulMonad r] (impl : QueryImpl KeccakCalls r)

end Commute

/-! ## The adversary's transcript -/

theorem permutationQueries_nil : permutationQueries [] = [] := rfl

theorem permutationQueries_append_coin (log : OracleQueryLog) (n : ℕ) (u : Fin (n + 1)) :
    permutationQueries (log ++ [⟨.inl n, u⟩]) = permutationQueries log := by
  simp [permutationQueries, List.filterMap_append]

theorem permutationQueries_append_query (log : OracleQueryLog)
    (q : Common.PermutationQuery KeccakState)
    (y : KeccakState) :
    permutationQueries (log ++ [⟨.inr q, y⟩]) = permutationQueries log ++ [(q, y)] := by
  simp [permutationQueries, List.filterMap_append]

/-- **The adversary run with its queries recorded, then against the lazy permutation**, is its run
with its permutation queries recorded: the coins are left out of the transcript. -/
theorem logged_run {α : Type} (A : OracleComp RandomPermutationOracles α) :
    ∀ (log₀ : OracleQueryLog) (E : PermutationEdges KeccakState),
      (fun p : (α × OracleQueryLog) × PermutationEdges KeccakState ↦
          (p.1.1, p.2, permutationQueries p.1.2)) <$>
        (simulateQ lazyRandomPermutationOracles ((simulateQ loggedOracles A).run log₀)).run E =
      (fun p : α × (PermutationEdges KeccakState × PermutationTranscript) ↦ (p.1, p.2.1, p.2.2)) <$>
        (simulateQ loggedRandomPermutationOracles A).run (E, permutationQueries log₀) := by
  induction A using OracleComp.inductionOn with
  | pure x => intro log₀ E; simp
  | query_bind t k ih =>
    intro log₀ E
    rcases t with n | q
    · simp [loggedOracles, loggedRandomPermutationOracles, lazyRandomPermutationOracles,
        permutationQueries_append_coin, ih]
    · simp [loggedOracles, loggedRandomPermutationOracles, lazyRandomPermutationOracles,
        permutationQueries_append_query, ih]

/-- **The adversary run with its permutation queries recorded, the record forgotten**, is its run
against the lazy permutation. -/
theorem logged_run_forget {α : Type} (A : OracleComp RandomPermutationOracles α) :
    ∀ (E : PermutationEdges KeccakState) (T : PermutationTranscript),
      (fun p : α × (PermutationEdges KeccakState × PermutationTranscript) ↦ (p.1, p.2.1)) <$>
        (simulateQ loggedRandomPermutationOracles A).run (E, T) =
      (simulateQ lazyRandomPermutationOracles A).run E := by
  induction A using OracleComp.inductionOn with
  | pure x => intro E T; simp
  | query_bind t k ih =>
    intro E T
    rcases t with n | q
    · simp [loggedRandomPermutationOracles, lazyRandomPermutationOracles, ih]
    · simp [loggedRandomPermutationOracles, lazyRandomPermutationOracles, ih]

end Snark

end

module

public import Snark.FiatShamir.ExperimentBridge
public import Zkvm.FiatShamir.WithHashBridge
public import Snark.FiatShamir.Compile.Rom.Bridge
import Zkvm.Prover.Refine
import Common.PiOnly
public import CompPoly.Fields.Binary.AdditiveNTT.NovelPolynomialBasis
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.LinearAlgebra.Lagrange
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad

/-!
# leanVM's prover over simulated oracles

`simulateQ_proveWithHash`: leanVM's honest prover, its calls simulated, is the prover over the
simulated calls.
-/

@[expose] public section

open OracleComp OracleSpec

open scoped ENNReal

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Compile.Rom

open Common (RandomPermutationOracles OracleQueryLog PermutationEdges queryPermutation
  loggedOracles lazyRandomPermutationOracles runWithRandomPermutation)

section Commute

variable {r : Type → Type} [Monad r] [LawfulMonad r] (impl : QueryImpl KeccakCalls r)

/-- The two-call prover commutes with simulation. -/
theorem simulateQ_proveWithHash (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog)
    (ρ fuel : ℕ) :
    simulateQ impl (Prover.proveWithHash callKeccak256 callKeccakF1600 prog input t ρ fuel) =
      Prover.proveWithHash (implH impl) (implF impl) prog input t ρ fuel := by
  simp only [Prover.proveWithHash]
  split
  · simp
  · split
    · exact Prover.simulateQ_seedRunScript impl _ _ _ _ _
    · simp

end Commute

end LeanVM

end

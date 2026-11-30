module

public import Snark.Prover.Refine
public import Snark.Statement.Prover.Run
public import Common.RoundByRound.Script
public import Snark.FiatShamir.Compile.Rom.Complete
public import Zkvm.Verifier.Cost
public import Zkvm.FiatShamir.WithHash

/-!
# leanVM's seeded script run over simulated oracles

`simulateQ_seedWith` and `simulateQ_seedRunScript`: leanVM's seeding and seeded script run, their
calls simulated, are the runs over the simulated calls.
-/

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

open LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Whir.Complete LeanVM.Protocol.KeccakHash

open LeanVM.Protocol.Verifier

open OracleComp OracleSpec

@[expose] public section

namespace Script

variable {β : Type}

end Script

section Commute

variable {r : Type → Type} [Monad r] [LawfulMonad r] (impl : QueryImpl KeccakCalls r)

/-- The seed commutes with simulation. -/
theorem simulateQ_seedWith (bytecode : List K) (publicInput : Digest256) :
    simulateQ impl (seedWithHash callKeccak256 callKeccakF1600 bytecode publicInput) =
      seedWithHash (implH impl) (implF impl) bytecode publicInput := by
  rw [← seedRun_leanVmSeed, ← seedRun_leanVmSeed, simulateQ_seedRun]

/-- **The seed, then the runner, commute with simulation.** -/
theorem simulateQ_seedRunScript (bytecode : List K) (publicInput : Digest256) (P :
    VerifierProgram Bool)
    {β : Type} (Hs : Script β) (fuel : ℕ) :
    simulateQ impl (do
        let seed ← seedWithHash callKeccak256 callKeccakF1600 bytecode publicInput
        runScriptWithHash callKeccak256 callKeccakF1600 P Hs seed fuel) = (do
      let seed ← seedWithHash (implH impl) (implF impl) bytecode publicInput
      runScriptWithHash (implH impl) (implF impl) P Hs seed fuel) := by
  rw [simulateQ_bind, simulateQ_seedWith]
  congr 1; funext seed
  exact simulateQ_runScript impl P Hs seed fuel

end Commute

end

end LeanVM.Prover

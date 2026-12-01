module

public import Zkvm.Statement.LeanVm
public import Executable.Statement.Prover.Prove

/-!
# The executable prover is a compiled script

The executable prover `LeanVM.Prover.prove` (`Executable/Statement/Prover/Prove.lean`) is the
argument's prover (`Snark.Argument.prover`) of its script `LeanVM.Prover.executableScript`
(`ProveRunsExecutableScript`), so `Completeness` (`LeanVm.lean`) covers it once the script is
honest. Only the theorems bundle (`Theorems.lean`) imports this file: the soundness statements do
not read the prover.
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Iop Snark
open LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

/-- **The prover `P` compiled by Fiat-Shamir**, over a permutation `π` in any monad `m`: the
argument's prover (`Snark.Argument.prover`), the sponge seeded from the statement, then `P`'s
script run against the verifier's program (`Prover.runScript`), which draws every challenge from
the sponge, commits every word by its Merkle root, opens rows with their paths and searches the
proof-of-work nonces, `fuel` per proof of work; `none` if a search finds none. -/
def runProver {m : Type → Type} [Monad m] (P : ProverScript) (π : KeccakState → m KeccakState)
    (program : LeanIsaProgram) (input : PublicInput) (execution : Execution program)
    (ρ fuel : ℕ) : m (Option Proof) :=
  leanVmArgument.prover π (P program input execution ρ) (program, input) fuel

/-- **The executable prover is a compiled script**: on a valid execution within the verifier's
size cap, at a rate exponent `1 ≤ ρ ≤ 4`, `LeanVM.Prover.prove` over any permutation in any monad
is `runProver` of its script `LeanVM.Prover.executableScript` (`Executable/Statement/Prover/Prove.lean`).
-/
def ProveRunsExecutableScript : Prop :=
  ∀ {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (program : LeanIsaProgram)
    (input : PublicInput) (execution : Execution program) (ρ fuel : ℕ),
    ValidExecution program input execution → execution.committedSize ≤ 2 ^ 30 → 1 ≤ ρ ∧ ρ ≤ 4 →
    Prover.prove π program input execution ρ fuel =
      runProver Prover.executableScript π program input execution ρ fuel

end LeanVM

end

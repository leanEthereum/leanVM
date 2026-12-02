import ZkvmTests.Statement.OldStatement
import Executable.Statement.ExecutableProver

/-!
# The executable prover's statement before it was the generic argument's

`ZkvmTests/Statement/OldStatement.lean` holds leanVM's end statements as they read before they were the generic Fiat-Shamir argument's (`Snark.Argument`); here is the executable prover's, verbatim, with an `Old` suffix, proved equivalent to its new form (`Executable/Statement/ExecutableProver.lean`).
-/

namespace ZkvmTests.Statement.OldStatement

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Iop Common

/-- **The executable prover is a compiled script**: on a valid execution within the verifier's
size cap, at a rate exponent `1 ≤ ρ ≤ 4`, `LeanVM.Prover.prove` over any permutation in any monad
is `runProver` of its script `LeanVM.Prover.executableScript` (`Executable/Statement/Prover/Prove.lean`).
-/
def ProveRunsExecutableScriptOld : Prop :=
  ∀ {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (program : LeanIsaProgram)
    (input : PublicInput) (execution : Execution program) (ρ fuel : ℕ),
    ValidExecution program input execution → execution.committedSize ≤ 2 ^ 30 → 1 ≤ ρ ∧ ρ ≤ 4 →
    Prover.prove π program input execution ρ fuel =
      runProverOld Prover.executableScript π program input execution ρ fuel

/-- **The executable prover's statement is unchanged.** -/
theorem proveRunsExecutableScript_iff :
    ProveRunsExecutableScriptOld ↔ ProveRunsExecutableScript :=
  Iff.rfl

/-- info: 'ZkvmTests.Statement.OldStatement.proveRunsExecutableScript_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms proveRunsExecutableScript_iff

end ZkvmTests.Statement.OldStatement

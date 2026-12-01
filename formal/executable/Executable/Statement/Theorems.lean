module

public import Executable.Statement.ExecutableProver
public import Executable.Statement.LeanVmGuestProver
public import Zkvm.Statement.Wire

/-!
# The theorems of `executable`

The executable prover's end statements, one field of `Theorems` each: its script is honest and it is that script compiled (`ExecutableProver.lean`), so leanVM's completeness (`leanVmCompleteness` of `Zkvm.Statement.Theorems`, `zkvm/Zkvm/Statement/Theorems.lean`) covers it; the guest's prover, run on a node's statement and witness, makes a proof the verifier accepts (`LeanVmGuestProver.lean`); and its proofs survive the wire encoding (`LeanVM.Wire.WireDecodable`, `zkvm/Zkvm/Statement/Wire.lean`), so they decode from their encoding. `executable/Executable.lean` proves `Theorems` (`Executable.theorems_hold`) from leanVM's and the guest's end theorems (`Zkvm.theorems_hold`, `Guest.theorems_hold`) and the executable prover's proofs, with Lean's three axioms.
-/

@[expose] public section

namespace Executable.Statement

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash Iop in
/-- **The end theorems of the executable prover.** -/
structure Theorems : Prop where
  /-- The executable prover's script, `LeanVM.Prover.executableScript`, is honest
  (`zkvm/Zkvm/Statement/LeanVm.lean`). -/
  executableProverHonest : LeanVM.IsHonest LeanVM.Prover.executableScript
  /-- The executable prover, `LeanVM.Prover.prove`, is its script compiled
  (`ExecutableProver.lean`). -/
  proveRunsExecutableScript : LeanVM.ProveRunsExecutableScript
  /-- The guest's prover (`LeanVM.Guest.guestProve`), run on the statement and the witness of a
  node `guestExecutionComplete` covers, unless a child's proof exhibits a Keccak-256 collision,
  makes a proof the verifier rejects, or none, with probability at most `2^-256` in the
  random-permutation model: from `guestExecutionComplete`, `leanVmCompleteness`,
  `executableProverHonest` and `proveRunsExecutableScript` (`GuestProverComplete`). -/
  guestProverComplete : LeanVM.Guest.Completeness.GuestProverComplete
  /-- **The executable prover's proofs survive the wire encoding**: a proof `LeanVM.Prover.prove`
  makes over a permutation `F`, in `Id`, is `WireDecodable` with the hash it was proved with,
  Keccak-256 over `F`, so it decodes from its encoding (`LeanVM.Wire.roundTrip`). -/
  proveWireDecodable :
    ∀ (F : KeccakState → KeccakState) (program : LeanIsaProgram) (input : PublicInput)
      (execution : Execution program) (ρ fuel : ℕ) (proof : Proof),
      LeanVM.Prover.prove (m := Id) F program input execution ρ fuel = some proof →
      LeanVM.Wire.WireDecodable (keccak256With (m := Id) F) proof

end Executable.Statement

end

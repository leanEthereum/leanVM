module

public import Executable.Statement.ExecutableProver
public import Executable.Statement.AdaptiveCompleteness
public import Executable.Statement.LeanVmGuestProver
public import Executable.Statement.ExecutableVerifier
public import Zkvm.Statement.Wire

/-!
# The theorems of `executable`

The executable prover's end statements, one field of `Theorems` each: its script is honest and it is that script compiled (`ExecutableProver.lean`), so leanVM's completeness (`leanVmCompleteness` of `Zkvm.Statement.Theorems`, `zkvm/Zkvm/Statement/Theorems.lean`) covers it; leanVM is complete for it on a statement, execution and rate an adversary querying `π` and `π⁻¹` chooses (`AdaptiveCompleteness.lean`); the guest's prover, run on a node's statement and witness an adversary chooses, makes a proof the verifier accepts (`LeanVmGuestProver.lean`); its proofs survive the wire encoding (`LeanVM.Wire.WireDecodable`, `zkvm/Zkvm/Statement/Wire.lean`), so they decode from their encoding; and the deployed verifier on a proof's files (`LeanVM.verifyWire`, `ExecutableVerifier.lean`) accepts only what leanVM's verifier accepts on the program, public input and proof the files decode to. `executable/Executable.lean` proves `Theorems` (`Executable.theorems_hold`) from leanVM's and the guest's end theorems (`Zkvm.theorems_hold`, `Guest.theorems_hold`) and the executable prover's proofs, with Lean's three axioms.
-/

@[expose] public section

namespace Executable.Statement

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash Iop Common in
/-- **The end theorems of the executable prover.** -/
structure Theorems : Prop where
  /-- The executable prover's script, `LeanVM.Prover.executableScript`, is honest
  (`zkvm/Zkvm/Statement/LeanVm.lean`). -/
  executableProverHonest : LeanVM.IsHonest LeanVM.Prover.executableScript
  /-- The executable prover, `LeanVM.Prover.prove`, is its script compiled
  (`ExecutableProver.lean`). -/
  proveRunsExecutableScript : LeanVM.ProveRunsExecutableScript
  /-- leanVM is complete for its honest prover, `LeanVM.Prover.prove`, on a statement, execution and
  rate an adversary querying `π` and `π⁻¹` chooses (`AdaptiveCompleteness.lean`). -/
  leanVmAdaptiveCompleteness : LeanVM.AdaptiveCompleteness
  /-- The guest's prover (`LeanVM.Guest.guestProve`), run on a node's statement and witness and a
  rate that an adversary of at most `Q` queries chooses, makes a proof the verifier rejects, or
  none, on a choice in scope (a node `guestExecutionComplete` covers, no Keccak-256 collision in a
  child's openings), with probability at most `completenessBound Q` in the random-permutation
  model: from `guestExecutionComplete` and `leanVmAdaptiveCompleteness` (`GuestProverComplete`). -/
  guestProverComplete : LeanVM.Guest.Completeness.GuestProverComplete
  /-- **The executable prover's proofs survive the wire encoding**: a proof `LeanVM.Prover.prove`
  makes over a permutation `F`, in `Id`, is `WireDecodable` with the hash it was proved with,
  Keccak-256 over `F`, so it decodes from its encoding (`LeanVM.Wire.roundTrip`). -/
  proveWireDecodable :
    ∀ (F : KeccakState → KeccakState) (program : LeanIsaProgram) (input : PublicInput)
      (execution : Execution program) (ρ fuel : ℕ) (proof : Proof),
      LeanVM.Prover.prove (m := Id) F program input execution ρ fuel = some proof →
      LeanVM.Wire.WireDecodable (keccak256With (m := Id) F) proof
  /-- **The deployed verifier on a proof's files is leanVM's verifier**: when `LeanVM.verifyWire`
  (`ExecutableVerifier.lean`) accepts a bytecode file, a public input file and a proof's wire
  encoding, they decode to a program, a public input and a proof (`LeanVM.decodeBytecode`,
  `LeanVM.decodeInput`, `Proof.fromBytes` over Keccak-f[1600]), and leanVM's verifier over
  Keccak-f[1600], the argument's (`LeanVM.leanVmArgument`, `zkvm/Zkvm/Statement/LeanVm.lean`),
  accepts that proof of that program on that public input. -/
  verifyWire_sound :
    ∀ bytecode publicInput proofBytes : List UInt8,
      LeanVM.verifyWire bytecode publicInput proofBytes = true →
      ∃ (program : LeanIsaProgram) (input : PublicInput) (proof : Proof),
        LeanVM.decodeBytecode bytecode = some program ∧
        LeanVM.decodeInput publicInput = some input ∧
        Id.run (Proof.fromBytes (m := Id) keccakF1600 proofBytes) = some proof ∧
        Id.run (LeanVM.leanVmArgument.verifier (m := Id) keccakF1600 (program, input) proof) = true

end Executable.Statement

end

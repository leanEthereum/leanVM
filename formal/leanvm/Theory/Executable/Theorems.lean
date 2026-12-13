module

public import Theory.Executable.Prover
public import Theory.Executable.AdaptiveCompleteness
public import Spec.Executable.Verifier

/-!
# The theorems of `executable`

The executable prover's end statements, one field of `Theorems` each: its script is honest and it is that script compiled (`Prover.lean`), so leanVM's completeness (`leanVmCompleteness` of `Zkvm.Statement.Theorems`, `leanvm/Security/LeanVm.lean`) covers it; leanVM is complete for it on a statement, execution and rate an adversary querying `π` and `π⁻¹` chooses (`AdaptiveCompleteness.lean`); and the deployed verifier on a proof's files (`LeanVM.verifyFiles`, `Spec/Executable/Verifier.lean`) accepts only what leanVM's verifier accepts on the program and public input the files decode to and the proof's bytes. `leanvm/Proofs/executable/Executable.lean` proves `Theorems` (`Executable.theorems_hold`) from leanVM's end theorems (`Zkvm.theorems_hold`) and the executable prover's proofs, with Lean's three axioms.
-/

@[expose] public section

namespace Executable.Statement

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash Iop Common in
/-- **The end theorems of the executable prover.** -/
structure Theorems : Prop where
  /-- The executable prover's script, `LeanVM.Prover.executableScript`, is honest
  (`leanvm/Security/LeanVm.lean`). -/
  executableProverHonest : LeanVM.IsHonest LeanVM.Prover.executableScript
  /-- The executable prover, `LeanVM.Prover.prove`, is its script compiled
  (`Prover.lean`). -/
  proveRunsExecutableScript : LeanVM.ProveRunsExecutableScript
  /-- leanVM is complete for its honest prover, `LeanVM.Prover.prove`, on a statement, execution and
  rate an adversary querying `π` and `π⁻¹` chooses (`AdaptiveCompleteness.lean`). -/
  leanVmAdaptiveCompleteness : LeanVM.AdaptiveCompleteness
  /-- **The deployed verifier on a proof's files is leanVM's verifier**: when `LeanVM.verifyFiles`
  (`Spec/Executable/Verifier.lean`) accepts a bytecode file, a public input file and a proof's
  bytes, the files decode to a program and a public input (`LeanVM.decodeBytecode`,
  `LeanVM.decodeInput`), and leanVM's verifier over Keccak-f[1600], the argument's
  (`LeanVM.leanVmArgument`, `leanvm/Spec/Zkvm/LeanVm.lean`), accepts the proof of that program on
  that public input. -/
  verifyFiles_sound :
    ∀ bytecode publicInput proof : List UInt8,
      LeanVM.verifyFiles bytecode publicInput proof = true →
      ∃ (program : LeanIsaProgram) (input : PublicInput),
        LeanVM.decodeBytecode bytecode = some program ∧
        LeanVM.decodeInput publicInput = some input ∧
        Id.run (LeanVM.leanVmArgument.verifier (m := Id) keccakF1600 (program, input) proof) = true

end Executable.Statement

end

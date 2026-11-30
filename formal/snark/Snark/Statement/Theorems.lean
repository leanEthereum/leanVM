module

public import Snark.Statement.LeanVm
public import Snark.Statement.CostMachine
public import Snark.Statement.Compiler.Snark

/-!
# The theorems of `snark`

leanVM's end statements, one field of `Theorems` each, defined in `LeanVm.lean`, for the extractor
a cost-machine program computes (`CostMachine.lean`); the polynomial IOP compiler's, generic over
the polynomial commitment scheme (`Compiler/Iop.lean`, `Compiler/PolyCommitment.lean`); and the
Fiat-Shamir SNARK's, generic over the polynomial IOP and the scheme (`Compiler/Snark.lean`), of
which leanVM's are an instance. `snark/Snark.lean` proves `Theorems` for the compiled extractor
(`Snark.theorems_hold`) with Lean's three axioms. `statement.tex` states each in mathematics, with
what it does not give.
-/

@[expose] public section

namespace Snark.Statement

/-- **The end theorems of leanVM**, for the extractor program, a cost-machine program
(`CostMachine.lean`), named at every use, and of the polynomial IOP compiler and the Fiat-Shamir
SNARK leanVM is an instance of. -/
structure Theorems (leanVmKnowledgeExtractor : LeanVM.Cost.MachineProgram) : Prop where
  /-- leanVM is knowledge sound for the extractor the program computes (`LeanVm.lean`). -/
  leanVmKnowledgeSoundness : LeanVM.KnowledgeSoundness
      (LeanVM.extractorComputedBy leanVmKnowledgeExtractor)
  /-- leanVM is complete for every honest prover: Fiat-Shamir compilation keeps perfect
  interactive completeness (`LeanVm.lean`). -/
  leanVmCompleteness : LeanVM.Completeness
  /-- The executable prover's script, `LeanVM.Prover.executableScript`, is honest (`LeanVm.lean`). -/
  executableProverHonest : LeanVM.IsHonest LeanVM.Prover.executableScript
  /-- The executable prover, `LeanVM.Prover.prove`, is its script compiled (`LeanVm.lean`). -/
  proveRunsExecutableScript : LeanVM.ProveRunsExecutableScript
  /-- A polynomial IOP on one stack, knowledge sound as a reduction, compiles with any sound
  polynomial commitment scheme to a verifier knowledge sound from the root (`Compiler/Iop.lean`). -/
  compiledKnowledgeSound : LeanVM.Protocol.Compiler.CompiledKnowledgeSound
  /-- A complete reduction compiles with any complete polynomial commitment scheme to a complete
  verifier (`Compiler/Iop.lean`). -/
  compiledComplete : LeanVM.Protocol.Compiler.CompiledComplete
  /-- The Fiat-Shamir SNARK of a polynomial IOP and a polynomial commitment scheme is knowledge
  sound in the random-permutation model, for a straight-line extractor that reads the adversary's
  transcript (`Compiler/Snark.lean`). -/
  genericKnowledgeSound : LeanVM.Protocol.Compiler.GenericKnowledgeSound
  /-- Fiat-Shamir compilation keeps perfect interactive completeness (`Compiler/Snark.lean`). -/
  genericComplete : LeanVM.Protocol.Compiler.GenericComplete

end Snark.Statement

end

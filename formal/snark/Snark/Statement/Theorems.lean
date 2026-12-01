module

public import Snark.Statement.Compiler.Snark
public import Snark.Statement.Compiler.Whir
public import Snark.Statement.Compiler.CompiledIop
public import Snark.Statement.Compiler.Bcs
public import Snark.Statement.Compiler.SnarkIop
public import Snark.Statement.Compiler.BcsBatch

/-!
# The theorems of `snark`

The polynomial IOP compiler's end statements, one field of `Theorems` each, generic over the polynomial commitment scheme (`Compiler/Iop.lean`, `Iop.Statement.Interface.PolyCommitment`), in WHIR's round-by-round terms (`Compiler/Whir.lean`, `Compiler/CompiledIop.lean`); the BCS transformation of an IOP (`Compiler/Bcs.lean`); the SNARK of a polynomial IOP as such an IOP (`Compiler/SnarkIop.lean`); and the batch knowledge soundness of both arguments (`Compiler/BcsBatch.lean`). They are the compiled IOP and the BCS argument of the theorem chain (`formal/README.md`); leanVM's end theorems are an instance. `snark/Snark.lean` proves `Theorems` (`Snark.theorems_hold`) with Lean's three axioms.
-/

@[expose] public section

namespace Snark.Statement

/-- **The end theorems of the generic SNARK**: the polynomial IOP compiler, the BCS
transformation and the SNARK of a polynomial IOP and a polynomial commitment scheme. -/
structure Theorems : Prop where
  /-- A complete reduction compiles with any complete polynomial commitment scheme to a complete
  verifier (`Compiler/Iop.lean`). -/
  compiledComplete : Snark.CompiledComplete
  /-- WHIR's compiler theorem (Theorem 7.5) in its round-by-round terms: a reduction knowledge
  sound as a polynomial IOP compiles with any scheme in WHIR's sense (its opening round-by-round
  sound, its words list decoded) to a verifier round-by-round knowledge sound for WHIR's
  extractor (`Compiler/Whir.lean`). -/
  whirCompiledKnowledgeSound : Snark.WhirCompiledKnowledgeSound
  /-- On a run where the scheme's extractor finds a candidate consistent with the out-of-domain
  claim, of which there is at most one, it returns WHIR's extractor's stack
  (`Compiler/Whir.lean`). -/
  extractorsAgree : Snark.ExtractorsAgree
  /-- WHIR's compiler returning an IOP (Theorem 7.5): a linear Σ-IOP sound as a claim reduction
  compiles with any scheme in WHIR's sense to an IOP round-by-round knowledge sound for WHIR's
  extractor (`Compiler/CompiledIop.lean`). -/
  compiledIopKnowledgeSound : Snark.CompiledIopKnowledgeSound
  /-- A complete linear Σ-IOP compiles with any complete scheme to a complete IOP
  (`Compiler/CompiledIop.lean`). -/
  compiledIopComplete : Snark.CompiledIopComplete
  /-- The BCS transformation of a round-by-round knowledge-sound IOP with a final cut is knowledge
  sound in the random-permutation model for the paper's straight-line extractor
  (`Compiler/Bcs.lean`). -/
  bcsKnowledgeSound : Snark.BcsKnowledgeSound
  /-- Knowledge soundness of the BCS transformation transfers, with the same bound, to any
  extractor of a cut that agrees with the paper's on good runs (`Compiler/Bcs.lean`). -/
  extractorTransfer : Snark.ExtractorTransfer
  /-- The BCS transformation keeps completeness: every script that always wins, compiled, is
  rejected with probability at most `fsCompletenessError` (`Compiler/Bcs.lean`). -/
  bcsComplete : Snark.BcsComplete
  /-- The SNARK of a polynomial IOP (announcement, then the compiled IOP) is round-by-round
  knowledge sound with WHIR's extractor after a challenge-free announcement
  (`Compiler/SnarkIop.lean`). -/
  snarkIopKnowledgeSound : Snark.SnarkIopKnowledgeSound
  /-- The scheme's extractor agrees with WHIR's on the SNARK's good runs
  (`Compiler/SnarkIop.lean`). -/
  snarkIopAgrees : Snark.SnarkIopAgrees
  /-- The SNARK's argument is knowledge sound for an extractor of its cut that returns a witness
  where the scheme's extractor does, at `fsKnowledgeError ε δ n` (`Compiler/SnarkIop.lean`). -/
  snarkArgumentKnowledgeSound : Snark.SnarkArgumentKnowledgeSound
  /-- The BCS transformation is batch knowledge sound for the paper's extractor, at the single
  proof's bound at the permutation calls of the adversary and its verifications
  (`Compiler/BcsBatch.lean`). -/
  bcsBatchKnowledgeSound : Snark.BcsBatchKnowledgeSound
  /-- The SNARK's argument is batch knowledge sound for an extractor of its cut that returns a
  witness where the scheme's extractor does, at the single proof's bound at the permutation calls of
  the adversary and its verifications (`Compiler/BcsBatch.lean`). -/
  snarkArgumentBatchKnowledgeSound : Snark.SnarkArgumentBatchKnowledgeSound

end Snark.Statement

end

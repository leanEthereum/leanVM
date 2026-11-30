module

public import Snark.Statement.Compiler.Snark
public import Snark.Statement.Compiler.Paper

/-!
# The theorems of `snark`

The polynomial IOP compiler's end statements, one field of `Theorems` each, generic over the
polynomial commitment scheme (`Compiler/Iop.lean`, `Iop.Statement.Interface.PolyCommitment`), also in WHIR's
round-by-round terms (`Compiler/Paper.lean`); and the Fiat-Shamir SNARK's, generic over the
polynomial IOP and the scheme (`Compiler/Snark.lean`). leanVM's end theorems are an instance.
`snark/Snark.lean` proves `Theorems`
(`Snark.theorems_hold`) with Lean's three axioms.
-/

@[expose] public section

namespace Snark.Statement

/-- **The end theorems of the generic SNARK**: the polynomial IOP compiler and the Fiat-Shamir
SNARK of a polynomial IOP and a polynomial commitment scheme. -/
structure Theorems : Prop where
  /-- A polynomial IOP on one stack, knowledge sound as a reduction, compiles with any sound
  polynomial commitment scheme to a verifier knowledge sound from the root (`Compiler/Iop.lean`). -/
  compiledKnowledgeSound : LeanVM.Protocol.Compiler.CompiledKnowledgeSound
  /-- A complete reduction compiles with any complete polynomial commitment scheme to a complete
  verifier (`Compiler/Iop.lean`). -/
  compiledComplete : LeanVM.Protocol.Compiler.CompiledComplete
  /-- WHIR's compiler theorem (Theorem 7.5) in its round-by-round terms: a reduction knowledge
  sound as a polynomial IOP compiles with any scheme in WHIR's sense (its opening round-by-round
  sound, its words list decoded) to a verifier round-by-round knowledge sound for WHIR's
  extractor (`Compiler/Paper.lean`). -/
  paperCompiledKnowledgeSound : LeanVM.Protocol.Compiler.PaperCompiledKnowledgeSound
  /-- On a run where the scheme's extractor finds a candidate consistent with the out-of-domain
  claim, of which there is at most one, it returns WHIR's extractor's stack
  (`Compiler/Paper.lean`). -/
  extractorsAgree : LeanVM.Protocol.Compiler.ExtractorsAgree
  /-- The Fiat-Shamir SNARK of a polynomial IOP and a polynomial commitment scheme is knowledge
  sound in the random-permutation model, for a straight-line extractor that reads the adversary's
  transcript (`Compiler/Snark.lean`). -/
  genericKnowledgeSound : LeanVM.Protocol.Compiler.GenericKnowledgeSound
  /-- Fiat-Shamir compilation keeps perfect interactive completeness (`Compiler/Snark.lean`). -/
  genericComplete : LeanVM.Protocol.Compiler.GenericComplete

end Snark.Statement

end

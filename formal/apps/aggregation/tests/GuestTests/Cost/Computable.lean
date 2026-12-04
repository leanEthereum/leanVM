import Zkvm.Cost.End.ExtractorFacts
import Guest.Cost.End.DecoderFacts

/-!
# Tests: the two programs are computable

Lean compiles the statement's extractor and decoder programs: a definition reading either fails
to compile otherwise.
-/

namespace CostTests.Ram.Computable

def extractorLength : ℕ := LeanVM.CostMachine.knowledgeExtractorProgram.length

def decoderLength : ℕ := LeanVM.CostMachine.guestWitnessDecoderProgram.length

end CostTests.Ram.Computable

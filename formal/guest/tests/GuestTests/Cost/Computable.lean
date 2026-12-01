import LeanVM.Ram.End.ExtractorFacts
import LeanVM.Ram.End.DecoderFacts

/-!
# Tests: the two programs are computable

Lean compiles the statement's extractor and decoder programs: a definition reading either fails
to compile otherwise.
-/

namespace LeanVMTests.Ram.Computable

def extractorLength : ℕ := LeanVM.CostMachine.knowledgeExtractorProgram.length

def decoderLength : ℕ := LeanVM.CostMachine.guestWitnessDecoderProgram.length

end LeanVMTests.Ram.Computable

import LeanVM.Cost.Efficient
import LeanVM.Cost.KnowledgeExtractor

/-!
# Tests: the entry of the extractor's program, and a program's size by evaluation

* the entry body (`entryBody`) destructures its input, calls its function on the four fields and
  unwraps the optional output, at `14` more than the call (`13` on `none`), here with a stand-in
  callee;
* a program built from a compiled function's bodies (`invItohTsujii.c100`, the inverse in `K`, the
  extractor's) and the entry: its size bounded by evaluating its bodies' sizes (`size_ofList_le`,
  decided by the kernel);
* the extractor's program (`compiledKnowledgeExtractor`): `513` bodies, the entry's and the compiled
  agreement-set extractor's, the largest index `542`, its size `25233` (`Cost/AS/ProgramSize.lean`
  proves it, by evaluating the program itself);
* the axioms of `extractorOf_knowledgeExtractorProgram`, `extractorComputedBy knowledgeExtractorProgram =
  transcriptExtractor`.
-/

namespace LeanVMTests.Cost

open LeanVM.Cost LeanVM.Cost.Extractor

/-- A stand-in callee: `some` of its first argument. -/
def standIn : Term := .constructor 1 [.position 0]

/-- The entry calling the stand-in. -/
def entryProgram : MachineProgram := MachineProgram.ofList [(0, entryBody 1), (1, standIn)]

#guard (runMachineProgram entryProgram 20 (.constructor 0 [.nat 5, .nat 6, .nat 7, .nat 8])).map
    (·.1) == some (.nat 5)
-- the stand-in's body costs `3` (a variable, a constructor of one field), the entry `14` more
#guard (runMachineProgram entryProgram 20 (.constructor 0 [.nat 5, .nat 6, .nat 7, .nat 8])).map
    (·.2) == some 17
#guard outputWithin entryProgram 100 17 (.constructor 0 [.nat 5, .nat 6, .nat 7, .nat 8]) == some
    (.nat 5)
#guard outputWithin entryProgram 100 16 (.constructor 0 [.nat 5, .nat 6, .nat 7, .nat 8]) == none
-- a program above the size bound outputs nothing
#guard outputWithin entryProgram 1 17 (.constructor 0 [.nat 5, .nat 6, .nat 7, .nat 8]) == none

/-- The bodies of the inverse in `K`, and the entry calling it. -/
def invProgramBodies : List (ℕ × Term) :=
  (0, entryBody 1) :: LeanVM.Cost.Auto.BF64.invItohTsujii.c100.costDeps

theorem invProgram_size : (MachineProgram.ofList invProgramBodies).size ≤ 2 ^ 10 :=
  (size_ofList_le invProgramBodies).trans (by decide +kernel)

/-- info: 'LeanVMTests.Cost.invProgram_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms invProgram_size

/-! ## The extractor's program -/

#guard LeanVM.Cost.AS.asProgramBodies.length == 513
#guard (LeanVM.Cost.AS.asProgramBodies.map (·.1)).foldr max 0 == 542
#guard compiledKnowledgeExtractor.size == 25233
#guard (LeanVM.Cost.AS.asProgramBodies.map fun p ↦ p.2.size).sum == 25173

/-- info: 'LeanVM.Machine.extractorOf_knowledgeExtractorProgram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanVM.Machine.extractorOf_knowledgeExtractorProgram

end LeanVMTests.Cost

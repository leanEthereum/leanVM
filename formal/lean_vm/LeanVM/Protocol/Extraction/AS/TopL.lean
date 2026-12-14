module

public import LeanVM.Protocol.Extraction.AS.FinishL
public import LeanVM.Protocol.EndToEnd.Sound.ReplayUpTo

/-!
# The extractor on the transcript's indices, with lifted rounds

`extractML prog input qs π`: `extractAS` (`AgreementExtractor.lean`) on the transcript's
permutation queries `qs`: the extractor's replay (`extractorReplay`) on the transcript's Keccak-256 evaluations and its `F` answers (`RpmVcv.fwdF0`, the forward queries the simulator answers by querying `F`), the body's trace, and the
finish over arrays decoding by interpolation, compiled (`finishCL`). By the finish's forms
(`finishCL_eq`, `finishAL_eq`, `finishWL_eq`) it is the finish over the decoder (`finishD`) with
the words through the transcript's preimage index (`extractML_eq`).
-/

namespace LeanVM.Extraction.AS

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Params
open LeanVM.Extraction.Fast Common

@[expose] public section

/-- **The extractor with lifted rounds on the transcript's indices**, compiled finish. -/
def extractML (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (π : Proof) :
    Option (Execution prog) :=
  (extractorReplay (bytecodeWords prog) (publicInputDigest input) π
    (lookupEvaluation (keccakEvaluationsOfTranscript qs)) (RpmVcv.fwdF0 qs)).bind fun u ↦
  (decBody u.sizes.1 u.sizes.2 u.body).bind fun tr ↦
  finishCL prog input qs u.knownRounds u.sizes.1 u.sizes.2 tr u.roots

/-- **The extractor on the transcript's indices is the one over the decoder**, decoding by
interpolation, the words through the transcript's preimage index. -/
theorem extractML_eq (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (π : Proof) :
    extractML prog input qs π =
      (extractorReplay (bytecodeWords prog) (publicInputDigest input) π
        (lookupEvaluation (keccakEvaluationsOfTranscript qs)) (RpmVcv.fwdF0 qs)).bind fun u ↦
      (decBody u.sizes.1 u.sizes.2 u.body).bind fun tr ↦
      finishD interpDecoder prog input (wordM qs) u.knownRounds u.sizes.1 u.sizes.2 tr
        u.roots := by
  unfold extractML
  simp only [finishCL_eq, finishAL_eq, finishWL_eq]

/-- **Wherever the agreement-set extractor on the transcript returns an execution, the extractor on
its indices returns it**: the same replay, the words the preimage index's (`leavesOf_eq`). -/
theorem extractML_of_AS {prog : LeanIsaProgram} {input : PublicInput} {T : OracleQueryLog}
    {π : Proof} {t : Execution prog}
    (h : let paths := keccakEvaluationsOfTranscript (permutationQueriesVcv T)
      extractAS interpDecoder prog input (lookupEvaluation paths) (paths.map (·.1))
        (RpmVcv.fwdF0 (permutationQueriesVcv T)) π = some t) :
    extractML prog input (permutationQueriesVcv T) π = some t := by
  have hw : (fun root h w ↦ Extraction.committedWordC
      (lookupEvaluation (keccakEvaluationsOfTranscript (permutationQueriesVcv T)))
      ((keccakEvaluationsOfTranscript (permutationQueriesVcv T)).map (·.1)) root h w) =
      wordM (permutationQueriesVcv T) := by
    funext root h w
    unfold wordM Extraction.committedWordC
    simp only [leavesOf_eq]
  rw [extractML_eq, ← hw]
  exact h

end

end LeanVM.Extraction.AS

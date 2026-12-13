module

public import Zkvm.Extraction.AgreementSet.FinishL
public import Zkvm.EndToEnd.Sound.ReplayUpTo
import Snark.Sponge.KeccakHash

/-!
# The extractor on the transcript's indices, with lifted rounds

`extractML prog input qs π`: `extractAS` (`AgreementExtractor.lean`) on the transcript's
permutation queries `qs`: the permutation answered by the transcript's `F` answers (`RpmVcv.fwdF0`,
the forward queries the simulator answers by querying `F`), the bytecode's digest computed through
the index of first forward answers (`fwdIndex`), the cut verifier's replay up to the stuck point and the rest of the proof read without the sponge (`replayUpToS`), the body's trace, and the
finish over arrays with one-error decoding, compiled (`finishCL`). By the finish's forms
(`finishCL_eq`, `finishAL_eq`, `finishWL_eq`) it is the finish over the decoder (`finishD`) with
the words through the transcript's preimage index (`extractML_eq`).
-/

namespace LeanVM.Extraction.AgreementSet

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier Common.KeccakHash Snark.KeccakHash Pcs.Whir.Sound
open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound LeanVM.Protocol.Whir.Params
open LeanVM.Extraction.Fast Common Common.Transcript Snark Snark.Extraction
open Iop (Proof)
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)

@[expose] public section

/-- **The extractor with lifted rounds on the transcript's indices**, compiled finish. -/
def extractML (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (π : Proof) :
    Option (Execution prog) :=
  let F := RpmVcv.fwdF0 qs
  (seedWithHash (KeccakHash.keccak256With (fwdF (fwdIndex qs))) F (bytecodeWords prog)
    (publicInputDigest input)).bind fun seed ↦
  (replayUpToS F (bytecodeWords prog) (startState π seed)).bind fun u ↦
  (decBody u.sizes.1 u.sizes.2 u.body).bind fun tr ↦
  finishCL prog input qs u.knownRounds u.sizes.1 u.sizes.2 tr u.roots

/-- **The extractor on the transcript's indices is the one over the decoder**, one-error
decoding, the words through the transcript's preimage index. -/
theorem extractML_eq (prog : LeanIsaProgram) (input : PublicInput)
    (qs : List (PermutationQuery KeccakState × KeccakState)) (π : Proof) :
    extractML prog input qs π =
      let F := RpmVcv.fwdF0 qs
      (seedWithHash (KeccakHash.keccak256With (fwdF (fwdIndex qs))) F (bytecodeWords prog)
        (publicInputDigest input)).bind fun seed ↦
      (replayUpToS F (bytecodeWords prog) (startState π seed)).bind fun u ↦
      (decBody u.sizes.1 u.sizes.2 u.body).bind fun tr ↦
      finishD newtonNearDecoder prog input (wordM qs) u.knownRounds u.sizes.1 u.sizes.2 tr
        u.roots := by
  unfold extractML
  simp only [finishCL_eq, finishAL_eq, finishWL_eq]

/-- **Wherever the agreement-set extractor on the transcript returns an execution, the extractor on
its indices returns it**: the bytecode's digest through the first forward answers
(`keccak256_of_lookupEvaluation`, `fwdF_fwdIndex`), the words the preimage index's
(`leavesOf_eq`). -/
theorem extractML_of_AS {prog : LeanIsaProgram} {input : PublicInput} {T : OracleQueryLog}
    {π : Proof} {t : Execution prog}
    (h : let paths := keccakEvaluationsOfTranscript (permutationQueriesVcv T)
      extractAS newtonNearDecoder prog input (lookupEvaluation paths) (paths.map (·.1))
        (RpmVcv.fwdF0 (permutationQueriesVcv T)) π = some t) :
    extractML prog input (permutationQueriesVcv T) π = some t := by
  simp only at h
  unfold extractAS extractorReplay rootWords at h
  simp only [Option.bind_assoc] at h
  obtain ⟨seed, hseed, h⟩ := Option.bind_eq_some_iff.mp h
  rw [seedRun_leanVmSeed] at hseed
  unfold seedWithHash fiatShamirIvWithHash at hseed
  obtain ⟨iv, hiv, hseed⟩ := Option.bind_eq_some_iff.mp hseed
  rw [extractML_eq]
  simp only
  rw [fwdF_fwdIndex]
  have hiv' := keccak256_of_lookupEvaluation hiv
  simp only [seedWithHash, fiatShamirIvWithHash, bind, Option.bind, hiv'] at hseed ⊢
  simp only [hseed]
  have hw : (fun root h w ↦ Extraction.committedWordC
      (lookupEvaluation (keccakEvaluationsOfTranscript (permutationQueriesVcv T)))
      ((keccakEvaluationsOfTranscript (permutationQueriesVcv T)).map (·.1)) root h w) =
      wordM (permutationQueriesVcv T) := by
    funext root h w
    unfold wordM Extraction.committedWordC
    simp only [leavesOf_eq]
  rw [← hw]
  exact h

end

end LeanVM.Extraction.AgreementSet

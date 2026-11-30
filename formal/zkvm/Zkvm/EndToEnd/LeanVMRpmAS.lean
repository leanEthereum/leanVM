/-
  Zkvm.EndToEnd.LeanVMRpmAS

  The agreement-set extractor of the random-permutation model, over any near-tuple decoder, on
  the adversary's transcript.
-/

module

public import Zkvm.EndToEnd.LeanVMSoundAS
public import Snark.FiatShamir.Rpm.ExtractF
import Common.Linear
public import CompPoly.Fields.Binary.AdditiveNTT.NovelPolynomialBasis
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

@[expose] public section

/-!
# leanVM in the random-permutation model, for the agreement-set extractor

`transcriptExtractorAS D`: the agreement-set extractor (`Sound.extractAS`, over the near-tuple
decoder `D`) on the Keccak-256 evaluations of the adversary's transcript and the answers of its
first forward queries (`Rpm.firstForward`). It satisfies the end statement `KnowledgeSoundness`
as an instance of the generic Fiat-Shamir theorem (`knowledgeSoundnessAS_of_generic`,
`Zkvm/EndToEnd/Instance.lean`), within the statement's bound (`soundnessRpmAS_le_statement` up
to `2^128` queries, `one_le_knowledgeSoundnessBound` past them).
-/

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Sound
open OracleComp OracleSpec
open scoped ENNReal

/-- **The agreement-set extractor on a transcript of permutation queries**: on its Keccak-256
evaluations and the answers of its first forward queries. -/
noncomputable def transcriptExtractorASWithHash (D : NearDecoder) (prog : LeanIsaProgram)
    (input : PublicInput) (T : PermutationTranscript) (proof : Proof) : Option (Execution prog) :=
  Protocol.EndToEnd.Sound.extractAS D prog input (lookupEvaluation (keccakEvaluationsOfTranscript T))
    ((keccakEvaluationsOfTranscript T).map (·.1)) (Rpm.firstForward T) proof

/-- **The agreement-set extractor in the random-permutation model**, on the adversary's
transcript, its coins left out. -/
noncomputable def transcriptExtractorAS (D : NearDecoder) : StraightLineExtractor :=
  fun prog input T proof ↦ transcriptExtractorASWithHash D prog input (permutationQueries T) proof

/-- **Past `2^128` queries the bound of `KnowledgeSoundness` exceeds one**: its first term alone is
above `2^128 · 2^-125 = 8`. -/
theorem one_le_knowledgeSoundnessBound {Q : ℕ} (hQ : 2 ^ 128 < Q) :
    1 ≤ (Q + 2 ^ 14 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
      5 * (Q + 2 ^ 14 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256 :=
  le_add_right (Common.one_le_mul_inv_two_pow (le_add_right (by
    exact_mod_cast (by norm_num : 2 ^ 125 ≤ 2 ^ 128).trans hQ.le)))

end LeanVM

end

/-
  LeanVM.Protocol.LeanVMRpmAS

  Knowledge soundness of the leanVM verifier in the random-permutation model, for the
  agreement-set extractor over any near-tuple decoder: the end statement `KnowledgeSoundness` of
  `Statement/LeanVm.lean`, for that extractor.
-/

module

import LeanVM.Protocol.LeanVMRpm
public import LeanVM.Protocol.LeanVMSoundAS
public import LeanVM.Protocol.Rpm.Transfer
import LeanVM.Protocol.ErrorBounds
import LeanVM.Protocol.Extraction.Extract
import Common.Linear
public import CompPoly.Fields.Binary.AdditiveNTT.NovelPolynomialBasis
public import Mathlib.Analysis.Complex.ExponentialBounds

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4)

@[expose] public section

/-!
# leanVM in the random-permutation model, for the agreement-set extractor

`transcriptExtractorAS D`: the agreement-set extractor (`Sound.extractAS`, over the near-tuple
decoder `D`) on the Keccak-256 evaluations of the adversary's transcript and the answers of its
first forward queries (EthLib's `Sponge.firstForward`). `knowledgeSoundnessAS_holds`: it satisfies
the end statement `KnowledgeSoundness`, with its bound unchanged.

The proof uses EthLib's transfer (`Rpm.runAdversaryThen_le_rom`, `Rpm/Transfer.lean`). On each run
of the random-oracle adversary it gives, the transcript's evaluations are the cache's hash answers
and its first forward answers extend the cache's permutation answers; the extractor is monotone in
its permutation answers (`Sound.extractAS_mono`), so wherever the random-oracle extractor returns
an execution, the transcript's returns it too (`Rpm.romGame_leAS`). Then `knowledgeSoundnessRomAS`
and the transfer, within the statement's bound (`soundnessRpmAS_le_statement`).
-/

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Compile.Rom (replayU_mono)
open OracleComp OracleSpec
open scoped ENNReal

/-- **The agreement-set extractor is monotone in its permutation answers**: answers that extend
the ones it returned an execution on give the same execution. -/
theorem Protocol.EndToEnd.Sound.extractAS_mono (D : NearDecoder) {prog : LeanIsaProgram}
    {input : PublicInput} {H : Bytes → Option Lanes4} {keys : List Bytes}
    {F F' : State → Option State}
    {π : Proof} {t : Execution prog}
    (h : Protocol.EndToEnd.Sound.extractAS D prog input H keys F π = some t)
    (hF : ∀ x y, F x = some y → F' x = some y) :
    Protocol.EndToEnd.Sound.extractAS D prog input H keys F' π = some t := by
  unfold Protocol.EndToEnd.Sound.extractAS at h ⊢
  obtain ⟨seed, hseed, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  have hseed' : (leanVmSeed (bytecodeWords prog) (EndToEnd.Complete.publicInputDigest input)).run
      H F' = some seed := by
    rw [Protocol.EndToEnd.Sound.leanVmSeed_run_option] at hseed ⊢
    obtain ⟨d, hd, ht⟩ := Option.bind_eq_some_iff.mp hseed
    rw [hd, Option.bind_some]
    exact hF _ _ ht
  rw [hseed', Option.bind_some, replayU_mono hr hF, Option.bind_some]
  exact h

/-- **The agreement-set extractor on a transcript of permutation queries**: on its Keccak-256
evaluations and the answers of its first forward queries. -/
noncomputable def transcriptExtractorASWithHash (D : NearDecoder) (prog : LeanIsaProgram)
    (input : PublicInput) (T : PermutationTranscript) (proof : Proof) : Option (Execution prog) :=
  Protocol.EndToEnd.Sound.extractAS D prog input (lookupEvaluation (keccakEvaluationsOfTranscript T))
    ((keccakEvaluationsOfTranscript T).map (·.1)) (EthLib.Cryptography.Sponge.firstForward T) proof

/-- **The agreement-set extractor in the random-permutation model**, on the adversary's
transcript, its coins left out. -/
noncomputable def transcriptExtractorAS (D : NearDecoder) : StraightLineExtractor :=
  fun prog input T proof ↦ transcriptExtractorASWithHash D prog input (permutationQueries T) proof

/-- The adversary breaks soundness for the agreement-set extractor, in the experiment with the two
calls. -/
def BreaksASWithHash (D : NearDecoder) (z : ExperimentOutcomeWithHash) : Prop :=
  z.accepted ∧ ¬ ∃ t, transcriptExtractorASWithHash D z.program z.input z.transcript z.proof = some t ∧
    ValidExecution z.program z.input t

namespace Rpm

/-- **The random-oracle side of the transfer is bounded by the random-oracle experiment**, for the
agreement-set extractor. On each run of the adversary, the transcript's evaluations are the
cache's hash answers, and its first forward answers extend the cache's permutation answers, so
wherever the random-oracle extractor returns a valid execution, the transcript's returns it. -/
theorem romGame_leAS (D : NearDecoder)
    (A : OracleComp KeccakCalls ((ProgramAndInput × Proof) × PermutationTranscript))
    (hA : ∀ p ∈ support ((simulateQ KeccakCalls.randomOracle A).run ∅),
      (∀ x, lookupEvaluation (keccakEvaluationsOfTranscript p.1.2) x = p.2 (.inl x)) ∧
      ∀ s y, p.2 (.inr s) = some y → EthLib.Cryptography.Sponge.firstForward p.1.2 s = some y) :
    Pr{let z ← romThen A fun z ↦
        verifierWithHash callKeccak256 callKeccakF1600 z.1.1 z.1.2 z.2}[BreaksASWithHash D z] ≤
      Pr{let z ← experiment (Prod.fst <$> A)}[Breaks (extractorAS D) z] := by
  have e : experiment (Prod.fst <$> A) = (simulateQ KeccakCalls.randomOracle A).run ∅ >>= fun p ↦
      (fun r ↦ ((p.1.1, r.1), r.2, p.2)) <$> (simulateQ KeccakCalls.randomOracle
        (verifierWithHash callKeccak256 callKeccakF1600 p.1.1.1.1 p.1.1.1.2 p.1.1.2)).run p.2 := by
    simp only [experiment, simulateQ_map, StateT.run_map, bind_map_left, bind_pure_comp]
  rw [e, romThen]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun p hp ↦ ?_
  obtain ⟨hH, hF⟩ := hA p hp
  simp only [StateT.run'_eq, bind_pure_comp, prEvent_map]
  refine prEvent_mono _ _ _ fun r hr ↦ ?_
  refine ⟨hr.1, fun ⟨t, hte, htv⟩ ↦ hr.2 ⟨t, ?_, htv⟩⟩
  have hc : Extraction.MerkleProofs.KeysCover
      (lookupEvaluation (keccakEvaluationsOfTranscript p.1.2))
      ((keccakEvaluationsOfTranscript p.1.2).map (·.1)) :=
    Extraction.ExtractProofs.keysCover_hashesOf _
  have hH' : lookupEvaluation (keccakEvaluationsOfTranscript p.1.2) = fun x ↦ p.2 (.inl x) :=
    funext hH
  unfold transcriptExtractorASWithHash
  rw [Protocol.EndToEnd.Sound.extractAS_keys_congr D _ _ hc
    (Extraction.ExtractProofs.keysCover_supportKeys (Extraction.ExtractProofs.finite_of_keysCover hc)),
    hH']
  exact Protocol.EndToEnd.Sound.extractAS_mono D hte hF

/-- **Knowledge soundness in the random-permutation model, for the agreement-set extractor**, for
an adversary with coins of at most `Q` queries to `π` and `π⁻¹`. -/
theorem knowledgeSoundnessRpmAS_coins (D : NearDecoder) {B : RandomPermutationAdversary} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← soundnessExperimentWithHash B}[BreaksASWithHash D z] ≤
      soundnessErrorAS Q + rpmError (Q + verifierPermCalls) := by
  obtain ⟨A, hA, hle, hsupp⟩ := runAdversaryThen_le_rom B hB
    (fun z ↦ verifierWithHash callKeccak256 callKeccakF1600 z.1.1 z.1.2 z.2)
    (fun z ↦ duplexVm_verifier _ _ _) (fun z ↦ isWeightBound_verifier _ _ _) (BreaksASWithHash D)
  refine hle.trans (add_le_add ((romGame_leAS D A hsupp).trans
    (knowledgeSoundnessRomAS D ((isQueryBound_map_iff _ _ _ _ _).mpr hA))) ?_)
  -- The transfer's `(Q + N)^2 / 2^510` is within `rpmError (Q + N)`.
  unfold rpmError
  push_cast
  gcongr
  all_goals norm_num

end Rpm

/-- **Past `2^128` queries the bound of `KnowledgeSoundness` exceeds one**: its first term alone is
above `2^128 · 2^-125 = 8`. -/
theorem one_le_knowledgeSoundnessBound {Q : ℕ} (hQ : 2 ^ 128 < Q) :
    1 ≤ knowledgeSoundnessBound Q := by
  unfold knowledgeSoundnessBound
  exact le_add_right (Common.one_le_mul_inv_two_pow (le_add_right (by
    exact_mod_cast (by norm_num : 2 ^ 125 ≤ 2 ^ 128).trans hQ.le)))

/-- **Knowledge soundness holds for the agreement-set extractor** (in the random-permutation
model), over any near-tuple decoder, with the end statement's bound: `soundnessRpmAS_le_statement`
up to `2^128` queries, `one_le_knowledgeSoundnessBound` past them. -/
theorem knowledgeSoundnessAS_holds (D : NearDecoder) :
    KnowledgeSoundness (transcriptExtractorAS D) := by
  intro A Q hQ
  rcases le_or_gt Q (2 ^ 128) with hcap | hcap
  · have := (Rpm.knowledgeSoundnessRpmAS_coins D hQ).trans (soundnessRpmAS_le_statement hcap)
    rw [← map_soundnessExperiment, prEvent_map] at this
    exact this
  · exact (prEvent_le_one _).trans (one_le_knowledgeSoundnessBound hcap)

end LeanVM

end

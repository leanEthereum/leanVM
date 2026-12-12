/-
  LeanVM.Protocol.KnowledgeSoundness

  The straight-line knowledge extractor and its knowledge soundness, the end statement
  `LeanVM.KnowledgeSoundness` in its VCVio form (`KnowledgeSoundnessVcv`, `ExperimentVcv.lean`).

  Knowledge soundness of the leanVM verifier in the random-permutation model, for the
  agreement-set extractor over any near-tuple decoder: the end statement's VCVio form
  `KnowledgeSoundnessVcv` (`ExperimentVcv.lean`), for that extractor.
-/

module

public import LeanVM.Protocol.Extraction.AS.TopL
public import LeanVM.Protocol.ExperimentVcv
import LeanVM.Protocol.LeanVMRpm
public import LeanVM.Protocol.LeanVMSoundAS
public import LeanVM.Protocol.Rpm.ExtractF
import LeanVM.Protocol.Rpm.RpmRelabel
import LeanVM.Protocol.Rpm.RomRelabel
import LeanVM.Protocol.Extraction.Extract
import Common.Linear
import LeanVM.Protocol.ExperimentBridge
import LeanVM.Ram.Side

@[expose] public section

/-!
# leanVM in the random-permutation model, for the agreement-set extractor

`transcriptExtractorAS D`: the agreement-set extractor (`Sound.extractAS`, over the near-tuple
decoder `D`) on the Keccak-256 evaluations of the adversary's transcript and the answers of the
forward queries the simulator answers with `F` (`RpmVcv.fwdF0`). `knowledgeSoundnessAS_holds`: it
satisfies the end statement's VCVio form `KnowledgeSoundnessVcv`, with its bound unchanged.

The proof uses the transfer of `LeanVM.Protocol.LeanVMRpm`. The transcript's evaluations are the
cache's hash answers (`RpmVcv.transcriptHashes_eq_of_mem_support`) and its `F` answers the cache's
(`RpmVcv.cacheF_fwdF0`), so the transcript's extractor returns what the random-oracle extractor
returns (`RpmVcv.romGame_leAS`).
Then `knowledgeSoundnessRomAS` and the transfer, within the statement's bound
(`soundnessRpmAS_le_statement`).
-/

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Sound
open OracleComp OracleSpec
open scoped ENNReal

/-- **The agreement-set extractor on a transcript of permutation queries**: on its Keccak-256
evaluations and its `F` answers. -/
noncomputable def transcriptExtractorASWithHash (D : ExactDecoder) (prog : LeanIsaProgram)
    (input : PublicInput) (T : PermutationTranscript) (proof : Proof) : Option (Execution prog) :=
  Protocol.EndToEnd.Sound.extractAS D prog input (lookupEvaluation (keccakEvaluationsOfTranscript T))
    ((keccakEvaluationsOfTranscript T).map (·.1)) (RpmVcv.fwdF0 T) proof

/-- **The agreement-set extractor in the random-permutation model**, on the adversary's
transcript, its coins left out. -/
noncomputable def transcriptExtractorAS (D : ExactDecoder) : StraightLineExtractorVcv :=
  fun prog input T proof ↦
    transcriptExtractorASWithHash D prog input (permutationQueriesVcv T) proof

/-- The adversary breaks soundness for the agreement-set extractor, in the experiment with the two
calls. -/
def BreaksASWithHash (D : ExactDecoder) (z : ExperimentOutcomeWithHash) : Prop :=
  z.accepted ∧ ¬ ∃ t, transcriptExtractorASWithHash D z.program z.input z.transcript z.proof = some t ∧
    ValidExecution z.program z.input t

namespace RpmVcv

/-- Coins do not help against the agreement-set extractor in the random-oracle model. -/
theorem knowledgeSoundnessAS_coins (D : ExactDecoder)
    {B : OracleComp (unifSpec + KeccakCalls) (ProgramAndInput × Proof)} {Q : ℕ}
    (hB : Common.QueryCostAtMost B hashCalls Q) :
    Pr{let z ← experimentCoins B}[Breaks (extractorAS D) z] ≤ soundnessErrorAS Q := by
  obtain ⟨A, hA, hle⟩ := exists_det (fun p ↦ do
      let (verdict, cache) ←
        (simulateQ KeccakCalls.randomOracle (verifierWithHash callKeccak256 callKeccakF1600 p.1.1.1 p.1.1.2 p.1.2)).run p.2
      return ((p.1, verdict), cache, p.2)) (Breaks (extractorAS D)) B Q hB ∅
  exact hle.trans (knowledgeSoundnessRomAS D hA)

/-- **The random-oracle game of the transfer is bounded by the random-oracle experiment** of the
transfer's adversary, for the agreement-set extractor: the transcript's evaluations are the
cache's hash answers and its `F` answers the cache's, so the two extractors return the same. -/
theorem romGame_leAS (D : ExactDecoder) (A : DetAdversary) :
    Pr{let a ← Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
        Common.advS2 Common.keccakPadding Common.KState.zero ((fun _ ↦ advR A) x) >>= fun a ↦
          (fun _ z ↦ postR z) x a)}[BreaksASWithHash D a] ≤
      Pr{let z ← experimentCoins (romAdv A)}[Breaks (extractorAS D) z] := by
  set X := Common.advS2 Common.keccakPadding Common.KState.zero (advR A)
  set J := (simulateQ HFS.romImpl X).run ∅ with hJ
  have e1 : Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
      Common.advS2 Common.keccakPadding Common.KState.zero ((fun _ ↦ advR A) x) >>= fun a ↦
        (fun _ z ↦ postR z) x a) =
      J >>= fun p ↦ (simulateQ HFS.romImpl (postR p.1)).run' p.2 := by
    simp only [Common.romRun2, simulateQ_pure, pure_bind, simulateQ_bind, StateT.run'_eq,
      StateT.run_bind, map_bind, hJ, X]
  rw [e1]
  have e2 : experimentCoins (romAdv A) =ᵈ J >>= fun p ↦ verifierPhase p.1.1 (cmap p.2) := by
    rw [experimentCoins_eq, romAdv, simulateQ_map, StateT.run_map]
    have h := run_ofRHF X ∅
    rw [cmap_empty] at h
    rw [bind_map_left]
    refine (EvalDistEq.bind_left h _).trans ?_
    rw [bind_map_left]
    exact EvalDistEq.rfl
  rw [e2.prEvent_eq]
  refine prEvent_bind_mono_of_forall_le_of_support _ _ _ _ _ fun p hp ↦ ?_
  have ht := transcriptHashes_eq_of_mem_support A hp
  have hf := cacheF_fwdF0 A hp
  rw [postR, simulateQ_map, StateT.run'_eq, StateT.run_map, prEvent_map, prEvent_map,
    verifierPhase, prEvent_map]
  have h := (run'_toRHF (verifierWithHash callKeccak256 callKeccakF1600 p.1.1.1.1 p.1.1.1.2
    p.1.1.2) p.2).prEvent_eq (fun v ↦ BreaksASWithHash D ((p.1.1, v), p.1.2))
  rw [StateT.run'_eq, StateT.run'_eq, prEvent_map, prEvent_map] at h
  refine h.le.trans (prEvent_mono _ _ _ fun r hr ↦ ?_)
  refine ⟨hr.1, fun ⟨t, hte, htv⟩ ↦ hr.2 ⟨t, ?_, htv⟩⟩
  have hH : lookupEvaluation (keccakEvaluationsOfTranscript p.1.2) =
      fun x ↦ cmap p.2 (.inl x) := by
    rw [ht]
    funext m
    rw [cmap_inl]
  unfold transcriptExtractorASWithHash
  have hc : Extraction.MerkleProofs.KeysCover (lookupEvaluation (keccakEvaluationsOfTranscript p.1.2))
      ((keccakEvaluationsOfTranscript p.1.2).map (·.1)) :=
    Extraction.ExtractProofs.keysCover_hashesOf _
  rw [Protocol.EndToEnd.Sound.extractAS_keys_congr D _ _ hc
    (Extraction.ExtractProofs.keysCover_supportKeys (Extraction.ExtractProofs.finite_of_keysCover hc)),
    hH, show RpmVcv.fwdF0 p.1.2 = fun s ↦ cmap p.2 (.inr s) from funext fun s ↦ (hf s).symm]
  exact hte

/-- **Knowledge soundness in the random-permutation model, for the agreement-set extractor**, for
a deterministic adversary of at most `Q` queries to `π` and `π⁻¹`. -/
theorem knowledgeSoundnessRpmAS (D : ExactDecoder) {A : DetAdversary} {Q : ℕ}
    (hA : A.IsTotalQueryBound Q) :
    Pr{let z ← detExperiment A}[BreaksASWithHash D z] ≤
      soundnessErrorAS Q + rpmError (Q + verifierPermCalls) := by
  rw [(detExperiment_evalDistEq A).prEvent_eq, game]
  obtain ⟨h1, -⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ advR A) (fun _ z ↦ postR z)
    (fun _ z ↦ duplex_postR z) (Q + verifierPermCalls) (isWeightBound_game hA)
    (BreaksASWithHash D)
  refine h1.trans (add_le_add ((romGame_leAS D A).trans ?_) le_rfl)
  exact knowledgeSoundnessAS_coins D (isWeightBound_romAdv hA)

/-- The same, for an adversary with coins. -/
theorem knowledgeSoundnessRpmAS_coins (D : ExactDecoder) {B : RandomPermutationAdversaryVcv} {Q : ℕ}
    (hB : Common.QueryCostAtMost B Common.permutationCallCost Q) :
    Pr{let z ← soundnessExperimentWithHash B}[BreaksASWithHash D z] ≤
      soundnessErrorAS Q + rpmError (Q + verifierPermCalls) := by
  obtain ⟨A, hA, hle⟩ := rpmExperiment_le_det hB (BreaksASWithHash D)
  exact hle.trans (knowledgeSoundnessRpmAS D hA)

end RpmVcv

/-- **Knowledge soundness holds for the agreement-set extractor** (in the random-permutation
model), over any near-tuple decoder, with the end statement's bound: `soundnessRpmAS_le_statement`
up to `2^128` queries, `Ram.one_le_knowledgeSoundnessBoundVcv` past them. -/
theorem knowledgeSoundnessAS_holds (D : ExactDecoder) :
    KnowledgeSoundnessVcv (transcriptExtractorAS D) := by
  intro A Q hQ
  rcases le_or_gt Q (2 ^ 128) with hcap | hcap
  · have := (RpmVcv.knowledgeSoundnessRpmAS_coins D hQ).trans (soundnessRpmAS_le_statement hcap)
    rw [← map_soundnessExperiment, prEvent_map] at this
    exact this
  · exact (prEvent_le_one _).trans (Ram.one_le_knowledgeSoundnessBoundVcv hcap)

end LeanVM

end

/-!
# The knowledge extractor and its knowledge soundness

`transcriptExtractor`: the agreement-set extractor on the transcript's indices
(`Extraction.AS.extractML`, `Extraction/AS/TopL.lean`) on the adversary's transcript: it replays
the verifier's transcript operations over the transcript's forward answers the simulator took from
`F` (`RpmVcv.fwdF0`) up to the first permutation they do not answer and reads the rest of the proof
without the sponge, inverts every committed root's Merkle tree through the transcript's Keccak-256
evaluations, and descends from the final polynomial to level 0's stack, each fold round past the
stuck point lifted, each one before it decoding the previous round's word with at most one error on
the columns where the current tuple agrees with it; it runs the one stack it finds.
**`knowledgeSoundness_holds_vcv`**: it satisfies `KnowledgeSoundnessVcv`, with the end statement's
bound: whatever the agreement-set extractor over Newton's decoder returns, it returns
(`extractML_of_AS`), and that one is knowledge sound (`knowledgeSoundnessAS_holds`).
-/

namespace LeanVM

@[expose] public section

/-- **The knowledge extractor**, in the random-permutation model: the agreement-set extractor on
the adversary's transcript (`Extraction.AS.extractML`). -/
def transcriptExtractor : StraightLineExtractorVcv :=
  fun prog input T π ↦ Extraction.AS.extractML prog input (permutationQueriesVcv T) π

/-- An extractor that returns whatever a knowledge-sound extractor returns is knowledge sound. -/
theorem KnowledgeSoundnessVcv.of_imp {E₁ E₂ : StraightLineExtractorVcv}
    (h : ∀ prog input T proof t, E₁ prog input T proof = some t → E₂ prog input T proof = some t)
    (h₁ : KnowledgeSoundnessVcv E₁) : KnowledgeSoundnessVcv E₂ := fun A Q hQ ↦
  (prEvent_mono _ _ _ fun _ ho ↦ ⟨ho.1, fun ⟨t, ht, hv⟩ ↦ ho.2 ⟨t, h _ _ _ _ _ ht, hv⟩⟩).trans
    (h₁ A Q hQ)

/-- **Knowledge soundness holds** (in the random-permutation model), for `transcriptExtractor`. -/
theorem knowledgeSoundness_holds_vcv : KnowledgeSoundnessVcv transcriptExtractor :=
  KnowledgeSoundnessVcv.of_imp (fun _ _ _ _ _ h ↦ Extraction.AS.extractML_of_AS h)
    (knowledgeSoundnessAS_holds Protocol.Whir.Sound.newtonExactDecoder)

end

end LeanVM

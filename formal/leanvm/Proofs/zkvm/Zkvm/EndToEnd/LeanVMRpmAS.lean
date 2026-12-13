/-
  Zkvm.EndToEnd.LeanVMRpmAS

  Knowledge soundness of the leanVM verifier in the random-permutation model, for the
  agreement-set extractor over any near-tuple decoder on the adversary's transcript.
-/

module

public import Zkvm.EndToEnd.LeanVMSoundAS
public import Zkvm.ExperimentVcv
public import Snark.Rpm.ExtractF
public import Snark.Rpm.Generic
public import Snark.Compiler.Bcs.Rpm
import Snark.Rpm.RomRelabel
import Snark.Extraction.Extract
import Zkvm.Prover.Complete
import Zkvm.Cost.Side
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
decoder `D`) on the Keccak-256 evaluations of the adversary's transcript and the answers of the
forward queries the simulator answers with `F` (`Snark.RpmVcv.fwdF0`). **`knowledgeSoundnessAS_holds`**:
it satisfies the end statement's VCVio form `KnowledgeSoundnessVcv`, within the statement's bound
(`soundnessRpmAS_le_statement` up to `2^128` queries, `Ram.one_le_knowledgeSoundnessBoundVcv` past
them).

The experiment, its transcript's coins left out, is the adversary then the verifier with the two
calls (`Snark.Argument.map_knowledgeExperiment`); against a deterministic adversary
(`RpmVcv.rpmRunLogged_le_det`) it is the real world of the two-oracle transfer game
(`RpmVcv.detRunLogged_evalDistEq`), which `Common.keccak256_transfer2` moves to the random-oracle
game at `rpmError (Q + verifierPermCalls)`, the verifier making at most `verifierPermCalls`
permutation calls (`Snark.Argument.isWeightBound_verifierCalls`). There the transcript's
evaluations are the cache's hash answers (`RpmVcv.transcriptHashes_eq_of_mem_support`) and its `F`
answers the cache's (`RpmVcv.cacheF_fwdF0`), so wherever the random-oracle extractor
(`extractorAS`) returns an execution, the transcript's returns it (`romGame_leAS`); coins do not
help (`RpmVcv.exists_det`), and the two-oracle bound is `knowledgeSoundnessRomAS`.
-/

namespace LeanVM

open Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop Snark
open LeanVM.Protocol.Verifier Common.KeccakHash Pcs.Whir.Sound
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open OracleComp OracleSpec
open scoped ENNReal

/-- **The agreement-set extractor on a transcript of permutation queries**: on its Keccak-256
evaluations and its `F` answers. -/
noncomputable def transcriptExtractorASWithHash (D : NearDecoder) (prog : LeanIsaProgram)
    (input : PublicInput) (T : PermutationTranscript) (proof : Proof) : Option (Execution prog) :=
  Protocol.EndToEnd.Sound.extractAS D prog input (lookupEvaluation (keccakEvaluationsOfTranscript T))
    ((keccakEvaluationsOfTranscript T).map (·.1)) (Snark.RpmVcv.fwdF0 T) proof

/-- **The agreement-set extractor in the random-permutation model**, on the adversary's
transcript, its coins left out. -/
noncomputable def transcriptExtractorAS (D : NearDecoder) : StraightLineExtractorVcv :=
  fun x T proof ↦ transcriptExtractorASWithHash D x.1 x.2 (permutationQueriesVcv T) proof

/-- The adversary breaks soundness for the agreement-set extractor on the outcome with the two
calls: the statement and proof, the verdict, and the adversary's permutation queries. -/
def BreaksASWithHash (D : NearDecoder)
    (z : ((ProgramAndInput × Proof) × Bool) × PermutationTranscript) : Prop :=
  z.1.2 = true ∧ ¬ ∃ t, transcriptExtractorASWithHash D z.1.1.1.1 z.1.1.1.2 z.2 z.1.1.2 = some t ∧
    ValidExecution z.1.1.1.1 z.1.1.1.2 t ∧ WithinLimits t

/-! ## The transfer -/

/-- The verifier's calls at leanVM's cost are its queries. -/
theorem fsVerifierCalls_leanVmCost : Snark.fsVerifierCalls leanVmCost = verifierQueries := by
  have hc : leanVmCost = 55097 := by decide +kernel
  rw [Snark.fsVerifierCalls, hc]
  rfl

/-- **The verifier's permutation calls**: at most `verifierPermCalls`. -/
theorem isWeightBound_verifierCalls_leanVm (z : ProgramAndInput × Proof) :
    Common.QueryCostAtMost (leanVmArgument.verifierCalls z) RpmVcv.hashBlocks verifierPermCalls := by
  have hres : ∀ x, Snark.Resources (leanVmArgument.program x) costHeight leanVmCost 64 := fun x ↦
    have h := Prover.resources_leanVmProgram x.1 (publicInputDigest x.2)
    ⟨h.cost, h.widths, h.rows, h.grindThenSample, fun h' b k hg ↦ (h.grindBits h' b k hg).trans
      (by norm_num)⟩
  have h := leanVmArgument.isWeightBound_verifierCalls leanVmSeeding_valid hres z
  rwa [fsVerifierCalls_leanVmCost] at h

/-- **The random-oracle game of the transfer is bounded by the two-oracle experiment** of the
transfer's adversary, for the agreement-set extractor: the transcript's evaluations are the
cache's hash answers and its `F` answers the cache's, so the two extractors return the same. -/
theorem romGame_leAS (D : NearDecoder)
    (Ad : OracleComp (Common.permutationOracleSpec KeccakState) (ProgramAndInput × Proof)) :
    Pr{let a ← Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
        Common.advS2 Common.keccakPadding Common.KState.zero ((fun _ ↦ RpmVcv.advR Ad) x) >>= fun a ↦
          (fun _ z ↦ RpmVcv.postG leanVmArgument.verifierCalls z) x a)}[BreaksASWithHash D a] ≤
      Pr{let z ← (simulateQ KeccakCalls.romImpl (RpmVcv.romAdv Ad)).run ∅ >>=
          leanVmArgument.romVerifierPhase}[BreaksRom (extractorAS D) z] := by
  refine RpmVcv.romGameG_le Ad leanVmArgument.verifierCalls _ _ _ fun p hp ↦ ?_
  have ht := RpmVcv.transcriptHashes_eq_of_mem_support Ad hp
  have hf := RpmVcv.cacheF_fwdF0 Ad hp
  have hH : lookupEvaluation (keccakEvaluationsOfTranscript p.1.2) =
      fun b ↦ RpmVcv.cmap p.2 (.inl b) := by
    rw [ht]
    funext m
    rw [RpmVcv.cmap_inl]
  have hF : RpmVcv.fwdF0 p.1.2 = fun t ↦ RpmVcv.cmap p.2 (.inr t) := funext fun s ↦ (hf s).symm
  have hc : Snark.Extraction.MerkleProofs.KeysCover
      (lookupEvaluation (keccakEvaluationsOfTranscript p.1.2))
      ((keccakEvaluationsOfTranscript p.1.2).map (·.1)) :=
    Snark.Extraction.ExtractProofs.keysCover_hashesOf _
  -- The adversary's statements are `ProgramAndInput`'s, the verifier phase's
  -- `leanVmArgument.Statement`'s: unfolded and rewritten up to that unfolding.
  unfold Argument.romVerifierPhase
  rw [StateT.run'_eq]
  erw [prEvent_map, prEvent_map]
  refine prEvent_mono _ _ _ fun r hr ↦ ⟨hr.1, fun ⟨t, hte, htv⟩ ↦ hr.2 ⟨t, ?_, htv⟩⟩
  unfold transcriptExtractorASWithHash
  rw [Protocol.EndToEnd.Sound.extractAS_keys_congr D _ _ hc
    (Snark.Extraction.ExtractProofs.keysCover_supportKeys
      (Snark.Extraction.ExtractProofs.finite_of_keysCover hc)), hH, hF]
  exact hte

/-- **Knowledge soundness in the random-permutation model, for the agreement-set extractor**: for
an adversary with coins of at most `Q` queries to `π` and `π⁻¹`, the verifier accepts while the
agreement-set extractor on its transcript returns no valid execution within leanVM's limits with
probability at most `soundnessErrorAS Q + rpmError (Q + verifierPermCalls)`. -/
theorem knowledgeSoundnessRpmAS (D : NearDecoder) {adversary : AdversaryVcv ProgramAndInput}
    {Q : ℕ} (hQ : Common.QueryCostAtMost adversary Common.permutationCallCost Q) :
    Pr{let o ← leanVmArgument.knowledgeExperimentVcv adversary}[o.accepted ∧ ¬ ∃ w,
        transcriptExtractorAS D o.statement o.transcript o.proof = some w ∧
          ValidExecution o.statement.1 o.statement.2 w ∧ WithinLimits w] ≤
      soundnessErrorAS Q + rpmError (Q + verifierPermCalls) := by
  have h1 := congrArg (fun mx ↦ Pr{let z ← mx}[BreaksASWithHash D z])
    (leanVmArgument.map_knowledgeExperiment adversary)
  erw [prEvent_map] at h1
  refine (le_of_eq h1).trans ?_
  obtain ⟨Ad, hAd, hle⟩ := RpmVcv.rpmRunLogged_le_det hQ leanVmArgument.verifierCalls
    (BreaksASWithHash D)
  refine hle.trans ?_
  rw [(RpmVcv.detRunLogged_evalDistEq Ad leanVmArgument.verifierCalls).prEvent_eq]
  unfold RpmVcv.gameG
  obtain ⟨h2, -⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ RpmVcv.advR Ad)
    (fun _ z ↦ RpmVcv.postG leanVmArgument.verifierCalls z)
    (fun _ z ↦ RpmVcv.duplex_postG _ leanVmArgument.duplexVm_verifierCalls z)
    (Q + verifierPermCalls)
    (RpmVcv.isWeightBound_gameG hAd isWeightBound_verifierCalls_leanVm) (BreaksASWithHash D)
  refine h2.trans (add_le_add ((romGame_leAS D Ad).trans ?_) le_rfl)
  obtain ⟨B, hB, hle'⟩ := RpmVcv.exists_det leanVmArgument.romVerifierPhase _ (RpmVcv.romAdv Ad) Q
    (RpmVcv.isWeightBound_romAdv hAd) ∅
  rw [← leanVmArgument.romExperiment_eq] at hle'
  exact hle'.trans (knowledgeSoundnessRomAS D hB)

/-- **Knowledge soundness holds for the agreement-set extractor** (in the random-permutation
model), over any near-tuple decoder, with the end statement's bound: `soundnessRpmAS_le_statement`
up to `2^128` queries, `Ram.one_le_knowledgeSoundnessBoundVcv` past them. -/
theorem knowledgeSoundnessAS_holds (D : NearDecoder) :
    KnowledgeSoundnessVcv (transcriptExtractorAS D) := by
  intro adversary Q hQ
  rcases le_or_gt Q (2 ^ 128) with hcap | hcap
  · exact (knowledgeSoundnessRpmAS D hQ).trans (soundnessRpmAS_le_statement hcap)
  · exact (prEvent_le_one _).trans (Ram.one_le_knowledgeSoundnessBoundVcv hcap)

end LeanVM

end

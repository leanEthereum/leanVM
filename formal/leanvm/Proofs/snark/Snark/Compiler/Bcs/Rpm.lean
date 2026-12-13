/-
  Snark.Compiler.Bcs.Rpm

  The transfer of a Fiat-Shamir argument's knowledge soundness from the two-oracle random-oracle
  model to the random-permutation model, for the straight-line extractor of any cut.
-/

module

public import Snark.Extraction.Committed
public import Snark.Compiler.Bcs.Calls
public import Snark.Rpm.Generic
public import Snark.Rpm.ExtractF
public import Snark.Sponge.ExperimentBridge
public import Snark.Extraction.Merkle
import Snark.Rpm.RomRelabel
import Snark.Rom.Replay
import Snark.Extraction.Extract

/-!
# The random-permutation model from the random-oracle model

For an argument `A` whose programs cost `n` quarters of a call with commitments at most `128`
words wide (`Resources`), and the extractor of a cut (`cutExtractor`):

* the experiment (`Argument.knowledgeExperimentVcv`), its transcript's coins left out, is the
  adversary then the verifier with the two calls (`Argument.map_knowledgeExperiment`, from
  `Argument.verifier_queryPermutation`, `Compiler/Bcs/Calls.lean`);
* the verifier follows the duplex discipline (`duplexVm_verifierComp`) and makes at most
  `fsVerifierCalls n · 2^30` permutation calls (`Argument.isWeightBound_verifierCalls`): every
  query is a hash of at most `2^37 + 9` bytes (the IV's preimage, a Merkle node or a leaf of at most
  `128` words) or a permutation call;
* the extractor is monotone in its permutation answers (`cutExtractOn_mono`) and does not depend
  on which covering keys it reads (`cutExtractOn_keys_congr`); so wherever the random-oracle
  extractor returns a witness on the adversary's cache, the transcript's extractor returns it
  (`Argument.romGame_le`): the transcript's Keccak-256 evaluations are the cache's hash answers, and
  its `F` answers (`RpmVcv.fwdF0`) are the cache's permutation answers.

Hence `Argument.knowledgeSound_of_rom`: a bound `bound Q` of the two-oracle experiment
(`Argument.romExperiment`) for the extractor on the adversary's cache (`cutExtractRom`) is a
knowledge-soundness bound in the random-permutation model, plus
`(Q + fsVerifierCalls n · 2^30)² / 2^508`.
-/

@[expose] public section

namespace Snark

open Common.Parameters Common Common.Transcript Iop Common.Parameters
open Common.KeccakHash
open OracleComp OracleSpec
open Common (RandomPermutationOracles OracleQueryLog queryPermutation)
open scoped ENNReal

/-! ## The experiment with the two calls -/

/-- **The experiment, its transcript's coins left out, is the experiment with the two calls.** -/
theorem Argument.map_knowledgeExperiment (A : Argument) (adversary : AdversaryVcv A.Statement) :
    (fun o : OutcomeVcv A.Statement ↦
        (((o.statement, o.proof), o.accepted), permutationQueriesVcv o.transcript)) <$>
      A.knowledgeExperimentVcv adversary =
      RpmVcv.runAdversaryThen adversary A.verifierCalls := by
  have hA : (simulateQ loggedRandomPermutationOracles adversary).run ([], []) =
      (fun p : ((A.Statement × Proof) × OracleQueryLog) × Common.PermutationEdges KeccakState ↦
          (p.1.1, p.2, permutationQueriesVcv p.1.2)) <$>
        (simulateQ Common.lazyRandomPermutationOracles
          ((simulateQ Common.loggedOracles adversary).run [])).run [] := by
    rw [logged_run adversary [] []]
    simp [permutationQueriesVcv_nil]
  have hV : ∀ (x : A.Statement) (proof : Proof),
      simulateQ Common.lazyRandomPermutationOracles (A.verifier queryPermutation x proof) =
        simulateQ keccakCallsOverRandomPermutation (A.verifierCalls (x, proof)) := by
    intro x proof
    rw [A.verifier_queryPermutation, simulateQ_lazy_keccakCallsOverQueryPermutation]
    rfl
  simp only [Argument.knowledgeExperimentVcv, RpmVcv.runAdversaryThen, Common.runWithRandomPermutation,
    simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind,
    map_pure, hA, bind_map_left, hV]

/-- **The verifier with the two calls follows the duplex discipline.** -/
theorem Argument.duplexVm_verifierCalls (A : Argument) (z : A.Statement × Proof) :
    RpmVcv.DuplexVm (A.verifierCalls z) [] := by
  unfold Argument.verifierCalls
  exact duplexVm_verifierComp _ _ _ _

/-- **The verifier's permutation calls**, for a valid seeding: at most `fsVerifierCalls n` queries,
each of at most `2^30` permutation calls. -/
theorem Argument.isWeightBound_verifierCalls (A : Argument) (hσ : A.seeding.Valid)
    {height n bits : ℕ} (hres : ∀ x, Resources (A.program x) height n bits)
    (z : A.Statement × Proof) :
    Common.QueryCostAtMost (A.verifierCalls z) RpmVcv.hashBlocks (fsVerifierCalls n * 2 ^ 30) := by
  have hN := isTotalQueryBound_verifierComp (hres z.1).cost (A.seeding.toSeed z.1) z.2
  have e : (A.seeding.toSeed z.1).hs.length + 1 + n / 4 = fsVerifierCalls n := by
    simp only [Seeding.toSeed, List.length_singleton, fsVerifierCalls]
  rw [e] at hN
  exact RpmVcv.isWeightBound_of_isTotalQueryBound RpmVcv.hashBlocks (2 ^ 30) hN
    ((allQueriesSatisfy_bind (allQ_seedRun_toSeed hσ z.1) fun seed ↦
      RpmVcv.allQ_runProof _ seed z.2 (widthsLE_of_after (hres z.1).widths) (hres z.1).cost).mono
        fun _ h ↦ RpmVcv.hashBlocks_le_of_short h)

/-! ## The extractor's answers -/

section Extractor

variable {X : Type} {W : X → Type} {D : Type} {σ : Seeding X}
  {cut : X → VerifierProgram (D × VerifierProgram Unit)}
  {extract : (x : X) → D → List (ℕ × ℕ × Word) → Option (W x)}

/-- **The extractor is monotone in its permutation answers**: answers that extend the ones it
returned a witness on give the same witness. -/
theorem cutExtractOn_mono {x : X} {H : Bytes → Option Digest256} {keys : List Bytes}
    {F F' : KeccakState → Option KeccakState} {proof : Proof} {w : W x}
    (h : cutExtractOn σ cut extract x H keys F proof = some w)
    (hF : ∀ s y, F s = some y → F' s = some y) :
    cutExtractOn σ cut extract x H keys F' proof = some w := by
  unfold cutExtractOn at h ⊢
  obtain ⟨seed, hseed, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  have hseed' : σ.seedOn H F' x = some seed := by
    unfold Seeding.seedOn at hseed ⊢
    obtain ⟨d, hd, ht⟩ := Option.bind_eq_some_iff.mp hseed
    rw [hd, Option.bind_some]
    exact hF _ _ ht
  rw [hseed', Option.bind_some, Snark.Rom.replayU_mono hr hF, Option.bind_some]
  exact h

/-- **The extractor does not depend on which covering keys it reads.** -/
theorem cutExtractOn_keys_congr (x : X) {H : Bytes → Option Digest256} {keys keys' : List Bytes}
    (hc : Extraction.MerkleProofs.KeysCover H keys)
    (hc' : Extraction.MerkleProofs.KeysCover H keys') (F : KeccakState → Option KeccakState)
    (proof : Proof) :
    cutExtractOn σ cut extract x H keys F proof = cutExtractOn σ cut extract x H keys' F proof := by
  simp only [cutExtractOn, Extraction.committedWordC,
    Extraction.ExtractProofs.committedLeaves_keys_congr hc hc']

variable (σ cut extract)

/-- The verifier accepted, the cut replays on the transcript's Keccak-256 evaluations and `F`
answers, and the cut's extractor on them returned no witness of the relation. -/
def CutBreaks (Relation : (x : X) → W x → Prop)
    (z : ((X × Proof) × Bool) × PermutationTranscript) : Prop :=
  z.1.2 = true ∧
    cutReplaysOn σ cut z.1.1.1 (lookupEvaluation (keccakEvaluationsOfTranscript z.2))
      (RpmVcv.fwdF0 z.2) z.1.1.2 = true ∧
    ¬ ∃ w, cutExtractOn σ cut extract z.1.1.1
      (lookupEvaluation (keccakEvaluationsOfTranscript z.2))
      ((keccakEvaluationsOfTranscript z.2).map (·.1)) (RpmVcv.fwdF0 z.2) z.1.1.2 = some w ∧
      Relation z.1.1.1 w

end Extractor

/-! ## The transfer -/

namespace Argument

variable (A : Argument) {W : A.Statement → Type} {Relation : (x : A.Statement) → W x → Prop}
  {D : Type} (cut : A.Statement → VerifierProgram (D × VerifierProgram Unit))
  (extract : (x : A.Statement) → D → List (ℕ × ℕ × Word) → Option (W x))

/-- The verifier's phase of the two-oracle experiment, from the adversary's statement and proof and
the cache it left. -/
noncomputable def romVerifierPhase (p : (A.Statement × Proof) × KeccakCalls.QueryCache) :
    ProbComp (((A.Statement × Proof) × Bool) × KeccakCalls.QueryCache × KeccakCalls.QueryCache) :=
  (fun r ↦ ((p.1, r.1), r.2, p.2)) <$>
    (simulateQ KeccakCalls.randomOracle (A.verifierCalls p.1)).run p.2

theorem romExperiment_eq (B : OracleComp KeccakCalls (A.Statement × Proof)) :
    A.romExperiment B = (simulateQ KeccakCalls.randomOracle B).run ∅ >>= A.romVerifierPhase := by
  simp only [romExperiment, bind_pure_comp]
  rfl

/-- **The random-oracle game of the transfer against the two-oracle experiment of the transfer's
adversary**, for the cut's extractor: the transcript's Keccak-256 evaluations are the cache's hash
answers and its `F` answers are the cache's permutation answers, so wherever the
extractor on the cache returns a witness of the relation, the extractor on the transcript returns
it. -/
theorem romGame_le
    (Ad : OracleComp (Common.permutationOracleSpec KeccakState) (A.Statement × Proof)) :
    Pr{let a ← Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
        Common.advS2 Common.keccakPadding Common.KState.zero ((fun _ ↦ RpmVcv.advR Ad) x) >>= fun a ↦
          (fun _ z ↦ RpmVcv.postG A.verifierCalls z) x a)}[
        CutBreaks A.seeding cut extract Relation a] ≤
      Pr{let z ← (simulateQ KeccakCalls.romImpl (RpmVcv.romAdv Ad)).run ∅ >>= A.romVerifierPhase}[
        z.1.2 = true ∧
          cutReplaysOn A.seeding cut z.1.1.1 (fun b ↦ z.2.2 (.inl b)) (fun t ↦ z.2.2 (.inr t))
            z.1.1.2 = true ∧
          ¬ ∃ w, cutExtractRom A.seeding cut extract z.1.1.1 z.2.2 z.1.1.2 = some w ∧
            Relation z.1.1.1 w] := by
  refine RpmVcv.romGameG_le Ad A.verifierCalls _ _ _ fun p hp ↦ ?_
  have ht := RpmVcv.transcriptHashes_eq_of_mem_support Ad hp
  have hf := RpmVcv.cacheF_fwdF0 Ad hp
  have hH : lookupEvaluation (keccakEvaluationsOfTranscript p.1.2) =
      fun b ↦ RpmVcv.cmap p.2 (.inl b) := by
    rw [ht]
    funext m
    rw [RpmVcv.cmap_inl]
  have hF : RpmVcv.fwdF0 p.1.2 = fun t ↦ RpmVcv.cmap p.2 (.inr t) := funext fun s ↦ (hf s).symm
  have hc : Extraction.MerkleProofs.KeysCover
      (lookupEvaluation (keccakEvaluationsOfTranscript p.1.2))
      ((keccakEvaluationsOfTranscript p.1.2).map (·.1)) :=
    Extraction.ExtractProofs.keysCover_hashesOf _
  rw [romVerifierPhase, StateT.run'_eq, prEvent_map, prEvent_map]
  refine prEvent_mono _ _ _ fun r hr ↦ ⟨hr.1, ?_, fun ⟨w, hw, hR⟩ ↦ hr.2.2 ⟨w, ?_, hR⟩⟩
  · simpa only [hH, hF] using hr.2.1
  dsimp only [cutExtractRom] at hw ⊢
  rw [cutExtractOn_keys_congr _ hc (Extraction.ExtractProofs.keysCover_supportKeys
    (Extraction.ExtractProofs.finite_of_keysCover hc)), hH]
  exact cutExtractOn_mono hw fun s y hs ↦ (hf s).symm.trans hs

/-- **Knowledge soundness in the random-permutation model from the two-oracle model**, for any
argument and the extractor of any cut available within `δ` (`Argument.CutAvailable`): if every
adversary of at most `Q` queries to the two random oracles makes the verifier accept while the cut
replays on its cache and the extractor on it returns no witness of the relation with probability
at most `bound Q`, then in the random-permutation model the extractor on the adversary's
transcript fails with probability at most `bound Q + δ + (Q + fsVerifierCalls n · 2^30)² / 2^508`,
the programs of cost `n` with commitments at most `128` words wide, for a valid seeding. -/
theorem knowledgeSound_of_rom (A : Argument) (hσ : A.seeding.Valid) {W : A.Statement → Type}
    {Relation : (x : A.Statement) → W x → Prop} {D : Type}
    (cut : A.Statement → VerifierProgram (D × VerifierProgram Unit))
    (extract : (x : A.Statement) → D → List (ℕ × ℕ × Word) → Option (W x)) {height n : ℕ}
    (hres : ∀ x, Resources (A.program x) height n 64) {δ : ℝ≥0∞} (havail : A.CutAvailable cut δ)
    (bound : ℕ → ℝ≥0∞)
    (hrom : ∀ (B : OracleComp KeccakCalls (A.Statement × Proof)) (Q : ℕ), IsTotalQueryBound B Q →
      Pr{let z ← A.romExperiment B}[z.1.2 = true ∧
        cutReplaysOn A.seeding cut z.1.1.1 (fun b ↦ z.2.2 (.inl b)) (fun t ↦ z.2.2 (.inr t))
          z.1.1.2 = true ∧
        ¬ ∃ w, cutExtractRom A.seeding cut extract z.1.1.1 z.2.2 z.1.1.2 = some w ∧
          Relation z.1.1.1 w] ≤ bound Q) :
    A.KnowledgeSoundVcv Relation (cutExtractor A.seeding cut extract) fun Q ↦
      bound Q + δ + ((Q + fsVerifierCalls n * 2 ^ 30 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 508 := by
  intro adversary Q hQ
  -- The cut replays on the transcript, or the verifier accepts where it does not (`δ`).
  have hsplit : Pr{let o ← A.knowledgeExperimentVcv adversary}[o.accepted ∧ ¬ ∃ w,
        cutExtractor A.seeding cut extract o.statement o.transcript o.proof = some w ∧
          Relation o.statement w] ≤
      Pr{let o ← A.knowledgeExperimentVcv adversary}[o.accepted ∧
        cutReplays A.seeding cut o.statement o.transcript o.proof = true ∧ ¬ ∃ w,
        cutExtractor A.seeding cut extract o.statement o.transcript o.proof = some w ∧
          Relation o.statement w] +
      Pr{let o ← A.knowledgeExperimentVcv adversary}[o.accepted ∧
        cutReplays A.seeding cut o.statement o.transcript o.proof = false] := by
    refine (prEvent_mono _ _ _ fun o h ↦ ?_).trans (prEvent_or_le _ _ _)
    cases hc : cutReplays A.seeding cut o.statement o.transcript o.proof
    · exact Or.inr ⟨h.1, rfl⟩
    · exact Or.inl ⟨h.1, rfl, h.2⟩
  refine hsplit.trans ((add_le_add ?_ (havail adversary Q hQ)).trans_eq (add_right_comm _ _ _))
  have h1 := congrArg (fun mx ↦ Pr{let z ← mx}[CutBreaks A.seeding cut extract Relation z])
    (A.map_knowledgeExperiment adversary)
  simp only [prEvent_map] at h1
  refine (le_of_eq h1).trans ?_
  obtain ⟨Ad, hAd, hle⟩ := RpmVcv.rpmRunLogged_le_det hQ A.verifierCalls
    (CutBreaks A.seeding cut extract Relation)
  refine hle.trans ?_
  rw [(RpmVcv.detRunLogged_evalDistEq Ad A.verifierCalls).prEvent_eq, RpmVcv.gameG]
  obtain ⟨h2, -⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ RpmVcv.advR Ad)
    (fun _ z ↦ RpmVcv.postG A.verifierCalls z)
    (fun _ z ↦ RpmVcv.duplex_postG _ A.duplexVm_verifierCalls z)
    (Q + fsVerifierCalls n * 2 ^ 30)
    (RpmVcv.isWeightBound_gameG hAd (A.isWeightBound_verifierCalls hσ hres))
    (CutBreaks A.seeding cut extract Relation)
  refine h2.trans (add_le_add ((A.romGame_le cut extract Ad).trans ?_) le_rfl)
  obtain ⟨B, hB, hle'⟩ := RpmVcv.exists_det A.romVerifierPhase _ (RpmVcv.romAdv Ad) Q
    (RpmVcv.isWeightBound_romAdv hAd) ∅
  rw [← A.romExperiment_eq] at hle'
  exact hle'.trans (hrom B Q hB)

end Argument

end Snark

end

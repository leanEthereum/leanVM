/-
  Snark.Compiler.FiatShamir.Rpm

  The transfer of a Fiat-Shamir argument's knowledge soundness from the two-oracle random-oracle
  model to the random-permutation model, for the straight-line extractor of any cut.
-/

module

public import Snark.Extraction.Committed
public import Snark.Compiler.FiatShamir.Calls
public import Snark.FiatShamir.Rpm.Generic
public import Snark.FiatShamir.Rpm.ExtractF
public import Snark.FiatShamir.ExperimentBridge
public import Snark.Extraction.Merkle
import Snark.FiatShamir.Rpm.RomRelabel
import Snark.FiatShamir.Compile.Rom.Replay
import Snark.Extraction.Extract

/-!
# The random-permutation model from the random-oracle model

For an argument `A` whose programs cost `n` quarters of a call with commitments at most `128`
words wide (`Resources`), and the extractor of a cut (`cutExtractor`):

* the experiment (`Argument.knowledgeExperiment`), its transcript's coins left out, is the
  adversary then the verifier with the two calls (`Argument.map_knowledgeExperiment`, from
  `Argument.verifier_queryPermutation`, `Compiler/FiatShamir/Calls.lean`);
* the verifier follows the duplex discipline (`duplexVm_verifierComp`) and makes at most
  `fsVerifierCalls n · 2^30` permutation calls (`Argument.isWeightBound_verifierCalls`): every
  query is a hash of at most `2^37 + 9` bytes (the IV's preimage, a Merkle node or a leaf of at most
  `128` words) or a permutation call;
* the extractor is monotone in its permutation answers (`cutExtractOn_mono`) and does not depend
  on which covering keys it reads (`cutExtractOn_keys_congr`); so wherever the random-oracle
  extractor returns a witness on the adversary's cache, the transcript's extractor returns it
  (`Argument.romGame_le`): the transcript's Keccak-256 evaluations are the cache's hash answers, and
  its first forward answers extend the cache's permutation answers.

Hence `Argument.knowledgeSound_of_rom`: a bound `bound Q` of the two-oracle experiment
(`Argument.romExperiment`) for the extractor on the adversary's cache (`cutExtractRom`) is a
knowledge-soundness bound in the random-permutation model, plus
`(Q + fsVerifierCalls n · 2^30)² / 2^508`.
-/

@[expose] public section

namespace Snark

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier LeanVM.Protocol
open LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec
open Common (RandomPermutationOracles OracleQueryLog queryPermutation)
open scoped ENNReal

/-! ## The experiment with the two calls -/

/-- **The experiment, its transcript's coins left out, is the experiment with the two calls.** -/
theorem Argument.map_knowledgeExperiment (A : Argument) (adversary : Adversary A.Statement) :
    (fun o : Outcome A.Statement ↦
        (((o.statement, o.proof), o.accepted), permutationQueries o.transcript)) <$>
      A.knowledgeExperiment adversary =
      Rpm.runAdversaryThen adversary A.verifierCalls := by
  have hA : (simulateQ loggedRandomPermutationOracles adversary).run ([], []) =
      (fun p : ((A.Statement × Proof) × OracleQueryLog) × Common.PermutationEdges KeccakState ↦
          (p.1.1, p.2, permutationQueries p.1.2)) <$>
        (simulateQ Common.lazyRandomPermutationOracles
          ((simulateQ Common.loggedOracles adversary).run [])).run [] := by
    rw [logged_run adversary [] []]
    simp [permutationQueries_nil]
  have hV : ∀ (x : A.Statement) (proof : Proof),
      simulateQ Common.lazyRandomPermutationOracles (A.verifier queryPermutation x proof) =
        simulateQ keccakCallsOverRandomPermutation (A.verifierCalls (x, proof)) := by
    intro x proof
    rw [A.verifier_queryPermutation, simulateQ_lazy_keccakCallsOverQueryPermutation]
    rfl
  simp only [Argument.knowledgeExperiment, Rpm.runAdversaryThen, Common.runWithRandomPermutation,
    simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, StateT.run_pure, map_bind,
    map_pure, hA, bind_map_left, hV]

/-- **The verifier with the two calls follows the duplex discipline.** -/
theorem Argument.duplexVm_verifierCalls (A : Argument) (z : A.Statement × Proof) :
    Rpm.DuplexVm (A.verifierCalls z) [] := by
  unfold Argument.verifierCalls
  exact duplexVm_verifierComp _ _ _ _

/-- **The verifier's permutation calls**, for a valid seeding: at most `fsVerifierCalls n` queries,
each of at most `2^30` permutation calls. -/
theorem Argument.isWeightBound_verifierCalls (A : Argument) (hσ : A.seeding.Valid)
    {height n bits : ℕ} (hres : ∀ x, Resources (A.program x) height n bits)
    (z : A.Statement × Proof) :
    Common.QueryCostAtMost (A.verifierCalls z) Rpm.hashBlocks (fsVerifierCalls n * 2 ^ 30) := by
  have hN := isTotalQueryBound_verifierComp (hres z.1).cost (A.seeding.toSeed z.1) z.2
  have e : (A.seeding.toSeed z.1).hs.length + 1 + n / 4 = fsVerifierCalls n := by
    simp only [Seeding.toSeed, List.length_singleton, fsVerifierCalls]
  rw [e] at hN
  exact Rpm.isWeightBound_of_isTotalQueryBound Rpm.hashBlocks (2 ^ 30) hN
    ((allQueriesSatisfy_bind (allQ_seedRun_toSeed hσ z.1) fun seed ↦
      Rpm.allQ_runProof _ seed z.2 (widthsLE_of_after (hres z.1).widths)).mono
        fun _ h ↦ Rpm.hashBlocks_le_of_short h)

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

/-- The verifier accepted, and the cut's extractor on the transcript's Keccak-256 evaluations and
first forward answers returned no witness of the relation. -/
def CutBreaks (Relation : (x : X) → W x → Prop)
    (z : ((X × Proof) × Bool) × PermutationTranscript) : Prop :=
  z.1.2 = true ∧ ¬ ∃ w, cutExtractOn σ cut extract z.1.1.1
    (lookupEvaluation (keccakEvaluationsOfTranscript z.2))
    ((keccakEvaluationsOfTranscript z.2).map (·.1)) (Rpm.firstForward z.2) z.1.1.2 = some w ∧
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
answers and its first forward answers extend the cache's permutation answers, so wherever the
extractor on the cache returns a witness of the relation, the extractor on the transcript returns
it. -/
theorem romGame_le
    (Ad : OracleComp (Common.permutationOracleSpec KeccakState) (A.Statement × Proof)) :
    Pr{let a ← Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
        Common.advS2 Common.keccakPadding Common.KState.zero ((fun _ ↦ Rpm.advR Ad) x) >>= fun a ↦
          (fun _ z ↦ Rpm.postG A.verifierCalls z) x a)}[
        CutBreaks A.seeding cut extract Relation a] ≤
      Pr{let z ← (simulateQ KeccakCalls.romImpl (Rpm.romAdv Ad)).run ∅ >>= A.romVerifierPhase}[
        z.1.2 = true ∧ ¬ ∃ w, cutExtractRom A.seeding cut extract z.1.1.1 z.2.2 z.1.1.2 = some w ∧
          Relation z.1.1.1 w] := by
  refine Rpm.romGameG_le Ad A.verifierCalls _ _ _ fun p hp ↦ ?_
  have ht := Rpm.transcriptHashes_eq_of_mem_support Ad hp
  have hf := Rpm.cacheF_firstForward Ad hp
  rw [romVerifierPhase, StateT.run'_eq, prEvent_map, prEvent_map]
  refine prEvent_mono _ _ _ fun r hr ↦ ⟨hr.1, fun ⟨w, hw, hR⟩ ↦ hr.2 ⟨w, ?_, hR⟩⟩
  dsimp only [cutExtractRom] at hw ⊢
  have hH : lookupEvaluation (keccakEvaluationsOfTranscript p.1.2) =
      fun b ↦ Rpm.cmap p.2 (.inl b) := by
    rw [ht]
    funext m
    rw [Rpm.cmap_inl]
  have hc : Extraction.MerkleProofs.KeysCover
      (lookupEvaluation (keccakEvaluationsOfTranscript p.1.2))
      ((keccakEvaluationsOfTranscript p.1.2).map (·.1)) :=
    Extraction.ExtractProofs.keysCover_hashesOf _
  rw [cutExtractOn_keys_congr _ hc (Extraction.ExtractProofs.keysCover_supportKeys
    (Extraction.ExtractProofs.finite_of_keysCover hc)), hH]
  exact cutExtractOn_mono hw fun s y hs ↦ hf s y hs

/-- **Knowledge soundness in the random-permutation model from the two-oracle model**, for any
argument and the extractor of any cut: if every adversary of at most `Q` queries to the two
random oracles makes the verifier accept while the extractor on its cache returns no witness of
the relation with probability at most `bound Q`, then in the random-permutation model the
extractor on the adversary's transcript fails with probability at most
`bound Q + (Q + fsVerifierCalls n · 2^30)² / 2^508`, the programs of cost `n` with commitments
at most `128` words wide, for a valid seeding. -/
theorem knowledgeSound_of_rom (A : Argument) (hσ : A.seeding.Valid) {W : A.Statement → Type}
    {Relation : (x : A.Statement) → W x → Prop} {D : Type}
    (cut : A.Statement → VerifierProgram (D × VerifierProgram Unit))
    (extract : (x : A.Statement) → D → List (ℕ × ℕ × Word) → Option (W x)) {height n : ℕ}
    (hres : ∀ x, Resources (A.program x) height n 64) (bound : ℕ → ℝ≥0∞)
    (hrom : ∀ (B : OracleComp KeccakCalls (A.Statement × Proof)) (Q : ℕ), IsTotalQueryBound B Q →
      Pr{let z ← A.romExperiment B}[z.1.2 = true ∧ ¬ ∃ w,
        cutExtractRom A.seeding cut extract z.1.1.1 z.2.2 z.1.1.2 = some w ∧
          Relation z.1.1.1 w] ≤ bound Q) :
    A.KnowledgeSound Relation (cutExtractor A.seeding cut extract) fun Q ↦
      bound Q + ((Q + fsVerifierCalls n * 2 ^ 30 : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 508 := by
  intro adversary Q hQ
  have h1 := congrArg (fun mx ↦ Pr{let z ← mx}[CutBreaks A.seeding cut extract Relation z])
    (A.map_knowledgeExperiment adversary)
  simp only [prEvent_map] at h1
  refine (le_of_eq h1).trans ?_
  obtain ⟨Ad, hAd, hle⟩ := Rpm.rpmRunLogged_le_det hQ A.verifierCalls
    (CutBreaks A.seeding cut extract Relation)
  refine hle.trans ?_
  rw [(Rpm.detRunLogged_evalDistEq Ad A.verifierCalls).prEvent_eq, Rpm.gameG]
  obtain ⟨h2, -⟩ := Common.keccak256_transfer2 (pure ()) (fun _ ↦ Rpm.advR Ad)
    (fun _ z ↦ Rpm.postG A.verifierCalls z)
    (fun _ z ↦ Rpm.duplex_postG _ A.duplexVm_verifierCalls z)
    (Q + fsVerifierCalls n * 2 ^ 30)
    (Rpm.isWeightBound_gameG hAd (A.isWeightBound_verifierCalls hσ hres))
    (CutBreaks A.seeding cut extract Relation)
  refine h2.trans (add_le_add ((A.romGame_le cut extract Ad).trans ?_) le_rfl)
  obtain ⟨B, hB, hle'⟩ := Rpm.exists_det A.romVerifierPhase _ (Rpm.romAdv Ad) Q
    (Rpm.isWeightBound_romAdv hAd) ∅
  rw [← A.romExperiment_eq] at hle'
  exact hle'.trans (hrom B Q hB)

end Argument

end Snark

end

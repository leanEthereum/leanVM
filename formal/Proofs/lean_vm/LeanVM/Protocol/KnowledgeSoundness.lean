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

/-!
# The agreement-set knowledge extractor

The knowledge extractor (`LeanVM.transcriptExtractor`, `Protocol/KnowledgeSoundness.lean`) decodes
uniquely, on agreement sets the transcript pins down, rather than list-decoding level 0's word. This
section shows that it is correct with the opening's per-message errors and maps the proof. The idea
is scaraven's (github.com/scaraven), from the lvm2 write-up's "advice decoding" annex.

## The extractor

Notation is Annex B's (`doc/leanvm/body/b-polynomial-commitment-scheme.tex`): levels `i < M`, fold
rounds `j ≤ ℓ_i`, words `ω^(i,j)` (level `i`'s oracle folded by its first `j` challenges, each fold
`(1 + α)·ω[0] + α·ω[1]` on one lane variable, `ω^(i,ℓ_i) = w^(i)`), degree `d_i = 2^κ_i − 1`, the
level's threshold `A_i`, final polynomial `P^fin`.

For a polynomial tuple `U` and a word `ω` let `S(U, ω)` be the set of columns where they agree.
Define, for a level `i` and round `j ≥ 1`, the one-round step `Dec_{i,j}(U)`: the tuple of degree at
most `d_i` whose lanes agree with `ω^(i,j−1)`'s on all of `S(U, ω^(i,j))`, found by erasure decoding
(or nothing). At a level boundary, `Up_i(U)` is the polynomial of level `i−1`'s last round whose
message is `U`'s (`nextPred`, `upAt`). The extractor computes `T := P^fin`, then for `i = M−1` down
to `0`, `j = ℓ_i` down to `1`, `T := Dec_{i,j}(T)`, and `T := Up_i(T)` between levels; the last `T`
is a tuple of level 0, and its messages are the stack, run as a candidate execution
(`candidateExecutionIn`). Write `Back_{i,j}` for the composition of the remaining steps from round
`(i,j)`, so the output is `Back_{M−1,ℓ}(P^fin)`.

Each step decodes each lane from its values on a set of at least `A_i > d_i` columns: two tuples of
degree at most `d_i` agreeing on more than `d_i` columns are equal (`exact_unique`), and Newton
interpolation on the first `d_i + 1` columns of the set finds the tuple (`DescentT`).

## Correctness, with the opening's errors

Replace the opening's invariant (Annex B, proof of `thm:rbr`) by a **bad set** that is empty at the
start:

`Bad_(i,j) := { U ∈ lst^(i,j) : U satisfies (W^(i,j), σ^(i,j)) and Back_(i,j)(U) is not a member of
lst^(0,0) satisfying all input claims }`,

the invariant `(I'_(i,j))` being `Bad_(i,j) = ∅` (with the batching, OOD and query states as in
Annex B). At the start of the opening `Back` is the identity and `Bad` is empty by definition. Each
verifier message breaks the invariant with at most Annex B's probability, by the same events used
forwards:

* **Fold challenge `α` of round `(i,j)`.** Outside the lanes' exceptional sets (the MCA event of
  `thm:mca-johnson`, through `lem:fold-list`), every `U ∈ lst^(i,j)` is the fold of a tuple `(F, G)`
  agreeing with the halves of `ω^(i,j−1)` on all of `S(U, ω^(i,j))`, so `(F, G) ∈ lst^(i,j−1)` and
  `Dec_{i,j}(U) = (F, G)` by uniqueness. Outside the sumcheck's event (the round's quadratic meets
  the claim at two points at most), if `U` satisfies the new claim then `(F, G)` satisfies the old
  one. So `U ∈ Bad_(i,j)` gives `(F, G) ∈ Bad_(i,j−1) = ∅`. At most `2L + 2^m·mca` challenges escape
  (`card_foldEsc_le`), as in Annex B.
* **Query message and `λ_(i+1)`.** By OOD separation at most one message `g*` of `lst^(i+1,0)`
  answers `y_(i+1)`. Outside the batching event, a `U ∈ Bad_(i+1,0)` satisfies all `J_(i+1)` claims,
  so `g_U = g*` and `Up_(i+1)(U)` matches `c_(i,q)` at every query. If it agrees with `w^(i)` on
  fewer than `A_i` columns, every query landed in that set (probability `((A_i − 1)/n_i)^(t_i)`, for
  the one `g*` fixed before the queries); otherwise `Up_(i+1)(U) ∈ lst^(i,ℓ_i)` satisfies the
  residual claim, so it is in `Bad_(i,ℓ_i) = ∅`. Error as in Annex B.
* **Final query message and tail.** If `P^fin` agrees with `w^(M−1)` on at least `A_(M−1)` columns
  it is in the last list, and with the invariant `Back(P^fin)` satisfies the input claims unless
  `P^fin` violates the last claim, which the tail sumcheck catches (`2/|E|` a round). Otherwise the
  queries catch it.
* **Batching `λ_0`, OOD points.** Unchanged.

So, on an accepted proof outside the escape events, `C := Back(P^fin)` is a member of level 0's list satisfying every
input claim of the opening, the commitment's OOD claim among them, so `C` is the one candidate the commitment's OOD
answer leaves (`oodCands`). The front phases' doom is "`C*` is valid, or `C*` violates the current claims", which
holds at the root unconditionally and escapes exactly when the phase's doom does (a case split: validity of `C*` is
fixed once the OOD point is drawn). With it, `C` is a valid execution, and **the certificate's per-message errors are
the opening's**. The soundness of a program with such dooms applies unchanged to the verifier program that returns
`verdict && !Good(history)`, `Good` the noncomputable statement "`Back(P^fin)` read off the history is valid", with
these doom predicates, which hold at the root.

## Availability

The extractor reads only the adversary's queries; the extracted history of the soundness proof reads the final
cache, the verifier's queries included. The extractor needs every level's word and every fold
challenge:

* **Every level's root**: a fresh hash answer of the verifier equal to one of the at most `rootCap`
  roots the replay reads has probability `rootCap · 2^-256` per verifier query
  (`prEvent_logged2_roots_le`).
* **The seed**: if the adversary did not compute it, the seed's permutation entry is past its log
  (`seed_fresh`), and every permutation of the verifier's run after it (`skel_chainTo`): the
  extractor parses the proof without the sponge (`blindReplay`) and lifts every round, at the same
  error as below.
* **Every fold challenge**: without failure, the verifier's permutations are first logged in the
  order it makes them (a permutation entry whose answer's capacity an input carries comes before it,
  `lt_of_cap`, so the replay's inputs form a chain, `ChainTo`, `skel_chainTo`), so once one of them
  is past the adversary's log, so is every later one. The extractor replays the cut verifier on the
  adversary's answers up to that point and reads the proof's later absorbed items at their fixed
  offsets, the Merkle openings being read from the proof's end (`replayUpToS`): its trace is the
  true one but in the rounds it does not know (`replayUpToS_spec`, `replayUpToS_cut`). Past the
  stuck point it does not decode a round but lifts: the tuple whose `1` half is the next round's
  tuple and whose `0` half is zero (`liftT`, `descendTraceL`). The true decoded tuple folds to the
  next one at the round's fresh challenges; if its `0` half is not zero, at most one pair `(α, β)`
  does so (`foldT_challenge_unique`), and the round's list is fixed before its challenges, so a
  uniform `α` after the `7`-bit grind is bad with probability at most `|lst|·2^-135`, a fresh `β`
  with `|lst|·2^-128` (`BadPair`, `card_badAlpha_le`, `card_badBeta_le`). Outside those events the
  lifted descent is the true descent (`descendTraceL_eq`), in all at most `liftError = 4938·2^-135 +
  296·2^-128` (`prEvent_logged2_noBadOK_le`, `Whir.Params.roundListSum_le`).

`lean_vm`'s error for the agreement-set extractor, `soundnessErrorAS`, adds these terms, and fits
the end statement's bound (`soundnessRpmAS_le_statement`, `LeanVMSoundAS.lean`).

## In Lean

* **The opening** (`Protocol/Whir/Sound/`): the certificate with an acceptance predicate (`CertG`,
  `romSound_logG`, `romSound_of_impG`, `Spec.toCertG`), the invariant relativised (`TViol` with a
  predicate, `pullT` through near tuples at the round's threshold, `card_foldBadR_le`, `nextPred`
  across levels, `lvl0Pred` at level 0), the ghost opening (`whirLevelsG`, `verifyWhirG`,
  `verifyStackedOpeningG`) returning a `WhirTrace` with postcondition `traceGood`, and the descent
  over any near-tuple decoder (`Whir.Sound.Descent`: `descendTrace`, `descendTrace_of_traceGood`) at
  the deployed thresholds (`Whir.Params.DescentCheck`).
* **The assembly** (`EndToEnd/Sound/`): the ghost verifier (`leanVmProgramG`), `leanVmCert` a
  `CertG` with `GoodRun`, the end theorem through `doomed_of_not_extracted`; the cut ghost verifier
  at the final polynomial and its run (`Whir.Sound.Cut`, `CutXrun`: `xcut_leanVmProgramG`).
* **The replay and availability** (`Compile.Rom.Replay`, `Compile.Rom.Chain`,
  `EndToEnd.Sound.ReplayUpTo`): the cut verifier's replay returns the ghost verifier's value at a
  state whose roots hold the history's commitments (`replayU_cut`), the replay up to the stuck point
  agrees with it on the known rounds (`replayUpToS_cut`), and the bounds above. The lift is
  `Whir.Sound.Lift`.
* **The error terms** (`EndToEnd/Sound/`): targets the log determines and their fresh hits
  (`Targets`: `prEvent_logged2_targetsOn_le`, `prEvent_logged2_grindTargetsOn_le`), the targets at a
  skeleton's challenges (`SkelTargets`: `skTarget`, `hitPast_of_skTarget`), the bad rounds of a trace
  (`RoundBad`: `card_roundBadA_le`, `card_roundBadB_le`) and the lifted rounds (`NoBadProb`:
  `prEvent_logged2_noBadOK_le`), with the rounds' lists per shape (`Whir.Params.Slack`: `roundListSum_le`).
* **The extractor and its knowledge soundness**: over any near-tuple decoder
  (`EndToEnd.Sound.AgreementExtractor`: `extractAS`, `extractAS_valid`), in the random-oracle model
  (`LeanVMSoundAS`: `knowledgeSoundnessRomAS`) and the random-permutation model (`Rpm.ExtractF`,
  `LeanVMRpmAS`: the transcript's forward answers the simulator took from `F`, `fwdF0`, are exactly
  the transfer's cached answers, `cacheF_fwdF0`, so both games give the extractor the same answers).
* **The computable extractors**, each equal to the previous one: over values (`DescentV`,
  `EndToEnd.Sound.ExtractorC`: `stackV`), over the verifier's skeleton, which the announced layout
  and rate fix (`SkelDecode`, `SkelFull`: `skel_veBodyCut`, `dec_leanVmProgramCut`), and the cost
  machine's form: the transcript's first forward answers indexed (`Extraction.AS.Fast.Forward`),
  Keccak-256 through them (`Extraction.AS.Fast.HashIndex`), erasure decoding by Newton interpolation
  on the first `d + 1` columns of the agreement set (`Whir.Sound.Newton`, `NewtonK`), the descent
  over arrays with the next level's message by the additive NTT (`DescentT`, `DescentC`, `StackA`),
  the decoders on events' values (`SkelPairs`) and the lite layout (`Extraction.AS.Lite`), up to
  `Extraction.AS.extractML`. `LeanVM.knowledgeSoundness_holds_vcv` composes the equalities once
  (`Protocol/KnowledgeSoundness.lean`).
* **The price** (`Ram/Price/Extractor/`): the extractor compiled to the statement's machine by
  `ram_compile` (`Ram/End/ExtractorProgram.lean`), with faster algorithms proved to compute the same
  function (`Protocol/Extraction/AS/Fast/`, `Protocol/Whir/Fast/`: `extractFL_eq`): the transcript's
  indexes as a dictionary in the machine's memory, each round's erasure decoding by additive FFTs,
  Keccak-f[1600] with tables. Every compiled function's price is bounded by a model (`fooM`),
  assembled through `LinkParts` (`LinkPartsInst.lean`) into `extractor_price_le`
  (`Ram/End/ExtractorFacts.lean`).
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
    (knowledgeSoundnessAS_holds Protocol.Whir.Sound.interpDecoder)

end

end LeanVM

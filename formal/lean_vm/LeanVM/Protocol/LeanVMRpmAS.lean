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
public import LeanVM.Ram.Tables.SpongeStore
import LeanVM.Protocol.ErrorBounds
import LeanVM.Protocol.Extraction.Extract
import Common.Linear
public import CompPoly.Fields.Binary.AdditiveNTT.NovelPolynomialBasis
public import Mathlib.Analysis.Complex.ExponentialBounds

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4 lanes4BytesEquiv transcriptPaths256
  transcriptGraphOn256 preimage256 forward256 keccak256ToLanesWith
  preimage256_transcriptGraphOn256_eq_some_iff DIGEST_LEN_256)

@[expose] public section

/-!
# leanVM in the random-permutation model, for the agreement-set extractor

`transcriptExtractorAS D`: the agreement-set extractor (`Sound.extractAS`, over the near-tuple
decoder `D`) on the store of the adversary's transcript's sponge graph (`transcriptGraph`, EthLib's
`transcriptGraphOn256` in the machine's dictionary): its preimages by digest and length
(`preimage256`), Keccak-256 and the permutation over its first forward answers (`forward256`).
`knowledgeSoundnessAS_holds`: it satisfies the end statement `KnowledgeSoundness`, with its bound
unchanged.

The proof uses EthLib's transfer (`Rpm.runAdversaryThen_le_rom`, `Rpm/Transfer.lean`). On each run
of the random-oracle adversary it gives, the transcript's paths are the cache's hash answers and
its first forward answers extend the cache's permutation answers: the store resolves each preimage
as the cache does (`graphPreimage_eq_preimage`), its Keccak-256 extends the cache's
(`graphHash_of_cache`), and the extractor is monotone in its hash and permutation answers
(`Sound.extractAS_mono`), so wherever the random-oracle extractor returns an execution, the
transcript's returns it too (`Rpm.romGame_leAS`). Then `knowledgeSoundnessRomAS`
and the transfer, within the statement's bound (`soundnessRpmAS_le_statement`).
-/

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Protocol.Whir.Sound
open LeanVM.Protocol.Compile.Rom (replayU_mono)
open OracleComp OracleSpec
open scoped ENNReal

/-- **The agreement-set extractor is monotone in its hash and permutation answers**: answers that
extend the ones it returned an execution on give the same execution. -/
theorem Protocol.EndToEnd.Sound.extractAS_mono (D : NearDecoder) {prog : LeanIsaProgram}
    {input : PublicInput} {H H' : Bytes → Option Lanes4} {pre : Lanes4 → ℕ → Option Bytes}
    {F F' : State → Option State}
    {π : Proof} {t : Execution prog}
    (h : Protocol.EndToEnd.Sound.extractAS D prog input H pre F π = some t)
    (hH : ∀ x d, H x = some d → H' x = some d)
    (hF : ∀ x y, F x = some y → F' x = some y) :
    Protocol.EndToEnd.Sound.extractAS D prog input H' pre F' π = some t := by
  unfold Protocol.EndToEnd.Sound.extractAS at h ⊢
  obtain ⟨seed, hseed, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, h⟩ := Option.bind_eq_some_iff.mp h
  have hseed' : (leanVmSeed (bytecodeWords prog) (EndToEnd.Complete.publicInputDigest input)).run
      H' F' = some seed := by
    rw [Protocol.EndToEnd.Sound.leanVmSeed_run_option] at hseed ⊢
    obtain ⟨d, hd, ht⟩ := Option.bind_eq_some_iff.mp hseed
    rw [hH _ _ hd, Option.bind_some]
    exact hF _ _ ht
  rw [hseed', Option.bind_some, replayU_mono hr hF, Option.bind_some]
  exact h

/-! ## The transcript's sponge graph

The extractor reads the transcript through EthLib's store of its sponge graph, in the machine's
dictionary (`Ram/Tables/SpongeStore.lean`), built once. -/

/-- **The store of the transcript's sponge graph**: EthLib's replay from the empty dictionary. -/
def transcriptGraph (T : PermutationTranscript) : Ram.Dict := transcriptGraphOn256 Ram.Dict.empty T

/-- The message of `len` bytes with the digest `d` that the store resolves, as a list of bytes. -/
def graphPreimage (g : Ram.Dict) (d : Lanes4) (len : ℕ) : Option Bytes :=
  (preimage256 g (lanes4BytesEquiv d) len).map (·.data.toList)

/-- Keccak-256 over the store's first forward answers. -/
def graphHash (g : Ram.Dict) (b : Bytes) : Option Lanes4 :=
  keccak256ToLanesWith (forward256 g) ⟨b.toArray⟩

/-- The store answers each permutation query with the transcript's first forward answer. -/
theorem forward256_transcriptGraph (T : PermutationTranscript) :
    forward256 (transcriptGraph T) = EthLib.Cryptography.Sponge.firstForward T :=
  funext (Ram.SpongeStore.forward256_dict T)

/-- **The agreement-set extractor on a transcript of permutation queries**: on the store of its
sponge graph, which resolves its Keccak-256 preimages and answers its first forward queries. -/
noncomputable def transcriptExtractorASWithHash (D : NearDecoder) (prog : LeanIsaProgram)
    (input : PublicInput) (T : PermutationTranscript) (proof : Proof) : Option (Execution prog) :=
  let g := transcriptGraph T
  Protocol.EndToEnd.Sound.extractAS D prog input (graphHash g) (graphPreimage g) (forward256 g)
    proof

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

/-- On cached hash answers that are exactly the transcript's paths, the store resolves each
digest and length to the unique cached preimage. -/
theorem graphPreimage_eq_preimage {T : PermutationTranscript} {cH : Bytes → Option Lanes4}
    (hT : ∀ (m : ByteArray) (d : Vector UInt8 DIGEST_LEN_256),
      (m, d) ∈ transcriptPaths256 T ↔ (cH m.data.toList).map lanes4BytesEquiv = some d) :
    graphPreimage (transcriptGraph T) =
      Extraction.preimage (Extraction.answerPairs cH (Extraction.supportKeys cH)) := by
  -- A message is on a path with a digest exactly when the cache answers it with that digest.
  have hmem : ∀ (x : Bytes) (d : Lanes4), ((⟨x.toArray⟩ : ByteArray),
      (lanes4BytesEquiv d : Vector UInt8 DIGEST_LEN_256)) ∈ transcriptPaths256 T ↔ cH x = some d := by
    intro x d
    refine (hT _ _).trans ?_
    show Option.map lanes4BytesEquiv (cH x.toArray.toList) = some (lanes4BytesEquiv d) ↔ _
    rw [List.toList_toArray]
    constructor
    · intro h
      obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp h
      rw [hc, lanes4BytesEquiv.injective e]
    · intro h
      rw [h]
      rfl
  -- The paths' messages cover the cache, so its support is finite.
  have hcov : Extraction.MerkleProofs.KeysCover cH
      ((transcriptPaths256 T).map (·.1.data.toList)) := fun x d hx ↦
    List.mem_map.mpr ⟨_, (hmem x d).mpr hx, List.toList_toArray⟩
  have hsup := Extraction.ExtractProofs.keysCover_supportKeys
    (Extraction.ExtractProofs.finite_of_keysCover hcov)
  funext d len
  apply Option.ext
  intro x
  rw [Extraction.MerkleProofs.preimage_eq_some_iff hsup, graphPreimage, Option.map_eq_some_iff]
  -- A byte array is the array of its list.
  have hba : ∀ m : ByteArray, (⟨m.data.toList.toArray⟩ : ByteArray) = m := by
    intro m
    cases m
    simp
  constructor
  · rintro ⟨m, hm, rfl⟩
    obtain ⟨hmd, hlen, huniq⟩ :=
      (preimage256_transcriptGraphOn256_eq_some_iff Ram.SpongeStore.get?_empty_dict T _ _ m).mp hm
    have hmd' : ((⟨m.data.toList.toArray⟩ : ByteArray),
        (lanes4BytesEquiv d : Vector UInt8 DIGEST_LEN_256)) ∈ transcriptPaths256 T := by
      rw [hba]
      exact hmd
    refine ⟨(hmem _ d).mp hmd', by rw [Array.length_toList]; exact hlen, fun y hy hylen ↦ ?_⟩
    have := huniq ⟨y.toArray⟩ ((hmem y d).mpr hy) (by show y.toArray.size = len; simpa using hylen)
    rw [← this]
  · rintro ⟨hx, hlen, huniq⟩
    refine ⟨⟨x.toArray⟩, (preimage256_transcriptGraphOn256_eq_some_iff
      Ram.SpongeStore.get?_empty_dict T _ _ _).mpr ⟨(hmem x d).mpr hx,
        by show x.toArray.size = len; simpa using hlen, fun m' hm' hlen' ↦ ?_⟩, List.toList_toArray⟩
    have hm'' : ((⟨m'.data.toList.toArray⟩ : ByteArray),
        (lanes4BytesEquiv d : Vector UInt8 DIGEST_LEN_256)) ∈ transcriptPaths256 T := by
      rw [hba]
      exact hm'
    rw [← huniq _ ((hmem _ d).mp hm'') (by rw [Array.length_toList]; exact hlen'), hba]

/-- Each cached hash on the transcript's paths is Keccak-256 over the store's first forward
answers. -/
theorem graphHash_of_cache {T : PermutationTranscript} {cH : Bytes → Option Lanes4}
    (hT : ∀ (m : ByteArray) (d : Vector UInt8 DIGEST_LEN_256),
      (m, d) ∈ transcriptPaths256 T ↔ (cH m.data.toList).map lanes4BytesEquiv = some d)
    {x : Bytes} {d : Lanes4} (hx : cH x = some d) : graphHash (transcriptGraph T) x = some d := by
  have hm : ((⟨x.toArray⟩ : ByteArray), (lanes4BytesEquiv d : Vector UInt8 DIGEST_LEN_256)) ∈
      transcriptPaths256 T := by
    refine (hT _ _).mpr ?_
    show Option.map lanes4BytesEquiv (cH x.toArray.toList) = _
    rw [List.toList_toArray, hx]
    rfl
  have h := EthLib.Cryptography.Hash.Keccak.keccak256With_firstForward_eq_of_mem_transcriptPaths256 hm
  rw [EthLib.Cryptography.Hash.Keccak.keccak256With, ← forward256_transcriptGraph] at h
  unfold graphHash
  obtain ⟨l, hl, e⟩ := Option.map_eq_some_iff.mp h
  rw [hl, lanes4BytesEquiv.injective e]

/-- **The random-oracle side of the transfer is bounded by the random-oracle experiment**, for the
agreement-set extractor. On each run of the adversary, the transcript's paths are the cache's hash
answers, and its first forward answers extend the cache's permutation answers, so wherever the
random-oracle extractor returns a valid execution, the transcript's returns it. -/
theorem romGame_leAS (D : NearDecoder)
    (A : OracleComp KeccakCalls ((ProgramAndInput × Proof) × PermutationTranscript))
    (hA : ∀ p ∈ support ((simulateQ KeccakCalls.randomOracle A).run ∅),
      (∀ (m : ByteArray) (d : Vector UInt8 DIGEST_LEN_256), (m, d) ∈ transcriptPaths256 p.1.2 ↔
        (p.2 (.inl m.data.toList)).map lanes4BytesEquiv = some d) ∧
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
  unfold transcriptExtractorASWithHash
  dsimp only
  rw [graphPreimage_eq_preimage (cH := fun x ↦ p.2 (.inl x)) hH, forward256_transcriptGraph]
  exact Protocol.EndToEnd.Sound.extractAS_mono D hte
    (fun _ _ hx ↦ graphHash_of_cache (cH := fun x ↦ p.2 (.inl x)) hH hx) hF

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

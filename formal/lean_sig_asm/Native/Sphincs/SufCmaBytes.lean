module

public import SphincsAsm.Statement.SufCmaBytes
public import Native.Sphincs.DecodeInj

/-!
# Byte-level SUF-CMA lift for leanSPHINCS

Proves `SphincsAsm.Statement.ByteSufCmaLift`: `Sphincs.LeanSphincsStronglyUnforgeable` implies
`SphincsAsm.Statement.ByteLeanSphincsStronglyUnforgeable` over raw `(32 B, 32 B, 7740 B)` byte
arrays, using the canonical encoder/decoder bijections (`decodePk_encodePk`, `decodeMsg_encodeMsg`,
`decodeSig_encodeSig`, and `decode*_inj`).
-/

public section

namespace Native.SphincsVerifier

open OracleComp OracleSpec _root_.Sphincs HashSig Common Common.SufCma SphincsAsm.Statement

private abbrev ByteAdvOracles := RandomPermutationOracles + (MsgBytes →ₒ Option SigBytes)
private abbrev StructAdvOracles := RandomPermutationOracles + (Message →ₒ Option Signature)

/-- Forward random-permutation/coin queries unchanged and translate byte-level signing queries
into structured signing queries using `decodeMsg` and `encodeSig`. -/
private def liftSignOracle : QueryImpl ByteAdvOracles (OracleComp StructAdvOracles)
  | .inl t => StructAdvOracles.query (.inl t)
  | .inr msgBytes => do
    let sigOpt ← StructAdvOracles.query (.inr (decodeMsg msgBytes.toList))
    return sigOpt.map encodeSig

/-- Wrap any byte-level SUF-CMA adversary into a structured-type SUF-CMA adversary. -/
private def liftAdversary
    (advB : PkBytes → OracleComp ByteAdvOracles ByteForgery)
    (pk : _root_.Sphincs.PublicKey) : OracleComp StructAdvOracles Forgery :=
  (fun f => ⟨decodeMsg f.message.toList, decodeSig f.signature.toList⟩) <$>
    simulateQ liftSignOracle (advB (encodePk pk))

private theorem queryCost_map {ι : Type} {spec : OracleSpec.{0, 0} ι} {α β : Type}
    (f : α → β) {oa : OracleComp spec α} {w : ι → ℕ} {Q : ℕ}
    (h : QueryCostAtMost oa w Q) :
    QueryCostAtMost (f <$> oa) w Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a =>
    change IsQueryBound (pure (f a)) Q _ _
    trivial
  | query_bind t k ih =>
    unfold QueryCostAtMost at h ⊢
    rw [isQueryBound_query_bind_iff] at h
    rw [map_bind, isQueryBound_query_bind_iff]
    exact ⟨h.1, fun u => ih u (h.2 u)⟩

private theorem queryCost_simulateQ_lift {α : Type} (oa : OracleComp ByteAdvOracles α)
    (wB : ByteAdvOracles.Domain → ℕ) (wS : StructAdvOracles.Domain → ℕ)
    (hL : ∀ t, wS (.inl t) = wB (.inl t))
    (hR : ∀ m, wS (.inr (decodeMsg m.toList)) = wB (.inr m))
    {Q : ℕ} (h : QueryCostAtMost oa wB Q) :
    QueryCostAtMost (simulateQ liftSignOracle oa) wS Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a =>
    change IsQueryBound (pure a) Q _ _
    trivial
  | query_bind t k ih =>
    unfold QueryCostAtMost at h ⊢
    rw [isQueryBound_query_bind_iff] at h
    cases t with
    | inl q =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, liftSignOracle]
      rw [isQueryBound_query_bind_iff, hL q]
      exact ⟨h.1, fun u => ih u (h.2 u)⟩
    | inr msgBytes =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, liftSignOracle, bind_assoc, pure_bind]
      rw [isQueryBound_query_bind_iff, hR msgBytes]
      exact ⟨h.1, fun sigOpt => ih (sigOpt.map encodeSig) (h.2 (sigOpt.map encodeSig))⟩

private theorem liftAdversary_permCost
    (advB : PkBytes → OracleComp ByteAdvOracles ByteForgery) {q : ℕ}
    (h : ∀ pkB, QueryCostAtMost (advB pkB) adversaryPermutationCost q) :
    ∀ pk, QueryCostAtMost (liftAdversary advB pk) adversaryPermutationCost q := by
  intro pk
  unfold liftAdversary
  exact queryCost_map _ (queryCost_simulateQ_lift (advB (encodePk pk)) adversaryPermutationCost
    adversaryPermutationCost (fun _ => rfl) (fun _ => rfl) (h (encodePk pk)))

private theorem liftAdversary_signCost
    (advB : PkBytes → OracleComp ByteAdvOracles ByteForgery) {N : ℕ}
    (h : ∀ pkB, QueryCostAtMost (advB pkB) signingRequestCost N) :
    ∀ pk, QueryCostAtMost (liftAdversary advB pk) signingRequestCost N := by
  intro pk
  unfold liftAdversary
  exact queryCost_map _ (queryCost_simulateQ_lift (advB (encodePk pk)) signingRequestCost
    signingRequestCost (fun _ => rfl) (fun _ => rfl) (h (encodePk pk)))

/-- Decode a byte-level signing log entry to the corresponding structured signing log entry. -/
private def decodeLogEntry (e : (t : (MsgBytes →ₒ Option SigBytes).Domain) × (MsgBytes →ₒ Option SigBytes).Range t) :
    (t : (Message →ₒ Option Signature).Domain) × (Message →ₒ Option Signature).Range t :=
  ⟨decodeMsg e.1.toList, e.2.map (fun sb => decodeSig sb.toList)⟩

private theorem signerReturned_map_iff (log : QueryLog (MsgBytes →ₒ Option SigBytes))
    (m : MsgBytes) (s : SigBytes) :
    SignerReturnedForgery id (log.map decodeLogEntry) (decodeMsg m.toList) (decodeSig s.toList) ↔
      SignerReturnedForgery id log m s := by
  constructor
  · rintro ⟨e', he', hm', hs'⟩
    rw [List.mem_map] at he'
    obtain ⟨e, he, rfl⟩ := he'
    refine ⟨e, he, ?_, ?_⟩
    · apply Vector.toList_inj.mp
      exact decodeMsg_inj (by simp) (by simp) hm'
    · cases h2 : e.2 with
      | none => simp [decodeLogEntry, h2] at hs'
      | some sb =>
        simp only [decodeLogEntry, h2, Option.map_some, Option.some.injEq] at hs'
        congr 1
        apply Vector.toList_inj.mp
        exact decodeSig_inj (by simp) (by simp) hs'
  · rintro ⟨e, he, hm, hs⟩
    refine ⟨decodeLogEntry e, List.mem_map_of_mem he, ?_, ?_⟩
    · simp only [decodeLogEntry, id] at hm ⊢
      rw [hm]
    · simp only [decodeLogEntry, hs, Option.map_some]

private theorem bind_congr' {m : Type → Type} [Bind m] {α β : Type}
    (x : m α) {f g : α → m β} (h : ∀ a, f a = g a) : (x >>= f) = (x >>= g) := by
  rw [funext h]

private theorem simulateQ_lift_log
    (signS : Message → OracleComp RandomPermutationOracles (Option Signature)) {α : Type}
    (oa : OracleComp ByteAdvOracles α) :
    (simulateQ
      (QueryImpl.ofLift RandomPermutationOracles
        (WriterT (QueryLog (Message →ₒ Option Signature)) (OracleComp RandomPermutationOracles)) +
       QueryImpl.withLogging (spec := Message →ₒ Option Signature) signS)
      (simulateQ liftSignOracle oa)).run =
    (fun p => (p.1, p.2.map decodeLogEntry)) <$>
      (simulateQ
        (QueryImpl.ofLift RandomPermutationOracles
          (WriterT (QueryLog (MsgBytes →ₒ Option SigBytes)) (OracleComp RandomPermutationOracles)) +
         QueryImpl.withLogging (spec := MsgBytes →ₒ Option SigBytes)
          (fun msgBytes => do
            let sigOpt ← signS (decodeMsg msgBytes.toList)
            pure (sigOpt.map encodeSig)))
        oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure a =>
    simp [WriterT.run_pure]
  | query_bind t k ih =>
    cases t with
    | inl q =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, liftSignOracle, WriterT.run_bind', QueryImpl.add_apply_inl, QueryImpl.ofLift_apply]
      have hL1 : (liftM (OracleSpec.query q : OracleQuery RandomPermutationOracles _) :
          WriterT (QueryLog (Message →ₒ Option Signature))
            (OracleComp RandomPermutationOracles) _).run =
          (·, ∅) <$> (liftM (OracleSpec.query q : OracleQuery RandomPermutationOracles _) :
            OracleComp RandomPermutationOracles _) := rfl
      have hL2 : (liftM (OracleSpec.query q : OracleQuery RandomPermutationOracles _) :
          WriterT (QueryLog (MsgBytes →ₒ Option SigBytes))
            (OracleComp RandomPermutationOracles) _).run =
          (·, ∅) <$> (liftM (OracleSpec.query q : OracleQuery RandomPermutationOracles _) :
            OracleComp RandomPermutationOracles _) := rfl
      rw [hL1, hL2]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,
        EmptyCollection.emptyCollection, Prod.map, id_eq, List.nil_append]
      refine bind_congr' _ fun u => ?_
      rw [ih u]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, Prod.map, id_eq]
    | inr msgBytes =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, liftSignOracle, bind_assoc, pure_bind, WriterT.run_bind',
        QueryImpl.add_apply_inr, QueryImpl.withLogging_apply, WriterT.run_tell]
      have hlift1 : ∀ {β : Type} (c : OracleComp RandomPermutationOracles β),
          (liftM c : WriterT (QueryLog (Message →ₒ Option Signature))
            (OracleComp RandomPermutationOracles) β).run = (·, ∅) <$> c := fun _ => rfl
      have hlift2 : ∀ {β : Type} (c : OracleComp RandomPermutationOracles β),
          (liftM c : WriterT (QueryLog (MsgBytes →ₒ Option SigBytes))
            (OracleComp RandomPermutationOracles) β).run = (·, ∅) <$> c := fun _ => rfl
      rw [hlift1, hlift2]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,
        EmptyCollection.emptyCollection, Prod.map, id_eq, List.nil_append]
      refine bind_congr' _ fun sigOpt => ?_
      rw [ih (sigOpt.map encodeSig)]
      have hdec : (sigOpt.map encodeSig).map (fun sb => decodeSig sb.toList) = sigOpt := by
        cases sigOpt with
        | none => rfl
        | some s => simp [decodeSig_encodeSig]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply,
        List.map_append, List.map_cons, List.map_nil, decodeLogEntry, hdec]

private theorem forgeryGame_lift_eq
    (sampleSeed : ProbComp MasterSeed)
    (keygen : MasterSeed → OracleComp RandomPermutationOracles (_root_.Sphincs.PublicKey × SecretKey))
    (signS : SecretKey → Message → OracleComp RandomPermutationOracles (Option Signature))
    (verifyS : _root_.Sphincs.PublicKey → Message → Signature → OracleComp RandomPermutationOracles Bool)
    (advB : PkBytes → OracleComp ByteAdvOracles ByteForgery) :
    forgeryGame
      { sampleSeed := sampleSeed
        generateKeys := fun seed => do
          let (pk, sk) ← keygen seed
          pure (encodePk pk, sk)
        sign := fun sk m => do
          let sigOpt ← signS sk (decodeMsg m.toList)
          pure (sigOpt.map encodeSig)
        verify := fun pkB f =>
          verifyS (decodePk pkB.toList) (decodeMsg f.message.toList) (decodeSig f.signature.toList)
        winningCondition := fun log f =>
          decide (¬ SignerReturnedForgery id log f.message f.signature) }
      advB =
    forgeryGame
      { sampleSeed := sampleSeed
        generateKeys := keygen
        sign := signS
        verify := fun pk f => verifyS pk f.message f.signature
        winningCondition := fun log f =>
          decide (¬ SignerReturnedForgery id log f.message f.signature) }
      (liftAdversary advB) := by
  unfold forgeryGame
  refine bind_congr' _ fun seed => ?_
  simp only [bind_assoc, pure_bind]
  refine bind_congr' _ fun p => ?_
  rcases p with ⟨pk, sk⟩
  unfold liftAdversary
  rw [simulateQ_map, WriterT.run_map', simulateQ_lift_log (signS sk) (advB (encodePk pk))]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  refine bind_congr' _ fun q => ?_
  rcases q with ⟨f, logB⟩
  simp only [Prod.map, id_eq]
  rw [decodePk_encodePk pk]
  have hwin :
      decide (¬ SignerReturnedForgery id (logB.map decodeLogEntry)
        (decodeMsg f.message.toList) (decodeSig f.signature.toList)) =
      decide (¬ SignerReturnedForgery id logB f.message f.signature) :=
    decide_eq_decide.mpr (not_congr (signerReturned_map_iff logB f.message f.signature))
  rw [hwin]

/-- Exact game equality: the byte-level SUF-CMA forgery game for any adversary `advB` equals the
structured SUF-CMA forgery game for `liftAdversary advB`. -/
private theorem forgeryGame_byte_eq_struct
    (advB : PkBytes → OracleComp ByteAdvOracles ByteForgery) :
    forgeryGame byteSufCmaScheme advB =
      forgeryGame RandomPermutationModel.sufCmaScheme (liftAdversary advB) :=
  forgeryGame_lift_eq
    sampleMasterSeed
    (KeyGenerationAndSigning.keygenFromSeed queryPermutation)
    (KeyGenerationAndSigning.sign queryPermutation)
    (Verification.verify queryPermutation)
    advB

/-- **Byte-level SUF-CMA lift**: `Sphincs.LeanSphincsStronglyUnforgeable` implies
`ByteLeanSphincsStronglyUnforgeable` with the exact same security parameters (`signatureLimit`,
`securitySlack`, `127` bits). -/
theorem byteLeanSphincsStronglyUnforgeable : ByteSufCmaLift := by
  intro hSufCma q advB hPerm hSign
  rw [forgeryGame_byte_eq_struct advB]
  exact hSufCma q (liftAdversary advB)
    (liftAdversary_permCost advB hPerm)
    (liftAdversary_signCost advB hSign)

end Native.SphincsVerifier

end

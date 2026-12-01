module

public import Statement.SufCma
public import EthLib.Cryptography.Proofs.SufCma.Permutation

/-!
# The statement's SUF-CMA game of an EthLib scheme is EthLib's

The statement's model is EthLib's: its oracles are coins and EthLib's `π` and `π⁻¹`, and a run is
EthLib's lazy random permutation from no pair. A scheme of the statement whose algorithms are an
EthLib scheme's is as secure as the EthLib scheme in EthLib's random-permutation model
(`stronglyUnforgeable_of_ethLib`). The signer must keep its key.

An adversary of the statement's game, its requests read as EthLib's (`requestOf`), is an adversary
of EthLib's game (`toEthLibAdversary`). The two games are one computation (`forgeryGame_eq_ethLib`),
and the adversary's bounds carry over.
-/

@[expose] public section

open OracleComp OracleSpec PFunctor.FreeM ENNReal
open EthLib.Cryptography.LazyPermutation (PermSpec)
open EthLib.Cryptography.Hash.Keccak (State)

namespace Common

/-- A bound on a `0/1` cost is a bound on the number of queries it counts. -/
theorem isQueryBoundP_of_queryCostAtMost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (p : ι → Prop) [DecidablePred p] (w : ι → ℕ) (hw : ∀ t, w t = if p t then 1 else 0)
    {oa : OracleComp spec α} {n : ℕ} (h : QueryCostAtMost oa w n) : IsQueryBoundP oa p n := by
  induction oa using OracleComp.inductionOn generalizing n with
  | pure x => trivial
  | query_bind t k ih =>
    have h' := (isQueryBound_query_bind_iff t k n _ _).1 h
    rw [isQueryBoundP_query_bind_iff]
    have hk := fun u ↦ ih u (h'.2 u)
    rw [hw t] at h' hk
    by_cases hp : p t
    · simp only [hp, ite_true] at h' hk ⊢
      exact ⟨Or.inr (by omega), hk⟩
    · simp only [hp, ite_false, Nat.sub_zero, not_false_eq_true, true_or, true_and] at h' hk ⊢
      exact hk

namespace EthLibGame

open Common.SufCma

variable {Seed PublicKey SecretKey Request Request' Message Signature Forgery : Type}

/-- The oracles of EthLib's game: coins, `π` and `π⁻¹`, and the signing oracle. -/
abbrev EthLibGameSpec (Request Signature : Type) :=
  RandomPermutationOracles + EthLib.Cryptography.SufCma.SigningSpec Request Signature

/-- The statement's adversary's queries as EthLib's: a coin, `π` and `π⁻¹` as they are, a request
read by `requestOf`. -/
def relabelQueries (requestOf : Request' → Request) :
    QueryImpl (RandomPermutationOracles + (Request' →ₒ Option Signature))
      (OracleComp (EthLibGameSpec Request Signature))
  | .inl t => liftM ((EthLibGameSpec Request Signature).query (.inl t))
  | .inr request => liftM ((EthLibGameSpec Request Signature).query (.inr (requestOf request)))

/-- A signing transcript of the statement as EthLib's: each request read by `requestOf`. -/
def relabelLog (requestOf : Request' → Request)
    (log : QueryLog (Request' →ₒ Option Signature)) :
    QueryLog (EthLib.Cryptography.SufCma.SigningSpec Request Signature) :=
  log.map fun entry => ⟨requestOf entry.1, entry.2⟩

/-- **The statement's adversary as EthLib's**: its requests read by `requestOf`, its forgery read
by `forgeryOf`. -/
def toEthLibAdversary (requestOf : Request' → Request)
    (forgeryOf : Forgery → EthLib.Cryptography.SufCma.Forgery Message Signature)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Request' →ₒ Option Signature)) Forgery) :
    EthLib.Cryptography.SufCma.Adversary (PermSpec State) Request Message PublicKey Signature :=
  ⟨fun pk ↦ forgeryOf <$> simulateQ (relabelQueries requestOf) (adversary pk)⟩

/-- The adversary's oracles in EthLib's game after key generation, the signer keeping its key. -/
noncomputable def phaseOraclesEthLib
    (signer : Request → OracleComp RandomPermutationOracles (Option Signature)) :
    QueryImpl (EthLibGameSpec Request Signature)
      (WriterT (QueryLog (EthLib.Cryptography.SufCma.SigningSpec Request Signature))
        (OracleComp RandomPermutationOracles)) :=
  QueryImpl.ofLift RandomPermutationOracles
    (WriterT (QueryLog (EthLib.Cryptography.SufCma.SigningSpec Request Signature))
      (OracleComp RandomPermutationOracles)) + QueryImpl.withLogging signer

/-- The adversary's oracles in the statement's game after key generation. -/
noncomputable def phaseOraclesStatement
    (signer : Request' → OracleComp RandomPermutationOracles (Option Signature)) :
    QueryImpl (RandomPermutationOracles + (Request' →ₒ Option Signature))
      (WriterT (QueryLog (Request' →ₒ Option Signature)) (OracleComp RandomPermutationOracles)) :=
  QueryImpl.ofLift RandomPermutationOracles
    (WriterT (QueryLog (Request' →ₒ Option Signature)) (OracleComp RandomPermutationOracles)) +
    QueryImpl.withLogging (spec := Request' →ₒ Option Signature) signer

section Phase

variable (requestOf : Request' → Request)
  (signer : Request → OracleComp RandomPermutationOracles (Option Signature))
  (signer' : Request' → OracleComp RandomPermutationOracles (Option Signature))

/-- One query of the statement's adversary, relabelled then answered in EthLib's game. -/
theorem run_simulateQ_phaseOraclesEthLib_relabelQueries
    (hsign : ∀ request, signer (requestOf request) = signer' request)
    (t : (RandomPermutationOracles + (Request' →ₒ Option Signature)).Domain) :
    (simulateQ (phaseOraclesEthLib signer) (relabelQueries requestOf t)).run =
      (fun x => (x.1, relabelLog requestOf x.2)) <$> (phaseOraclesStatement signer' t).run := by
  rcases t with t | request
  · simp only [relabelQueries, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      LawfulFunctor.id_map]
    -- A coin or a permutation call is answered as it is, and logs nothing.
    change (fun x => (x, ∅)) <$>
        (liftM (RandomPermutationOracles.query t) : OracleComp RandomPermutationOracles _) =
      (fun x => (x.1, relabelLog requestOf x.2)) <$> ((fun x => (x, ∅)) <$>
        (liftM (RandomPermutationOracles.query t) : OracleComp RandomPermutationOracles _))
    simp [relabelLog]
  · simp only [relabelQueries, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      LawfulFunctor.id_map]
    simp [phaseOraclesEthLib, phaseOraclesStatement, QueryImpl.withLogging_apply, hsign,
      relabelLog]

/-- The adversary's phase of the statement's game is that of EthLib's, its transcript relabelled. -/
theorem run_simulateQ_phaseOraclesEthLib
    (hsign : ∀ request, signer (requestOf request) = signer' request) {α : Type}
    (oa : OracleComp (RandomPermutationOracles + (Request' →ₒ Option Signature)) α) :
    (simulateQ (phaseOraclesEthLib signer) (simulateQ (relabelQueries requestOf) oa)).run =
      (fun x => (x.1, relabelLog requestOf x.2)) <$>
        (simulateQ (phaseOraclesStatement signer') oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp [relabelLog]
  | query_bind t k ih =>
    simp only [simulateQ_bind, OracleQuery.input_query,
      OracleQuery.cont_query, simulateQ_query, WriterT.run_bind', ih, Functor.map_map,
      bind_map_left]
    rw [run_simulateQ_phaseOraclesEthLib_relabelQueries requestOf signer signer' hsign t]
    simp [bind_map_left, Functor.map_map, Prod.map, relabelLog, List.map_append]

end Phase

variable [DecidableEq Message] [DecidableEq Signature]

/-- **A statement scheme that runs an EthLib scheme's algorithms.** Key generation, the signer and
the verifier of `scheme` are those of `scheme'`, a request of `scheme'` read by `requestOf`. The
signer keeps its key, and `scheme'` wins when `scheme` does on the forgery `forgeryOf` reads. -/
structure RunsEthLib
    (scheme : EthLib.Cryptography.SufCma.Scheme (PermSpec State) Request Message PublicKey
      SecretKey Signature)
    (scheme' : Scheme Seed PublicKey SecretKey Request' (Option Signature) Forgery)
    (requestOf : Request' → Request)
    (forgeryOf : Forgery → EthLib.Cryptography.SufCma.Forgery Message Signature) : Prop where
  /-- Key generation is the seed's, then the statement's key generation. -/
  keyGen : scheme.keyGen =
    (liftM scheme'.sampleSeed : OracleComp RandomPermutationOracles _) >>= scheme'.generateKeys
  /-- The signer keeps its key, and signs as the statement's. -/
  sign : ∀ secretKey,
    ∃ signer : Request → OracleComp RandomPermutationOracles (Option Signature),
    (∀ request, scheme.sign secretKey request = (fun s => (s, secretKey)) <$> signer request) ∧
    ∀ request, signer (requestOf request) = scheme'.sign secretKey request
  /-- The verifier is the statement's. -/
  verify : ∀ publicKey forgery,
    scheme.verify publicKey (forgeryOf forgery).message (forgeryOf forgery).signature =
      scheme'.verify publicKey forgery
  /-- The statement's win is EthLib's. -/
  winningCondition : ∀ log forgery, scheme'.winningCondition log forgery =
    decide (scheme.Admissible (relabelLog requestOf log) ∧
      ¬EthLib.Cryptography.SufCma.Returned scheme (relabelLog requestOf log) (forgeryOf forgery))

variable {scheme : EthLib.Cryptography.SufCma.Scheme (PermSpec State) Request Message PublicKey
    SecretKey Signature}
  {scheme' : Scheme Seed PublicKey SecretKey Request' (Option Signature) Forgery}
  {requestOf : Request' → Request}
  {forgeryOf : Forgery → EthLib.Cryptography.SufCma.Forgery Message Signature}

/-- The statement's game is EthLib's game of the relabelled adversary. -/
theorem forgeryGame_eq_ethLib (h : RunsEthLib scheme scheme' requestOf forgeryOf)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Request' →ₒ Option Signature)) Forgery) :
    forgeryGame scheme' adversary =
      EthLib.Cryptography.SufCma.game scheme (toEthLibAdversary requestOf forgeryOf adversary) := by
  unfold EthLib.Cryptography.SufCma.game
  rw [h.keyGen]
  unfold forgeryGame
  rw [bind_assoc]
  refine bind_congr fun seed => ?_
  refine bind_congr fun keys => ?_
  obtain ⟨pk, sk⟩ := keys
  obtain ⟨signer, hsign, hsign'⟩ := h.sign sk
  dsimp only
  rw [EthLib.Cryptography.SufCma.gameAfterKeys_of_sign_eq _ _ _ _ signer hsign]
  change (simulateQ (phaseOraclesStatement (scheme'.sign sk)) (adversary pk)).run >>= _ =
    (simulateQ (phaseOraclesEthLib signer) _).run >>= _
  have hmain : (toEthLibAdversary requestOf forgeryOf adversary).main pk =
      forgeryOf <$> simulateQ (relabelQueries requestOf) (adversary pk) := rfl
  rw [hmain, simulateQ_map, WriterT.run_map,
    run_simulateQ_phaseOraclesEthLib requestOf signer (scheme'.sign sk) hsign', Functor.map_map,
    bind_map_left]
  refine bind_congr fun x => ?_
  obtain ⟨forgery, log⟩ := x
  dsimp only
  unfold EthLib.Cryptography.SufCma.checkForgery
  rw [h.verify pk forgery]
  refine bind_congr fun verified => ?_
  rw [h.winningCondition]

omit [DecidableEq Message] [DecidableEq Signature] in
/-- **The adversary's permutation calls**: bounded in the statement's game, so in EthLib's. -/
theorem isQueryBoundP_toEthLibAdversary_hash
    {adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Request' →ₒ Option Signature)) Forgery}
    {pk : PublicKey} {q : ℕ} (hq : QueryCostAtMost (adversary pk) adversaryPermutationCost q) :
    IsQueryBoundP ((toEthLibAdversary requestOf forgeryOf adversary).main pk)
      (EthLib.Cryptography.SufCma.IsAdversaryHash (PermSpec State) Request Signature) q := by
  refine (isQueryBoundP_map_iff _ _ _).2 (IsQueryBoundP.simulateQ_of_step
    (p := SignatureAlg.IsHashQuery (hs := PermSpec State) (M := Request') (S := Option Signature))
    (isQueryBoundP_of_queryCostAtMost _ adversaryPermutationCost ?_ hq) ?_ ?_)
  · rintro ((n | (x | y)) | r) <;> rfl
  · rintro ((n | (x | y)) | r) hp <;> simp_all [relabelQueries, SignatureAlg.IsHashQuery]
  · rintro ((n | (x | y)) | r) hp <;> simp_all [relabelQueries, SignatureAlg.IsHashQuery]

omit [DecidableEq Message] [DecidableEq Signature] in
/-- **The adversary's signing requests**: bounded in the statement's game, so in EthLib's. -/
theorem isQueryBoundP_toEthLibAdversary_request
    {adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Request' →ₒ Option Signature)) Forgery}
    {pk : PublicKey} {n : ℕ} (hn : QueryCostAtMost (adversary pk) signingRequestCost n) :
    IsQueryBoundP ((toEthLibAdversary requestOf forgeryOf adversary).main pk)
      (EthLib.Cryptography.SufCma.IsAdversaryRequest (PermSpec State) Request Signature) n := by
  refine (isQueryBoundP_map_iff _ _ _).2 (IsQueryBoundP.simulateQ_of_step
    (p := SignatureAlg.IsSignQuery (hs := PermSpec State) (M := Request') (S := Option Signature))
    (isQueryBoundP_of_queryCostAtMost _ signingRequestCost ?_ hn) ?_ ?_)
  · rintro ((n | (x | y)) | r) <;> rfl
  · rintro ((n | (x | y)) | r) hp <;> simp_all [relabelQueries, SignatureAlg.IsSignQuery]
  · rintro ((n | (x | y)) | r) hp <;> simp_all [relabelQueries, SignatureAlg.IsSignQuery]

/-- **An EthLib bound is the statement's.** If the statement's scheme runs EthLib's scheme's
algorithms, EthLib's bound in its random-permutation model, at a slack at most `slack'`, is the
statement's bound, at the same signature limit and bits. -/
theorem stronglyUnforgeable_of_ethLib (h : RunsEthLib scheme scheme' requestOf forgeryOf)
    {maxSignings slack slack' bits : ℕ}
    (hEthLib : EthLib.Cryptography.SufCma.StronglyUnforgeable scheme
      (EthLib.Cryptography.SufCma.randomPermutationModel State) maxSignings slack bits)
    (hslack : slack ≤ slack') :
    StronglyUnforgeable scheme' maxSignings slack' bits := by
  intro q adversary hq hn
  -- The statement's run is EthLib's run in its random-permutation model.
  rw [forgeryGame_eq_ethLib h, runWithRandomPermutation,
    ← EthLib.Cryptography.SufCma.runIn_randomPermutationModel,
    ← EthLib.Cryptography.SufCma.advantage]
  refine (hEthLib q _ (fun pk => isQueryBoundP_toEthLibAdversary_hash (hq pk))
    (fun pk => isQueryBoundP_toEthLibAdversary_request (hn pk))).trans ?_
  gcongr

end EthLibGame

end Common

end

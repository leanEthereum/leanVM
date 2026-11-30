module

public import Common.EthLibModel
public import Statement.SufCma

/-!
# The statement's SUF-CMA game of an EthLib scheme is EthLib's

A scheme of the statement (`Common.SufCma.Scheme`) whose algorithms are an EthLib scheme's, its
queries answered by leanVM's oracles (`ethLibOracles`), is as secure as the EthLib scheme in
EthLib's random-permutation model (`stronglyUnforgeable_of_ethLib`). The signer must keep its key,
and a request must be the message it signs.

An adversary of the statement's game, its queries relabelled (`leanVmOracles`), is an adversary of
EthLib's game (`toEthLibAdversary`). The two games are one computation (`forgeryGame_eq_ethLib`),
so they have one law in leanVM's model, which is EthLib's (`EthLibModel.lean`). The adversary's
bounds carry over.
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

variable {Seed PublicKey SecretKey Message Signature Forgery : Type}

/-- The oracles of EthLib's game: coins, `π` and `π⁻¹`, and the signing oracle. -/
abbrev EthLibGameSpec (Message Signature : Type) :=
  (unifSpec + PermSpec State) + EthLib.Cryptography.SufCma.SigningSpec Message Signature

/-- The statement's adversary's oracles answered by EthLib's: a coin by a coin, `π` and `π⁻¹` at a
state by EthLib's at the same lanes, a signing request by EthLib's of the same message. -/
def leanVmOracles :
    QueryImpl (RandomPermutationOracles + (Message →ₒ Option Signature))
      (OracleComp (EthLibGameSpec Message Signature))
  | .inl (.inl n) => liftM ((EthLibGameSpec Message Signature).query (.inl (.inl n)))
  | .inl (.inr (.forward x)) => stateEquiv.symm <$>
      liftM ((EthLibGameSpec Message Signature).query (.inl (.inr (.inl (stateEquiv x)))))
  | .inl (.inr (.inverse y)) => stateEquiv.symm <$>
      liftM ((EthLibGameSpec Message Signature).query (.inl (.inr (.inr (stateEquiv y)))))
  | .inr message => liftM ((EthLibGameSpec Message Signature).query (.inr message))

/-- **The statement's adversary as EthLib's**: its queries answered by EthLib's oracles, its
forgery read by `forgeryOf`. -/
def toEthLibAdversary (forgeryOf : Forgery → EthLib.Cryptography.SufCma.Forgery Message Signature)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Forgery) :
    EthLib.Cryptography.SufCma.Adversary (PermSpec State) Message Message PublicKey Signature :=
  ⟨fun pk ↦ forgeryOf <$> simulateQ leanVmOracles (adversary pk)⟩

/-- The adversary's oracles in EthLib's game after key generation, the signer keeping its key. -/
noncomputable def phaseOraclesEthLib
    (signer : Message → OracleComp (unifSpec + PermSpec State) (Option Signature)) :
    QueryImpl (EthLibGameSpec Message Signature)
      (WriterT (QueryLog (EthLib.Cryptography.SufCma.SigningSpec Message Signature))
        (OracleComp (unifSpec + PermSpec State))) :=
  QueryImpl.ofLift (unifSpec + PermSpec State)
    (WriterT (QueryLog (EthLib.Cryptography.SufCma.SigningSpec Message Signature))
      (OracleComp (unifSpec + PermSpec State))) + QueryImpl.withLogging signer

/-- The adversary's oracles in the statement's game after key generation. -/
noncomputable def phaseOraclesStatement
    (signer : Message → OracleComp RandomPermutationOracles (Option Signature)) :
    QueryImpl (RandomPermutationOracles + (Message →ₒ Option Signature))
      (WriterT (QueryLog (Message →ₒ Option Signature)) (OracleComp RandomPermutationOracles)) :=
  QueryImpl.ofLift RandomPermutationOracles
    (WriterT (QueryLog (Message →ₒ Option Signature)) (OracleComp RandomPermutationOracles)) +
    QueryImpl.withLogging (spec := Message →ₒ Option Signature) signer

section Phase

variable (signer : Message → OracleComp (unifSpec + PermSpec State) (Option Signature))
  (signer' : Message → OracleComp RandomPermutationOracles (Option Signature))

/-- EthLib's adversary phase answers a coin or a permutation call, logging nothing. -/
theorem run_phaseOraclesEthLib_inl (q : (unifSpec + PermSpec State).Domain) :
    (phaseOraclesEthLib (Message := Message) (Signature := Signature) signer (.inl q)).run =
      (fun x => (x, ∅)) <$> (liftM ((unifSpec + PermSpec State).query q) :
        OracleComp (unifSpec + PermSpec State) _) := rfl

/-- The statement's adversary phase answers a coin or a permutation call, logging nothing. -/
theorem run_phaseOraclesStatement_inl (q : RandomPermutationOracles.Domain) :
    (phaseOraclesStatement (Message := Message) (Signature := Signature) signer' (.inl q)).run =
      (fun x => (x, ∅)) <$> (liftM (RandomPermutationOracles.query q) :
        OracleComp RandomPermutationOracles _) := rfl

/-- One query of the statement's adversary, answered by EthLib's oracles then leanVM's. -/
theorem simulateQ_ethLibOracles_query
    (hsign : ∀ message, simulateQ ethLibOracles (signer message) = signer' message)
    (t : (RandomPermutationOracles + (Message →ₒ Option Signature)).Domain) :
    simulateQ ethLibOracles (simulateQ (phaseOraclesEthLib signer) (leanVmOracles t)).run =
      (phaseOraclesStatement signer' t).run := by
  rcases t with (n | x | y) | message
  · simp only [leanVmOracles, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      LawfulFunctor.id_map]
    rw [run_phaseOraclesEthLib_inl, run_phaseOraclesStatement_inl]
    simp [ethLibOracles]
  · simp only [leanVmOracles, simulateQ_map, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, LawfulFunctor.id_map]
    rw [WriterT.run_map, run_phaseOraclesEthLib_inl, run_phaseOraclesStatement_inl]
    simp [ethLibOracles]
    rw [Equiv.symm_apply_apply]
  · simp only [leanVmOracles, simulateQ_map, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, LawfulFunctor.id_map]
    rw [WriterT.run_map, run_phaseOraclesEthLib_inl, run_phaseOraclesStatement_inl]
    simp [ethLibOracles]
    rw [Equiv.symm_apply_apply]
  · simp only [leanVmOracles, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
      LawfulFunctor.id_map]
    simp [phaseOraclesEthLib, phaseOraclesStatement, QueryImpl.withLogging_apply, hsign]

/-- The adversary's phase of the statement's game is that of EthLib's. -/
theorem simulateQ_ethLibOracles_phase
    (hsign : ∀ message, simulateQ ethLibOracles (signer message) = signer' message) {α : Type}
    (oa : OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) α) :
    simulateQ ethLibOracles
        (simulateQ (phaseOraclesEthLib signer) (simulateQ leanVmOracles oa)).run =
      (simulateQ (phaseOraclesStatement signer') oa).run := by
  induction oa using OracleComp.inductionOn with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, OracleQuery.input_query,
      OracleQuery.cont_query, simulateQ_query, WriterT.run_bind', simulateQ_map,
      ih, bind_map_left]
    rw [simulateQ_ethLibOracles_query signer signer' hsign t]

end Phase

/-- Coins pass through leanVM's answers to EthLib's oracles. -/
theorem simulateQ_ethLibOracles_liftM {α : Type} (oa : ProbComp α) :
    simulateQ ethLibOracles (liftM oa : OracleComp (unifSpec + PermSpec State) α) =
      (liftM oa : OracleComp RandomPermutationOracles α) := by
  rw [QueryImpl.simulateQ_liftM_eq_of_query _ (fun t => liftM (unifSpec.query t)) fun _ => rfl]
  rfl

variable [DecidableEq Message] [DecidableEq Signature]

/-- **A statement scheme that runs an EthLib scheme's algorithms.** Key generation, the signer and
the verifier of `scheme`, its queries answered by leanVM's oracles, are those of `scheme'`. The
signer keeps its key, a request is the message it signs, and `scheme'` wins when `scheme` does
on the forgery `forgeryOf` reads. -/
structure RunsEthLib
    (scheme : EthLib.Cryptography.SufCma.Scheme (PermSpec State) Message Message PublicKey
      SecretKey Signature)
    (scheme' : Scheme Seed PublicKey SecretKey Message (Option Signature) Forgery)
    (forgeryOf : Forgery → EthLib.Cryptography.SufCma.Forgery Message Signature) : Prop where
  /-- Key generation is the seed's, then the statement's key generation. -/
  keyGen : simulateQ ethLibOracles scheme.keyGen =
    (liftM scheme'.sampleSeed : OracleComp RandomPermutationOracles _) >>= scheme'.generateKeys
  /-- A request is the message it signs. -/
  message : ∀ request, scheme.message request = request
  /-- The signer keeps its key, and signs as the statement's. -/
  sign : ∀ secretKey,
    ∃ signer : Message → OracleComp (unifSpec + PermSpec State) (Option Signature),
    (∀ request, scheme.sign secretKey request = (fun s => (s, secretKey)) <$> signer request) ∧
    ∀ request, simulateQ ethLibOracles (signer request) = scheme'.sign secretKey request
  /-- The verifier is the statement's. -/
  verify : ∀ publicKey forgery, simulateQ ethLibOracles
    (scheme.verify publicKey (forgeryOf forgery).message (forgeryOf forgery).signature) =
      scheme'.verify publicKey forgery
  /-- The statement's win is EthLib's. -/
  winningCondition : ∀ log forgery, scheme'.winningCondition log forgery =
    decide (scheme.Admissible log ∧
      ¬EthLib.Cryptography.SufCma.Returned scheme log (forgeryOf forgery))

variable {scheme : EthLib.Cryptography.SufCma.Scheme (PermSpec State) Message Message PublicKey
    SecretKey Signature}
  {scheme' : Scheme Seed PublicKey SecretKey Message (Option Signature) Forgery}
  {forgeryOf : Forgery → EthLib.Cryptography.SufCma.Forgery Message Signature}

/-- The statement's game is EthLib's, as computations over the model's oracles. -/
theorem forgeryGame_eq_ethLib (h : RunsEthLib scheme scheme' forgeryOf)
    (adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Forgery) :
    forgeryGame scheme' adversary =
      simulateQ ethLibOracles
        (EthLib.Cryptography.SufCma.game scheme (toEthLibAdversary forgeryOf adversary)) := by
  unfold EthLib.Cryptography.SufCma.game
  rw [simulateQ_bind, h.keyGen]
  unfold forgeryGame
  rw [bind_assoc]
  refine bind_congr fun seed => ?_
  refine bind_congr fun keys => ?_
  obtain ⟨pk, sk⟩ := keys
  obtain ⟨signer, hsign, hsign'⟩ := h.sign sk
  dsimp only
  rw [EthLib.Cryptography.SufCma.gameAfterKeys_of_sign_eq _ _ _ _ signer hsign, simulateQ_bind]
  change (simulateQ (phaseOraclesStatement (scheme'.sign sk)) (adversary pk)).run >>= _ = _
  change _ = simulateQ ethLibOracles (simulateQ (phaseOraclesEthLib signer) _).run >>= _
  have hmain : (toEthLibAdversary forgeryOf adversary).main pk =
      forgeryOf <$> simulateQ leanVmOracles (adversary pk) := rfl
  rw [hmain, simulateQ_map, WriterT.run_map, simulateQ_map,
    simulateQ_ethLibOracles_phase signer (scheme'.sign sk) hsign', bind_map_left]
  refine bind_congr fun x => ?_
  obtain ⟨forgery, log⟩ := x
  dsimp only
  unfold EthLib.Cryptography.SufCma.checkForgery
  rw [simulateQ_bind, h.verify pk forgery]
  refine bind_congr fun verified => ?_
  rw [simulateQ_pure, h.winningCondition]

omit [DecidableEq Message] [DecidableEq Signature] in
/-- **The adversary's permutation calls**: bounded in the statement's game, so in EthLib's. -/
theorem isQueryBoundP_toEthLibAdversary_hash
    {adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Forgery}
    {pk : PublicKey} {q : ℕ} (hq : QueryCostAtMost (adversary pk) adversaryPermutationCost q) :
    IsQueryBoundP ((toEthLibAdversary forgeryOf adversary).main pk)
      (EthLib.Cryptography.SufCma.IsAdversaryHash (PermSpec State) Message Signature) q := by
  refine (isQueryBoundP_map_iff _ _ _).2 (IsQueryBoundP.simulateQ_of_step
    (p := SignatureAlg.IsHashQuery (hs := permutationOracleSpec LeanVM.Semantics.KeccakState)
      (M := Message) (S := Option Signature))
    (isQueryBoundP_of_queryCostAtMost _ adversaryPermutationCost ?_ hq) ?_ ?_)
  · rintro ((n | (x | y)) | r) <;> rfl
  · rintro ((n | (x | y)) | r) hp <;> simp_all [leanVmOracles, SignatureAlg.IsHashQuery]
  · rintro ((n | (x | y)) | r) hp <;> simp_all [leanVmOracles, SignatureAlg.IsHashQuery]

omit [DecidableEq Message] [DecidableEq Signature] in
/-- **The adversary's signing requests**: bounded in the statement's game, so in EthLib's. -/
theorem isQueryBoundP_toEthLibAdversary_request
    {adversary : PublicKey →
      OracleComp (RandomPermutationOracles + (Message →ₒ Option Signature)) Forgery}
    {pk : PublicKey} {n : ℕ} (hn : QueryCostAtMost (adversary pk) signingRequestCost n) :
    IsQueryBoundP ((toEthLibAdversary forgeryOf adversary).main pk)
      (EthLib.Cryptography.SufCma.IsAdversaryRequest (PermSpec State) Message Signature) n := by
  refine (isQueryBoundP_map_iff _ _ _).2 (IsQueryBoundP.simulateQ_of_step
    (p := SignatureAlg.IsSignQuery (hs := permutationOracleSpec LeanVM.Semantics.KeccakState)
      (M := Message) (S := Option Signature))
    (isQueryBoundP_of_queryCostAtMost _ signingRequestCost ?_ hn) ?_ ?_)
  · rintro ((n | (x | y)) | r) <;> rfl
  · rintro ((n | (x | y)) | r) hp <;> simp_all [leanVmOracles, SignatureAlg.IsSignQuery]
  · rintro ((n | (x | y)) | r) hp <;> simp_all [leanVmOracles, SignatureAlg.IsSignQuery]

/-- **An EthLib bound is the statement's.** If the statement's scheme runs EthLib's scheme's
algorithms, EthLib's bound in its random-permutation model, at a slack at most `slack'`, is the
statement's bound in leanVM's model, at the same signature limit and bits. -/
theorem stronglyUnforgeable_of_ethLib (h : RunsEthLib scheme scheme' forgeryOf)
    {maxSignings slack slack' bits : ℕ}
    (hEthLib : EthLib.Cryptography.SufCma.StronglyUnforgeable scheme
      (EthLib.Cryptography.SufCma.randomPermutationModel State) maxSignings slack bits)
    (hslack : slack ≤ slack') :
    StronglyUnforgeable scheme' maxSignings slack' bits := by
  intro q adversary hq hn
  -- The statement's game is EthLib's game of the relabelled adversary, run in EthLib's model.
  have hmodel := runWithRandomPermutation_simulateQ_ethLibOracles
    (EthLib.Cryptography.SufCma.game scheme (toEthLibAdversary forgeryOf adversary))
  rw [forgeryGame_eq_ethLib h, (EvalDistEq.of_evalDist_eq hmodel).prEvent_eq (fun b => b = true),
    ← EthLib.Cryptography.SufCma.advantage]
  refine (hEthLib q _ (fun pk => isQueryBoundP_toEthLibAdversary_hash (hq pk))
    (fun pk => isQueryBoundP_toEthLibAdversary_request (hn pk))).trans ?_
  gcongr

end EthLibGame

end Common

end

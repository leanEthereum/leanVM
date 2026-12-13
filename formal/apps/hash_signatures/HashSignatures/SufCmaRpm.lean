module

public import HashSignatures.SufCma
public import Common.Probability
public import HashSignatures.SchemeNaturality
public import HashSignatures.FreshTable

/-!
# The statement's SUF-CMA game is VCVio's

`HashSignatures/Statement/SufCma.lean` states the SUF-CMA game over the statement's computations (`Rpm.Free`):
the adversary a computation asking the model's queries and signing requests, the transcript a
`StateT` log, the seed from coins, the bound in `Rat`. `HashSignatures/SufCma.lean` is the same game in
VCVio, which the proofs of leanXMSS and leanSPHINCS prove. This module carries the second to the
first, once for every scheme (`Rpm.SufCma.stronglyUnforgeable_iff_vcv`):

* an adversary read in VCVio (`adversaryToOracleComp`) makes the same queries
  (`queryCostAtMost_adversary_iff`);
* its run with the statement's logging signer, read in VCVio, is its run with VCVio's logging
  oracle, the transcript's entries read as pairs (`toOracleComp_run_interp_answerAdversary`);
* a game that first samples a seed has the same distribution for seeds of the same distribution
  (`runWithRandomPermutation_liftM_bind`), the seed's coins read in VCVio being VCVio's
  (`toOracleComp_toComp`);
* the statement's uniform bytes, a coin each, are VCVio's (`uniformBytes_evalDistEq`);
* the bound `(q + slack) / 2^bits` in `Rat` is VCVio's `(q + slack) · 2^-bits` (`sufCmaBound_eq`);
* every adversary of VCVio's is one of the statement's read in VCVio
  (`forall_adversaryToOracleComp`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Rpm

namespace SufCma

variable {Seed PublicKey SecretKey SigningRequest SigningResponse Forgery : Type}

/-! ## An adversary read in VCVio -/

/-- The oracles of an adversary in VCVio: the model's, and the signing oracle. -/
abbrev AdversaryOracles (SigningRequest SigningResponse : Type) :=
  Common.RandomPermutationOracles + (SigningRequest →ₒ SigningResponse)

/-- **An adversary's query as VCVio's.** -/
def adversaryDomain : AdversaryQuery SigningRequest →
    (AdversaryOracles SigningRequest SigningResponse).Domain
  | .inl (.coin n) => .inl (.inl n)
  | .inl (.permutation (.forward x)) => .inl (.inr (.forward x))
  | .inl (.permutation (.inverse y)) => .inl (.inr (.inverse y))
  | .inr request => .inr request

/-- **An adversary's query asked of VCVio's oracles.** -/
def askAdversaryOracle : (q : AdversaryQuery SigningRequest) →
    OracleComp (AdversaryOracles SigningRequest SigningResponse) (q.Answer SigningResponse)
  | .inl (.coin n) =>
    liftM ((AdversaryOracles SigningRequest SigningResponse).query (.inl (.inl n)))
  | .inl (.permutation (.forward x)) =>
    liftM ((AdversaryOracles SigningRequest SigningResponse).query (.inl (.inr (.forward x))))
  | .inl (.permutation (.inverse y)) =>
    liftM ((AdversaryOracles SigningRequest SigningResponse).query (.inl (.inr (.inverse y))))
  | .inr request => liftM ((AdversaryOracles SigningRequest SigningResponse).query (.inr request))

/-- **An adversary's computation as VCVio's**: each query asked of VCVio's oracles. -/
def adversaryToOracleComp {α : Type}
    (c : Free (AdversaryQuery SigningRequest) (AdversaryQuery.Answer SigningResponse) α) :
    OracleComp (AdversaryOracles SigningRequest SigningResponse) α :=
  c.interp askAdversaryOracle

/-- **A computation of VCVio's adversary oracles as an adversary's**, the inverse of
`adversaryToOracleComp`. -/
def ofAdversaryOracleComp {α : Type} :
    OracleComp (AdversaryOracles SigningRequest SigningResponse) α →
      Free (AdversaryQuery SigningRequest) (AdversaryQuery.Answer SigningResponse) α
  | .pure a => .pure a
  | .liftBind (.inl (.inl n)) k => .query (.inl (.coin n)) fun r ↦ ofAdversaryOracleComp (k r)
  | .liftBind (.inl (.inr (.forward x))) k =>
    .query (.inl (.permutation (.forward x))) fun r ↦ ofAdversaryOracleComp (k r)
  | .liftBind (.inl (.inr (.inverse y))) k =>
    .query (.inl (.permutation (.inverse y))) fun r ↦ ofAdversaryOracleComp (k r)
  | .liftBind (.inr request) k => .query (.inr request) fun r ↦ ofAdversaryOracleComp (k r)

@[simp] theorem adversaryToOracleComp_ofAdversaryOracleComp {α : Type}
    (oa : OracleComp (AdversaryOracles SigningRequest SigningResponse) α) :
    adversaryToOracleComp (ofAdversaryOracleComp oa) = oa := by
  induction oa with
  | pure a => rfl
  | queryBind t k ih =>
    rcases t with ((n | x | y) | request) <;>
    · simp only [ofAdversaryOracleComp, adversaryToOracleComp, Free.interp_query,
        askAdversaryOracle] at ih ⊢
      simp only [ih]
      rfl

/-- **An adversary's query cost bound is VCVio's**, for the cost `cost` of VCVio's queries. -/
theorem queryCostAtMost_adversary_iff {α : Type}
    (cost : (AdversaryOracles SigningRequest SigningResponse).Domain → Nat)
    (c : Free (AdversaryQuery SigningRequest) (AdversaryQuery.Answer SigningResponse) α)
    (budget : Nat) :
    c.QueryCostAtMost (fun q ↦ cost (adversaryDomain q)) budget ↔
      Common.QueryCostAtMost (adversaryToOracleComp c) cost budget := by
  induction c generalizing budget with
  | pure a => exact iff_of_true trivial (isQueryBound_pure _ _ _ _)
  | query q k ih =>
    rcases q with ((n | x | y) | request) <;>
    · simp only [Free.QueryCostAtMost, adversaryToOracleComp, Free.interp_query, askAdversaryOracle,
        Common.QueryCostAtMost, isQueryBound_query_bind_iff, adversaryDomain]
      exact and_congr_right fun _ ↦ forall_congr' fun r ↦ ih r _

theorem adversaryPermutationCost_eq :
    (adversaryPermutationCost : AdversaryQuery SigningRequest → Nat) = fun q ↦
      Common.SufCma.adversaryPermutationCost
        (adversaryDomain (SigningResponse := SigningResponse) q) := by
  funext q
  rcases q with ((n | x | y) | request) <;> rfl

theorem signingRequestCost_eq :
    (signingRequestCost : AdversaryQuery SigningRequest → Nat) = fun q ↦
      Common.SufCma.signingRequestCost
        (adversaryDomain (SigningResponse := SigningResponse) q) := by
  funext q
  rcases q with ((n | x | y) | request) <;> rfl

/-! ## The logging signer -/

/-- A transcript entry of VCVio's log as a pair. -/
def logEntry
    (entry : (request : SigningRequest) × (SigningRequest →ₒ SigningResponse).Range request) :
    SigningRequest × SigningResponse :=
  (entry.1, entry.2)

/-- **The statement's logging signer is VCVio's logging oracle**: the adversary's run from the
transcript `log`, read in VCVio, is its run in VCVio with the logging oracle, the logged entries
read as pairs and appended to `log`. -/
theorem toOracleComp_run_interp_answerAdversary {α : Type}
    (scheme : Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (sign : SecretKey → SigningRequest → OracleComp Common.RandomPermutationOracles SigningResponse)
    (hsign : ∀ sk r, toOracleComp (scheme.sign sk r) = sign sk r) (secretKey : SecretKey) :
    ∀ (c : Free (AdversaryQuery SigningRequest) (AdversaryQuery.Answer SigningResponse) α)
      (log : SigningLog SigningRequest SigningResponse),
      toOracleComp ((c.interp (answerAdversary scheme secretKey)).run log) =
        (fun p ↦ (p.1, log ++ p.2.map logEntry)) <$>
          (simulateQ (QueryImpl.ofLift Common.RandomPermutationOracles
              (WriterT (QueryLog (SigningRequest →ₒ SigningResponse))
                (OracleComp Common.RandomPermutationOracles)) +
            QueryImpl.withLogging (spec := SigningRequest →ₒ SigningResponse) (sign secretKey))
            (adversaryToOracleComp c)).run
  | .pure a, log => by
    simp [adversaryToOracleComp]
    rfl
  | .query q k, log => by
    have ih := fun r log ↦
      toOracleComp_run_interp_answerAdversary scheme sign hsign secretKey (k r) log
    simp only [adversaryToOracleComp] at ih
    have hrun : ∀ t, (liftM (Common.RandomPermutationOracles.query t) : WriterT
        (QueryLog (SigningRequest →ₒ SigningResponse)) (OracleComp Common.RandomPermutationOracles)
        _).run = (·, ∅) <$> liftM (Common.RandomPermutationOracles.query t) := fun _ ↦ rfl
    have hlift : ∀ {β : Type} (x : OracleComp Common.RandomPermutationOracles β),
        (liftM x : WriterT (QueryLog (SigningRequest →ₒ SigningResponse))
          (OracleComp Common.RandomPermutationOracles) β).run = (·, ∅) <$> x := fun _ ↦ rfl
    have htell : ∀ w : QueryLog (SigningRequest →ₒ SigningResponse),
        (tell w : WriterT (QueryLog (SigningRequest →ₒ SigningResponse))
          (OracleComp Common.RandomPermutationOracles) Unit).run = pure ((), w) := fun _ ↦ rfl
    rcases q with (q | request)
    · rcases q with n | x | y <;>
      · simp only [adversaryToOracleComp, Free.interp_query, askAdversaryOracle, answerAdversary,
          StateT.run_bind, simulateQ_bind, StateT.run_lift, toOracleComp_bind, bind_assoc,
          pure_bind, simulateQ_spec_query, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply,
          WriterT.run_bind', hrun, map_bind, bind_map_left, ih, Functor.map_map]
        simp only [Prod.map_fst, Prod.map_snd, id_eq, List.empty_eq, List.nil_append]
        -- The two sides differ only in how their binds were elaborated.
        exact congrArg₂ (· >>= ·) rfl (funext fun _ ↦ rfl)
    · simp only [adversaryToOracleComp, Free.interp_query, askAdversaryOracle, answerAdversary,
        StateT.run_bind, simulateQ_bind, toOracleComp_bind, bind_assoc, pure_bind,
        simulateQ_spec_query, QueryImpl.add_apply_inr, WriterT.run_bind', map_bind, ih,
        Functor.map_map, QueryImpl.withLogging_apply]
      simp only [StateT.run, toOracleComp_map, hsign, hlift, htell, bind_map_left, pure_bind,
        Prod.map_fst, Prod.map_snd, id_eq, List.empty_eq, List.nil_append, List.append_assoc,
        List.map_cons, List.cons_append, logEntry]

/-! ## The seed -/

/-- Coins forwarded to VCVio's coins, in a state transformer, leave the state unchanged. -/
theorem run_simulateQ_liftCoins {σ α : Type} (s : ProbComp α) (state : σ) :
    (simulateQ (fun n : ℕ ↦ (liftM (unifSpec.query n : ProbComp (Fin (n + 1))) :
        StateT σ ProbComp (Fin (n + 1)))) s).run state = (·, state) <$> s := by
  induction s using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih => simp [ih]

/-- **A game that first samples `s` is run as `s`, then the rest's run.** -/
theorem runWithRandomPermutation_liftM_bind {α β : Type} (s : ProbComp α)
    (rest : α → OracleComp Common.RandomPermutationOracles β) :
    Common.runWithRandomPermutation (liftM s >>= rest) =
      s >>= fun a ↦ Common.runWithRandomPermutation (rest a) := by
  have h : simulateQ Common.lazyRandomPermutationOracles
      (liftM s : OracleComp Common.RandomPermutationOracles α) =
        simulateQ (fun n : ℕ ↦ (liftM (unifSpec.query n : ProbComp (Fin (n + 1))) :
          StateT (Common.PermutationEdges Common.KeccakState) ProbComp
            (Fin (n + 1)))) s := by
    rw [← OracleComp.liftComp_eq_liftM]
    exact QueryImpl.simulateQ_liftComp_left_eq_of_apply _ _ (fun _ ↦ rfl) s
  simp only [Common.runWithRandomPermutation, simulateQ_bind, StateT.run'_eq, StateT.run_bind, h,
    run_simulateQ_liftCoins, bind_map_left, map_bind]

/-- **Coins asked of the model, read in VCVio, are VCVio's coins.** -/
theorem toOracleComp_toComp {α : Type} (c : Coins α) :
    toOracleComp c.toComp = liftM c.toProbComp := by
  induction c with
  | pure a => rfl
  | query n k ih =>
    simp only [Coins.toComp, Free.interp_query, toOracleComp_bind] at ih ⊢
    simp only [ih, Coins.toProbComp_query, liftM_bind]
    rfl

/-- A byte from a coin of `255`. -/
theorem byteOfCoin_bijective : Function.Bijective fun i : Fin (255 + 1) ↦ UInt8.ofNat i.val := by
  refine ⟨fun i i' h ↦ Fin.ext ?_, fun y ↦ ⟨⟨y.toNat, y.toNat_lt⟩, UInt8.ofNat_toNat⟩⟩
  simpa only [UInt8.ofNat_finVal, UInt8.toNat_ofFin] using congrArg UInt8.toNat h

/-- **A coin of `255` read as a byte is VCVio's uniform byte.** -/
theorem byteOfCoin_evalDistEq :
    (fun i : Fin (255 + 1) ↦ UInt8.ofNat i.val) <$> $[0..255] =ᵈ ($ᵗ UInt8 : ProbComp UInt8) := by
  refine EvalDistEq.trans ?_ (SampleableType.map_uniformSample_evalDistEq_of_bijective
    byteOfCoin_bijective)
  refine EvalDistEq.map ?_ _
  let : MeasurableSpace (Fin (255 + 1)) := ⊤
  exact EvalDistEq.of_evalDist_eq
    (by rw [ProbComp.evalDist_uniformFin, SampleableType.evalDist_uniformSample])

/-- `sequenceFin` of computations of the same distributions. -/
theorem sequenceFin_evalDistEq {α : Type} :
    ∀ {n : Nat} {c c' : Fin n → ProbComp α}, (∀ i, c i =ᵈ c' i) →
      HashSig.OverPermutation.sequenceFin c =ᵈ HashSig.OverPermutation.sequenceFin c'
  | 0, _, _, _ => .rfl
  | _ + 1, _, _, h => (h 0).bind fun _ ↦ (sequenceFin_evalDistEq fun i ↦ h i.succ).bind fun _ ↦ .rfl

/-- Core's `Vector.ofFnM` is `sequenceFin` read as a vector. -/
theorem ofFnM_eq_sequenceFin {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type} :
    ∀ {n : Nat} (c : Fin n → m α),
      Vector.ofFnM c = Vector.ofFn <$> HashSig.OverPermutation.sequenceFin c
  | 0, _ => by
    simp only [Vector.ofFnM_zero, HashSig.OverPermutation.sequenceFin, map_pure]
    exact congrArg pure (Vector.ext fun _ h ↦ absurd h (Nat.not_lt_zero _))
  | n + 1, c => by
    rw [Vector.ofFnM_succ', ofFnM_eq_sequenceFin fun i ↦ c i.succ]
    simp only [HashSig.OverPermutation.sequenceFin, map_bind, bind_map_left, map_pure]
    refine bind_congr fun a ↦ bind_congr fun t ↦ congrArg pure (Vector.ext fun i hi ↦ ?_)
    rcases i with _ | i <;> simp

/-- **The statement's `n` bytes, a coin each, are VCVio's uniform bytes.** -/
theorem uniformBytes_evalDistEq (n : Nat) :
    (HashSig.uniformBytes n).toProbComp =ᵈ ($ᵗ Vector UInt8 n : ProbComp (Vector UInt8 n)) := by
  rw [HashSig.uniformBytes, ofFnM_eq_sequenceFin, Coins.toProbComp_map,
    HashSig.OverPermutation.sequenceFin_natural (fun x ↦ Coins.toProbComp x) (fun _ ↦ rfl)
      (fun x f ↦ Free.interp_bind _ x f)]
  simp only [Coins.toProbComp_map, toProbComp_coin]
  refine EvalDistEq.trans ((sequenceFin_evalDistEq fun _ ↦ byteOfCoin_evalDistEq).map _) ?_
  refine EvalDistEq.trans ((Common.evalDist_sequenceFin_uniform n).map _) ?_
  exact SampleableType.map_uniformSample_evalDistEq_of_bijective
    (arrayVectorEquivFin UInt8 n).symm.bijective

/-! ## The game -/

section Game

variable (scheme : Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
  (schemeV : Common.SufCma.Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
  (hseed : scheme.sampleSeed.toProbComp =ᵈ schemeV.sampleSeed)
  (hkeys : ∀ seed, toOracleComp (scheme.generateKeys seed) = schemeV.generateKeys seed)
  (hsign : ∀ sk r, toOracleComp (scheme.sign sk r) = schemeV.sign sk r)
  (hverify : ∀ pk f, toOracleComp (scheme.verify pk f) = schemeV.verify pk f)
  (hwin : ∀ log f, scheme.winningCondition (log.map logEntry) f = schemeV.winningCondition log f)

include hkeys hsign hverify hwin in
/-- **The statement's game, read in VCVio, is VCVio's game** with the statement's seed and the
adversary read in VCVio, when each algorithm of the scheme, read in VCVio, is VCVio's scheme's. -/
theorem toOracleComp_forgeryGame
    (adversary : Adversary PublicKey SigningRequest SigningResponse Forgery) :
    toOracleComp (forgeryGame scheme adversary) =
      Common.SufCma.forgeryGame { schemeV with sampleSeed := scheme.sampleSeed.toProbComp }
        fun pk ↦ adversaryToOracleComp (adversary pk) := by
  unfold forgeryGame Common.SufCma.forgeryGame
  rw [toOracleComp_bind, toOracleComp_toComp]
  refine bind_congr fun seed ↦ ?_
  rw [toOracleComp_bind, hkeys]
  refine bind_congr fun keys ↦ ?_
  rw [toOracleComp_bind, toOracleComp_run_interp_answerAdversary scheme schemeV.sign hsign,
    bind_map_left]
  refine bind_congr fun outcome ↦ ?_
  simp only [toOracleComp_bind, hverify, toOracleComp_pure, List.nil_append, hwin]

include hseed hkeys hsign hverify hwin in
/-- **The statement's game, read in VCVio and run, is VCVio's game in distribution**, for the
adversary read in VCVio. -/
theorem run_forgeryGame_evalDistEq
    (adversary : Adversary PublicKey SigningRequest SigningResponse Forgery) :
    Common.runWithRandomPermutation (toOracleComp (forgeryGame scheme adversary)) =ᵈ
      Common.runWithRandomPermutation
        (Common.SufCma.forgeryGame schemeV fun pk ↦ adversaryToOracleComp (adversary pk)) := by
  rw [toOracleComp_forgeryGame scheme schemeV hkeys hsign hverify hwin]
  unfold Common.SufCma.forgeryGame
  rw [runWithRandomPermutation_liftM_bind, runWithRandomPermutation_liftM_bind]
  exact hseed.bind fun _ ↦ .rfl

/-- **Every adversary of VCVio's is one of the statement's, read in VCVio.** -/
theorem forall_adversaryToOracleComp {P : (PublicKey → OracleComp
      (AdversaryOracles SigningRequest SigningResponse) Forgery) → Prop} :
    (∀ adversary : Adversary PublicKey SigningRequest SigningResponse Forgery,
      P fun pk ↦ adversaryToOracleComp (adversary pk)) ↔ ∀ adversaryV, P adversaryV :=
  ⟨fun h adversaryV ↦ by
    simpa only [adversaryToOracleComp_ofAdversaryOracleComp] using
      h fun pk ↦ ofAdversaryOracleComp (adversaryV pk),
    fun h _ ↦ h _⟩

/-- The bound `(q + slack) / 2^bits` of `Rat` is VCVio's `(q + slack) · 2^-bits` of `ℝ≥0∞`. -/
theorem sufCmaBound_eq (q slack bits : Nat) :
    ENNReal.ofReal ((((q : Rat) + slack) / 2 ^ bits : Rat) : ℝ) =
      ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits := by
  rw [ofReal_ratCast_div_two_pow, ofReal_ratCast_add (by positivity) (by positivity),
    ofReal_ratCast_natCast, ofReal_ratCast_natCast]

include hseed hkeys hsign hverify hwin in
/-- **The statement's SUF-CMA security is VCVio's**, for a scheme whose algorithms, read in VCVio,
are those of a VCVio scheme, its seed of the same distribution and its winning condition the same
on the transcript read as pairs: the same statement in the two models. -/
theorem stronglyUnforgeable_iff_vcv (maxSignings slack bits : Nat) :
    StronglyUnforgeable scheme maxSignings slack bits ↔
      Common.SufCma.StronglyUnforgeable schemeV maxSignings slack bits := by
  refine forall_congr' fun q ↦ ?_
  rw [← forall_adversaryToOracleComp]
  refine forall_congr' fun adversary ↦ ?_
  rw [adversaryPermutationCost_eq (SigningResponse := SigningResponse),
    signingRequestCost_eq (SigningResponse := SigningResponse)]
  simp only [queryCostAtMost_adversary_iff]
  rw [Pr_run_le_iff _ _ (by positivity),
    (run_forgeryGame_evalDistEq scheme schemeV hseed hkeys hsign hverify hwin adversary).prEvent_eq,
    sufCmaBound_eq]

end Game

end SufCma

end Rpm

module

public import Common.SufCma
public import Common.Probability

/-!
# The statement's SUF-CMA game is VCVio's

`Statement/SufCma.lean` states the SUF-CMA game over the statement's computations (`Rpm.Comp`): the
adversary a computation asking the model's queries and signing requests, the transcript a `StateT`
log, the seed a coin, the bound in `Rat`. `Common/SufCma.lean` is the same game in VCVio, which the
proofs of leanXMSS and leanSPHINCS prove. This module carries the second to the first, once for
every scheme (`Rpm.SufCma.stronglyUnforgeable_of_vcv`):

* an adversary read in VCVio (`adversaryToOracleComp`) makes the same queries
  (`queryCostAtMost_adversary_iff`);
* its run with the statement's logging signer, read in VCVio, is its run with VCVio's logging oracle,
  the transcript's entries read as pairs (`toOracleComp_run_interp_answerAdversary`);
* a game that first samples a seed has the same distribution for seeds of the same distribution
  (`runWithRandomPermutation_liftM_bind`);
* the statement's seed `S_0`, a coin read as 256 bits, is VCVio's uniform seed
  (`toOracleComp_sampleMasterSeed`, `masterSeedCoins_evalDistEq`);
* the bound `(q + slack) / 2^bits` in `Rat` is VCVio's `(q + slack) · 2^-bits` (`sufCmaBound_eq`).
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
  | .inl (.forward x) => .inl (.inr (.forward x))
  | .inl (.inverse y) => .inl (.inr (.inverse y))
  | .inr request => .inr request

/-- **An adversary's query asked of VCVio's oracles.** -/
def askAdversaryOracle : (q : AdversaryQuery SigningRequest) →
    OracleComp (AdversaryOracles SigningRequest SigningResponse) (q.Answer SigningResponse)
  | .inl (.coin n) => liftM ((AdversaryOracles SigningRequest SigningResponse).query (.inl (.inl n)))
  | .inl (.forward x) =>
    liftM ((AdversaryOracles SigningRequest SigningResponse).query (.inl (.inr (.forward x))))
  | .inl (.inverse y) =>
    liftM ((AdversaryOracles SigningRequest SigningResponse).query (.inl (.inr (.inverse y))))
  | .inr request => liftM ((AdversaryOracles SigningRequest SigningResponse).query (.inr request))

/-- **An adversary's computation as VCVio's**: each query asked of VCVio's oracles. -/
def adversaryToOracleComp {α : Type}
    (c : Comp (AdversaryQuery SigningRequest) (AdversaryQuery.Answer SigningResponse) α) :
    OracleComp (AdversaryOracles SigningRequest SigningResponse) α :=
  c.interp askAdversaryOracle

/-- **A computation of VCVio's adversary oracles as an adversary's**, the inverse of
`adversaryToOracleComp`. -/
def ofAdversaryOracleComp {α : Type} :
    OracleComp (AdversaryOracles SigningRequest SigningResponse) α →
      Comp (AdversaryQuery SigningRequest) (AdversaryQuery.Answer SigningResponse) α
  | .pure a => .pure a
  | .liftBind (.inl (.inl n)) k => .query (.inl (.coin n)) fun r ↦ ofAdversaryOracleComp (k r)
  | .liftBind (.inl (.inr (.forward x))) k =>
    .query (.inl (.forward x)) fun r ↦ ofAdversaryOracleComp (k r)
  | .liftBind (.inl (.inr (.inverse y))) k =>
    .query (.inl (.inverse y)) fun r ↦ ofAdversaryOracleComp (k r)
  | .liftBind (.inr request) k => .query (.inr request) fun r ↦ ofAdversaryOracleComp (k r)

@[simp] theorem adversaryToOracleComp_ofAdversaryOracleComp {α : Type}
    (oa : OracleComp (AdversaryOracles SigningRequest SigningResponse) α) :
    adversaryToOracleComp (ofAdversaryOracleComp oa) = oa := by
  induction oa with
  | pure a => rfl
  | queryBind t k ih =>
    rcases t with ((n | x | y) | request) <;>
    · simp only [ofAdversaryOracleComp, adversaryToOracleComp, Comp.interp_query,
        askAdversaryOracle] at ih ⊢
      simp only [ih]
      rfl

/-- **An adversary's query cost bound is VCVio's**, for the cost `cost` of VCVio's queries. -/
theorem queryCostAtMost_adversary_iff {α : Type}
    (cost : (AdversaryOracles SigningRequest SigningResponse).Domain → Nat)
    (c : Comp (AdversaryQuery SigningRequest) (AdversaryQuery.Answer SigningResponse) α)
    (budget : Nat) :
    c.QueryCostAtMost (fun q ↦ cost (adversaryDomain q)) budget ↔
      Common.QueryCostAtMost (adversaryToOracleComp c) cost budget := by
  induction c generalizing budget with
  | pure a => exact iff_of_true trivial (isQueryBound_pure _ _ _ _)
  | query q k ih =>
    rcases q with ((n | x | y) | request) <;>
    · simp only [Comp.QueryCostAtMost, adversaryToOracleComp, Comp.interp_query, askAdversaryOracle,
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
      Common.SufCma.signingRequestCost (adversaryDomain (SigningResponse := SigningResponse) q) := by
  funext q
  rcases q with ((n | x | y) | request) <;> rfl

/-! ## The logging signer -/

/-- A transcript entry of VCVio's log as a pair. -/
def logEntry (entry : (request : SigningRequest) × (SigningRequest →ₒ SigningResponse).Range request) :
    SigningRequest × SigningResponse :=
  (entry.1, entry.2)

/-- **The statement's logging signer is VCVio's logging oracle**: the adversary's run from the
transcript `log`, read in VCVio, is its run in VCVio with the logging oracle, the logged entries
read as pairs and appended to `log`. -/
theorem toOracleComp_run_interp_answerAdversary {α : Type}
    (scheme : Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (sign : SecretKey → SigningRequest → OracleComp Common.RandomPermutationOracles SigningResponse)
    (hsign : ∀ sk r, toOracleComp (scheme.sign sk r) = sign sk r) (secretKey : SecretKey) :
    ∀ (c : Comp (AdversaryQuery SigningRequest) (AdversaryQuery.Answer SigningResponse) α)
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
    have ih := fun r log ↦ toOracleComp_run_interp_answerAdversary scheme sign hsign secretKey (k r) log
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
      · simp only [adversaryToOracleComp, Comp.interp_query, askAdversaryOracle, answerAdversary,
          StateT.run_bind, simulateQ_bind, StateT.run_lift, toOracleComp_bind, bind_assoc, pure_bind,
          simulateQ_spec_query, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply,
          WriterT.run_bind', hrun, map_bind, bind_map_left, ih, Functor.map_map]
        simp only [Prod.map_fst, Prod.map_snd, id_eq, List.empty_eq, List.nil_append]
        -- The two sides differ only in how their binds were elaborated.
        exact congrArg₂ (· >>= ·) rfl (funext fun _ ↦ rfl)
    · simp only [adversaryToOracleComp, Comp.interp_query, askAdversaryOracle, answerAdversary,
        StateT.run_bind, simulateQ_bind, toOracleComp_bind, bind_assoc, pure_bind,
        simulateQ_spec_query, QueryImpl.add_apply_inr, WriterT.run_bind', map_bind, ih,
        Functor.map_map, QueryImpl.withLogging_apply]
      simp only [StateT.run, toOracleComp_map, hsign, hlift, htell, bind_map_left, pure_bind, Prod.map_fst,
        Prod.map_snd, id_eq, List.empty_eq, List.nil_append, List.append_assoc, List.map_cons,
        List.cons_append, logEntry]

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
          StateT (Common.PermutationEdges LeanVM.Semantics.KeccakState) ProbComp (Fin (n + 1)))) s := by
    rw [← OracleComp.liftComp_eq_liftM]
    exact QueryImpl.simulateQ_liftComp_left_eq_of_apply _ _ (fun _ ↦ rfl) s
  simp only [Common.runWithRandomPermutation, simulateQ_bind, StateT.run'_eq, StateT.run_bind, h,
    run_simulateQ_liftCoins, bind_map_left, map_bind]

/-- The statement's seed `S_0` in VCVio: a coin over the `2^256` seeds, read as 256 bits. -/
noncomputable def masterSeedCoins : ProbComp HashSig.MasterSeed :=
  (fun i : Fin (HashSig.masterSeedCount - 1 + 1) ↦ BitVec.ofNat 256 i.val) <$>
    $[0..HashSig.masterSeedCount - 1]

theorem toOracleComp_sampleMasterSeed :
    toOracleComp HashSig.sampleMasterSeed = liftM masterSeedCoins := by
  simp [HashSig.sampleMasterSeed, masterSeedCoins, toOracleComp, askOracle, Comp.interp_map]
  rfl

/-- Reading the coin's `2^256` values as 256 bits is a bijection. -/
theorem masterSeedOfCoin_bijective :
    Function.Bijective fun i : Fin (HashSig.masterSeedCount - 1 + 1) ↦ BitVec.ofNat 256 i.val := by
  have hc : HashSig.masterSeedCount - 1 + 1 = 2 ^ 256 := rfl
  refine ⟨fun i i' h ↦ Fin.ext ?_, fun y ↦ ⟨⟨y.toNat, hc ▸ y.isLt⟩, BitVec.ofNat_toNat _ _⟩⟩
  have h' := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at h'
  rwa [Nat.mod_eq_of_lt (hc ▸ i.isLt), Nat.mod_eq_of_lt (hc ▸ i'.isLt)] at h'

/-- **The statement's seed is VCVio's uniform seed.** -/
theorem masterSeedCoins_evalDistEq : masterSeedCoins =ᵈ HashSig.uniformMasterSeed := by
  classical
  refine evalDistEq_iff_forall_prEvent_eq_output.mpr fun y ↦ ?_
  rw [masterSeedCoins, prEvent_map, ProbComp.prEvent_uniformFin, HashSig.uniformMasterSeed,
    SampleableType.prEvent_uniformSample_inst_irrel _ inferInstance,
    SampleableType.prEvent_uniformSample, ← Fintype.card_of_bijective masterSeedOfCoin_bijective]
  obtain ⟨i, hi⟩ := masterSeedOfCoin_bijective.2 y
  rw [Finset.card_eq_one.mpr ⟨i, Finset.ext fun i' ↦ ?_⟩, Finset.card_eq_one.mpr ⟨y, by ext; simp⟩]
  · simp
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ masterSeedOfCoin_bijective.1 (h.trans hi.symm), fun h ↦ h ▸ hi⟩

/-! ## The game -/

/-- **The statement's game, read in VCVio, is VCVio's game** with the seed `seedCoins` and the
adversary read in VCVio, when each algorithm of the scheme, read in VCVio, is VCVio's scheme's. -/
theorem toOracleComp_forgeryGame
    (scheme : Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (schemeV : Common.SufCma.Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (seedCoins : ProbComp Seed) (hseed : toOracleComp scheme.sampleSeed = liftM seedCoins)
    (hkeys : ∀ seed, toOracleComp (scheme.generateKeys seed) = schemeV.generateKeys seed)
    (hsign : ∀ sk r, toOracleComp (scheme.sign sk r) = schemeV.sign sk r)
    (hverify : ∀ pk f, toOracleComp (scheme.verify pk f) = schemeV.verify pk f)
    (hwin : ∀ log f, scheme.winningCondition (log.map logEntry) f = schemeV.winningCondition log f)
    (adversary : Adversary PublicKey SigningRequest SigningResponse Forgery) :
    toOracleComp (forgeryGame scheme adversary) =
      Common.SufCma.forgeryGame { schemeV with sampleSeed := seedCoins }
        fun pk ↦ adversaryToOracleComp (adversary pk) := by
  unfold forgeryGame Common.SufCma.forgeryGame
  rw [toOracleComp_bind, hseed]
  refine bind_congr fun seed ↦ ?_
  rw [toOracleComp_bind, hkeys]
  refine bind_congr fun keys ↦ ?_
  rw [toOracleComp_bind, toOracleComp_run_interp_answerAdversary scheme schemeV.sign hsign,
    bind_map_left]
  refine bind_congr fun outcome ↦ ?_
  simp only [toOracleComp_bind, hverify, toOracleComp_pure, List.nil_append, hwin]

/-- The bound `(q + slack) · 2^-bits` of `ℝ≥0∞` is the statement's `(q + slack) / 2^bits` of
`Rat`. -/
theorem sufCmaBound_eq (q slack bits : Nat) :
    ((q : ℝ≥0∞) + slack) * (2 : ℝ≥0∞)⁻¹ ^ bits =
      ENNReal.ofReal ((((q : Rat) + slack) / 2 ^ bits : Rat) : ℝ) := by
  push_cast
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, div_eq_mul_inv, ENNReal.inv_pow]

/-- **The statement's SUF-CMA security from VCVio's**: a scheme whose algorithms, read in VCVio, are
those of a VCVio scheme with as many bits of SUF-CMA security, its seed of the same distribution
and its winning condition the same on the transcript read as pairs, has them too. -/
theorem stronglyUnforgeable_of_vcv
    (scheme : Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (schemeV : Common.SufCma.Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (seedCoins : ProbComp Seed) (hseed : toOracleComp scheme.sampleSeed = liftM seedCoins)
    (hseedV : seedCoins =ᵈ schemeV.sampleSeed)
    (hkeys : ∀ seed, toOracleComp (scheme.generateKeys seed) = schemeV.generateKeys seed)
    (hsign : ∀ sk r, toOracleComp (scheme.sign sk r) = schemeV.sign sk r)
    (hverify : ∀ pk f, toOracleComp (scheme.verify pk f) = schemeV.verify pk f)
    (hwin : ∀ log f, scheme.winningCondition (log.map logEntry) f = schemeV.winningCondition log f)
    {maxSignings slack bits : Nat}
    (h : Common.SufCma.StronglyUnforgeable schemeV maxSignings slack bits) :
    StronglyUnforgeable scheme maxSignings slack bits := by
  intro q adversary hq hn
  have hq' := fun pk ↦ (queryCostAtMost_adversary_iff _ (adversary pk) q).mp
    (adversaryPermutationCost_eq (SigningResponse := SigningResponse) ▸ hq pk)
  have hn' := fun pk ↦ (queryCostAtMost_adversary_iff _ (adversary pk) maxSignings).mp
    (signingRequestCost_eq (SigningResponse := SigningResponse) ▸ hn pk)
  have hV := h q (fun pk ↦ adversaryToOracleComp (adversary pk)) hq' hn'
  have hgame : Common.runWithRandomPermutation (toOracleComp (forgeryGame scheme adversary)) =ᵈ
      Common.runWithRandomPermutation
        (Common.SufCma.forgeryGame schemeV fun pk ↦ adversaryToOracleComp (adversary pk)) := by
    rw [toOracleComp_forgeryGame scheme schemeV seedCoins hseed hkeys hsign hverify hwin]
    unfold Common.SufCma.forgeryGame
    rw [runWithRandomPermutation_liftM_bind, runWithRandomPermutation_liftM_bind]
    exact hseedV.bind fun _ ↦ .rfl
  rw [← hgame.prEvent_eq, ← Pr_run, sufCmaBound_eq, ENNReal.ofReal_le_ofReal_iff (by positivity)]
    at hV
  exact_mod_cast hV

/-- **VCVio's SUF-CMA security from the statement's**, under the hypotheses of
`stronglyUnforgeable_of_vcv`: every adversary of VCVio's is one of the statement's read in VCVio. -/
theorem stronglyUnforgeableVcv_of
    (scheme : Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (schemeV : Common.SufCma.Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (seedCoins : ProbComp Seed) (hseed : toOracleComp scheme.sampleSeed = liftM seedCoins)
    (hseedV : seedCoins =ᵈ schemeV.sampleSeed)
    (hkeys : ∀ seed, toOracleComp (scheme.generateKeys seed) = schemeV.generateKeys seed)
    (hsign : ∀ sk r, toOracleComp (scheme.sign sk r) = schemeV.sign sk r)
    (hverify : ∀ pk f, toOracleComp (scheme.verify pk f) = schemeV.verify pk f)
    (hwin : ∀ log f, scheme.winningCondition (log.map logEntry) f = schemeV.winningCondition log f)
    {maxSignings slack bits : Nat} (h : StronglyUnforgeable scheme maxSignings slack bits) :
    Common.SufCma.StronglyUnforgeable schemeV maxSignings slack bits := by
  intro q adversaryV hq hn
  let adversary : Adversary PublicKey SigningRequest SigningResponse Forgery :=
    fun pk ↦ ofAdversaryOracleComp (adversaryV pk)
  have hA : (fun pk ↦ adversaryToOracleComp (adversary pk)) = adversaryV :=
    funext fun pk ↦ adversaryToOracleComp_ofAdversaryOracleComp (adversaryV pk)
  have hq' : ∀ pk, (adversary pk).QueryCostAtMost adversaryPermutationCost q := fun pk ↦ by
    rw [adversaryPermutationCost_eq (SigningResponse := SigningResponse),
      queryCostAtMost_adversary_iff, adversaryToOracleComp_ofAdversaryOracleComp]
    exact hq pk
  have hn' : ∀ pk, (adversary pk).QueryCostAtMost signingRequestCost maxSignings := fun pk ↦ by
    rw [signingRequestCost_eq (SigningResponse := SigningResponse),
      queryCostAtMost_adversary_iff, adversaryToOracleComp_ofAdversaryOracleComp]
    exact hn pk
  have hS := h q adversary hq' hn'
  have hgame : Common.runWithRandomPermutation (toOracleComp (forgeryGame scheme adversary)) =ᵈ
      Common.runWithRandomPermutation
        (Common.SufCma.forgeryGame schemeV fun pk ↦ adversaryToOracleComp (adversary pk)) := by
    rw [toOracleComp_forgeryGame scheme schemeV seedCoins hseed hkeys hsign hverify hwin]
    unfold Common.SufCma.forgeryGame
    rw [runWithRandomPermutation_liftM_bind, runWithRandomPermutation_liftM_bind]
    exact hseedV.bind fun _ ↦ .rfl
  rw [← hA, ← hgame.prEvent_eq, ← Pr_run, sufCmaBound_eq,
    ENNReal.ofReal_le_ofReal_iff (by positivity)]
  exact_mod_cast hS

/-- **The statement's SUF-CMA security is VCVio's**, for a scheme read in VCVio as a VCVio scheme
(the hypotheses of `stronglyUnforgeable_of_vcv`): the same statement in the two models. -/
theorem stronglyUnforgeable_iff_vcv
    (scheme : Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (schemeV : Common.SufCma.Scheme Seed PublicKey SecretKey SigningRequest SigningResponse Forgery)
    (seedCoins : ProbComp Seed) (hseed : toOracleComp scheme.sampleSeed = liftM seedCoins)
    (hseedV : seedCoins =ᵈ schemeV.sampleSeed)
    (hkeys : ∀ seed, toOracleComp (scheme.generateKeys seed) = schemeV.generateKeys seed)
    (hsign : ∀ sk r, toOracleComp (scheme.sign sk r) = schemeV.sign sk r)
    (hverify : ∀ pk f, toOracleComp (scheme.verify pk f) = schemeV.verify pk f)
    (hwin : ∀ log f, scheme.winningCondition (log.map logEntry) f = schemeV.winningCondition log f)
    (maxSignings slack bits : Nat) :
    StronglyUnforgeable scheme maxSignings slack bits ↔
      Common.SufCma.StronglyUnforgeable schemeV maxSignings slack bits :=
  ⟨stronglyUnforgeableVcv_of scheme schemeV seedCoins hseed hseedV hkeys hsign hverify hwin,
    stronglyUnforgeable_of_vcv scheme schemeV seedCoins hseed hseedV hkeys hsign hverify hwin⟩

end SufCma

end Rpm

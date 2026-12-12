module

public import LeanSphincs.Proof.Reduction.InternalizeGame
public import LeanSphincs.Proof.GraphView.CountedGame

@[expose] public section

/-! The graph-view cost program of the deterministic-randomizer game: the randomizer base `R0` of a
message is the first `n` bytes of the entry of a table `rnd`, and its derivation is one tick. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.Det

variable [Params] [ShakeTable]

open Concrete Completeness Prefix HiddenGraph SeedCoupling GraphView

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000

/-- Randomizer-base derivation outputs (`R0`), by message. -/
abbrev RTable := Message → HashOutput

/-- One half of every randomizer output, by message: its first `n` bytes, or the bytes after them. -/
abbrev LTable := Message → Randomness

/-- The hash output whose first `n` bytes, read as a big-endian integer, are `low`, followed by the
first `32 - n` bytes of `high`. -/
def joinHalves (low high : Digest) : HashOutput :=
  BitVec.ofNat hashOutputBits (high.toNat * 2 ^ digestBits + (reverseBytes low).toNat)

/-- The low `256 - 8 n` bits of an upper half: those a hash output holds after its first `n` bytes. -/
def clipHigh (high : Randomness) : Randomness := upperHash (joinHalves 0 high)

omit [ShakeTable] in
theorem joinHalves_toNat (low high : Digest) :
    (joinHalves low high).toNat =
      (high.toNat * 2 ^ digestBits + (reverseBytes low).toNat) % 2 ^ 256 := by
  rw [joinHalves, BitVec.toNat_ofNat]
  rfl

omit [ShakeTable] in
private theorem low_of_join {D l h : Nat} (hc : D = 144) (hl : l < 2 ^ D) :
    (h * 2 ^ D + l) % 2 ^ 256 % 2 ^ D = l := by
  subst hc
  omega

omit [ShakeTable] in
private theorem high_of_join {D l h : Nat} (hc : D = 144) (hl : l < 2 ^ D) :
    (h * 2 ^ D + l) % 2 ^ 256 / 2 ^ D % 2 ^ D = h % 2 ^ (256 - D) := by
  subst hc
  simp only [Nat.reduceSub]
  omega

omit [ShakeTable] in
private theorem join_of_halves {D x : Nat} (hc : D = 144) (hx : x < 2 ^ 256) :
    (x / 2 ^ D % 2 ^ D * 2 ^ D + x % 2 ^ D) % 2 ^ 256 = x := by
  subst hc
  omega

omit [ShakeTable] in
private theorem join_of_clip {D l h : Nat} (hc : D = 144) :
    (h % 2 ^ (256 - D) * 2 ^ D + l) % 2 ^ 256 = (h * 2 ^ D + l) % 2 ^ 256 := by
  subst hc
  simp only [Nat.reduceSub]
  omega

omit [ShakeTable] in
private theorem clip_add {D h u : Nat} (hc : D = 144) :
    (h + u) % 2 ^ D % 2 ^ (256 - D) = u % 2 ^ (256 - D) ↔ h % 2 ^ (256 - D) = 0 := by
  subst hc
  simp only [Nat.reduceSub]
  omega

omit [ShakeTable] in
theorem clipHigh_toNat (high : Randomness) :
    (clipHigh high).toNat = high.toNat % 2 ^ (256 - digestBits) := by
  rw [clipHigh, SeedModel.upperHash_toNat, joinHalves_toNat]
  exact high_of_join digestBits_eq (reverseBytes (0 : Digest)).isLt

omit [ShakeTable] in
theorem truncateHashBE_joinHalves (low high : Digest) :
    truncateHashBE (joinHalves low high) = low := by
  have h : truncateHash (joinHalves low high) = reverseBytes low := by
    apply BitVec.eq_of_toNat_eq
    rw [SeedModel.truncateHash_toNat, joinHalves_toNat]
    exact low_of_join digestBits_eq (reverseBytes low).isLt
  rw [truncateHashBE_eq, h, reverseBytes_reverseBytes]

omit [ShakeTable] in
theorem upperHash_joinHalves (low high : Digest) :
    upperHash (joinHalves low high) = clipHigh high := by
  apply BitVec.eq_of_toNat_eq
  rw [clipHigh_toNat, SeedModel.upperHash_toNat, joinHalves_toNat]
  exact high_of_join digestBits_eq (reverseBytes low).isLt

omit [ShakeTable] in
theorem joinHalves_truncate (x : HashOutput) : joinHalves (truncateHashBE x) (upperHash x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [joinHalves_toNat, truncateHashBE_eq, reverseBytes_reverseBytes, SeedModel.truncateHash_toNat,
    SeedModel.upperHash_toNat]
  exact join_of_halves digestBits_eq x.isLt

omit [ShakeTable] in
theorem joinHalves_clipHigh (low high : Digest) :
    joinHalves low (clipHigh high) = joinHalves low high := by
  apply BitVec.eq_of_toNat_eq
  rw [joinHalves_toNat, joinHalves_toNat, clipHigh_toNat]
  exact join_of_clip digestBits_eq

omit [ShakeTable] in
theorem clipHigh_add_eq_iff (high other : Randomness) :
    clipHigh (high + other) = clipHigh other ↔ clipHigh high = 0 := by
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, clipHigh_toNat, clipHigh_toNat, clipHigh_toNat,
    BitVec.toNat_add, show (0 : Randomness).toNat = 0 from by simp]
  exact clip_add digestBits_eq

omit [ShakeTable] in
theorem clipHigh_upperHash (x : HashOutput) : clipHigh (upperHash x) = upperHash x := by
  have h := upperHash_joinHalves (truncateHashBE x) (upperHash x)
  rw [joinHalves_truncate] at h
  exact h.symm

def joinTable (lows highs : LTable) : RTable := fun message => joinHalves (lows message) (highs message)

omit [ShakeTable] in
theorem joinTable_update (lows highs : LTable) (message : Message) (low : Randomness) :
    joinTable (Function.update lows message low) highs =
      Function.update (joinTable lows highs) message (joinHalves low (highs message)) := by
  funext m
  by_cases h : m = message
  · subst h
    simp [joinTable]
  · simp [joinTable, Function.update_of_ne h]


/-- The deterministic signer in the graph view: one tick, the base read from the table, then the scan. -/
noncomputable def signCostDet (parameter : PublicParameter) (data : PublicData) (rnd : RTable)
    (message : Message) : OracleComp CostSpec (Option Signature) := do
  HiddenCost.tick 1
  signCostSourceLoop parameter data message digestAttemptLimit (truncateHashBE (rnd message))

noncomputable def costInteractionDet (parameter : PublicParameter) (data : PublicData) (rnd : RTable) :
    QueryImpl (OracleWorld + SigningSpec) (WriterT (QueryLog SigningSpec) (OracleComp CostSpec)) :=
  ordinaryCostSource.liftTarget (WriterT (QueryLog SigningSpec) (OracleComp CostSpec)) +
    QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp CostSpec)
      (fun message => signCostDet parameter data rnd message)

noncomputable def costRestDet (parameter : PublicParameter) (data : PublicData) (rnd : RTable)
    (adversary : Adversary) : OracleComp CostSpec Bool := do
  let pk : PublicKey := ⟨data.root, parameter⟩
  let (forgery, log) ← (simulateQ (costInteractionDet parameter data rnd) (adversary.main pk)).run
  let verified ← liftM (Concrete.verify pk forgery.message forgery.signature : OracleComp HashSpec Bool)
  return decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery) && verified

noncomputable def costGameDet (parameter : PublicParameter) (data : PublicData) (rnd : RTable)
    (adversary : Adversary) : OracleComp CostSpec Bool := do
  HiddenCost.tick Prefix.keygenHashCost
  costRestDet parameter data rnd adversary

/-- The deterministic signer from a scan of `attempts` trials starting at `start`. -/
def seededFrom (sk : Seeded.SecretKey) (message : Message) (attempts : Nat)
    (start : Randomness) : OracleComp HashSpec (Option Signature) := do
  let some (randomness, _) ← Seeded.signDigestLoop sk message attempts start | return none
  Seeded.finishSign sk message randomness

omit [ShakeTable] in
theorem eval_deriveRandomizer (f : QueryImpl HashSpec Id) (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) :
    evalWithAnswerFn f (deriveRandomizer prf parameter message : OracleComp HashSpec Randomness) =
      truncateHashBE (f (randomizerHashInput prf parameter message)) := by
  simp only [deriveRandomizer, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rfl

omit [ShakeTable] in
theorem hashCalls_deriveRandomizer (f : QueryImpl HashSpec Id) (prf : HashOutput)
    (parameter : PublicParameter) (message : Message) :
    hashCalls f (deriveRandomizer prf parameter message : OracleComp HashSpec Randomness) = 1 := by
  simp only [deriveRandomizer, hashCalls_bind, hashCalls_oracleHash, hashCalls_pure]

omit [ShakeTable] in
theorem eval_signAttempt (f : QueryImpl HashSpec Id) (sk : Seeded.SecretKey) (message : Message)
    (randomness : Randomness) :
    evalWithAnswerFn f (Seeded.signAttempt sk message randomness : OracleComp HashSpec (Option Index)) =
      if Landed (blockIndex (evalWithAnswerFn f
          (messageDigestCall sk.parameter sk.root message randomness : OracleComp HashSpec HashOutput)))
      then some (blockIndex (evalWithAnswerFn f
          (messageDigestCall sk.parameter sk.root message randomness : OracleComp HashSpec HashOutput)))
      else none := by
  simp only [Seeded.signAttempt, evalWithAnswerFn_bind]
  split <;> rfl

theorem fixed_signCostDetLoop (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (message : Message) (attempts : Nat) (start : Randomness) :
    simulateQ (fixedCostSource f table) (signCostSourceLoop parameter data message attempts start) =
      simulateQ (fixedWorldCost f) (liftM (seededFrom (Completeness.honestKey f seed parameter data.root prf) message attempts start) :
        OracleComp OracleWorld (Option Signature)) := by
  induction attempts generalizing start with
  | zero =>
      simp only [signCostSourceLoop, seededFrom, Seeded.signDigestLoop, pure_bind, simulateQ_pure,
        liftM_pure]
  | succ attempts ih =>
      have hX : seededFrom (Completeness.honestKey f seed parameter data.root prf) message (attempts + 1) start =
          (Seeded.signAttempt (Completeness.honestKey f seed parameter data.root prf) message start :
              OracleComp HashSpec (Option Index)) >>= fun result =>
                match result with
                | some _ => Seeded.finishSign (Completeness.honestKey f seed parameter data.root prf) message start
                | none => seededFrom (Completeness.honestKey f seed parameter data.root prf) message attempts (start + 1) := by
        simp only [seededFrom, Seeded.signDigestLoop, bind_assoc]
        refine bind_congr fun result => ?_
        cases result <;> simp
      rw [fixedWorldCost_lift_hash, hX]
      simp only [signCostSourceLoop, simulateQ_bind, fixedCostSource_lift_hash,
        fixedWorldCost_lift_hash]
      simp only [evalWithAnswerFn_bind, hashCalls_bind, hashCalls_signAttempt, eval_signAttempt,
        hashCalls_messageDigestCall]
      by_cases hland : Landed (blockIndex (evalWithAnswerFn f
        (messageDigestCall parameter data.root message start : OracleComp HashSpec HashOutput)))
      · have hland' : Landed (digestIndex (evalWithAnswerFn f
            (messageDigest parameter data.root message start : OracleComp HashSpec MessageDigest))) := by
          simpa only [messageDigest, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
            Completeness.eval_sequenceFin, digestIndex_truncate] using hland
        apply WriterT.ext
        simp only [WriterT.run_bind, WriterT.run_mk, ← PMF.monad_pure_eq_pure, pure_bind]
        simp only [hland, ↓reduceIte,
          finishCostSource_correct f parameter seed data table hdata htable message start hland' prf,
          fixedWorldCost_lift_hash, WriterT.run_mk, ← PMF.monad_pure_eq_pure, map_pure, ← ofAdd_add]
      · apply WriterT.ext
        simp only [WriterT.run_bind, WriterT.run_mk, ← PMF.monad_pure_eq_pure, pure_bind]
        simp only [hland, ↓reduceIte, ih, fixedWorldCost_lift_hash, WriterT.run_mk,
          ← PMF.monad_pure_eq_pure, map_pure, ← ofAdd_add]

theorem signCostDet_correct (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (rnd : RTable)
    (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (message : Message) :
    simulateQ (fixedCostSource f table) (signCostDet parameter data rnd message) =
      simulateQ (fixedWorldCost f) (liftM (Seeded.sign (Completeness.honestKey f seed parameter data.root prf) message :
        OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld (Option Signature)) := by
  have hX : (Seeded.sign (Completeness.honestKey f seed parameter data.root prf) message :
      OracleComp HashSpec (Option Signature)) =
      (deriveRandomizer prf parameter message : OracleComp HashSpec Randomness) >>= fun base =>
        seededFrom (Completeness.honestKey f seed parameter data.root prf) message digestAttemptLimit base := by
    rw [seededSign_eq]
    rfl
  rw [hX, fixedWorldCost_lift_hash]
  simp only [signCostDet, simulateQ_bind, fixedCostSource_tick,
    fixed_signCostDetLoop f parameter seed data table hdata htable prf, fixedWorldCost_lift_hash,
    evalWithAnswerFn_bind, hashCalls_bind, eval_deriveRandomizer, hashCalls_deriveRandomizer, hrnd]
  apply WriterT.ext
  simp only [WriterT.run_bind, WriterT.run_mk, AddWriterT.run_addTell,
    ← PMF.monad_pure_eq_pure, pure_bind, map_pure, ← ofAdd_add]

theorem fixedCostSource_interactionDet (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (rnd : RTable)
    (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message) :
    (fixedCostSource f table).writerTMapBase (costInteractionDet parameter data rnd) =
      (fixedWorldCost f).writerTMapBase
        (QueryImpl.ofLift OracleWorld
          (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) +
          signingOracle (Completeness.honestKey f seed parameter data.root prf)) := by
  funext request
  cases request with
  | inl request =>
      change ((fixedCostSource f table).writerTMapBase
        (ordinaryCostSource.liftTarget (WriterT (QueryLog SigningSpec) (OracleComp CostSpec)))) request = _
      rw [map_lift_query, fixedCostSource_ordinary]
      apply WriterT.ext
      change (fun value => (value, (∅ : QueryLog SigningSpec))) <$> fixedWorldCost f request =
        simulateQ (fixedWorldCost f) ((fun value => (value, (∅ : QueryLog SigningSpec))) <$>
          (liftM (OracleWorld.query request) : OracleComp OracleWorld _))
      rw [simulateQ_map, simulateQ_spec_query]
  | inr message =>
      change ((fixedCostSource f table).writerTMapBase
        (QueryImpl.withLogging (spec := SigningSpec) (m := OracleComp CostSpec)
          (fun message => signCostDet parameter data rnd message))) message =
        ((fixedWorldCost f).writerTMapBase (signingOracle (Completeness.honestKey f seed parameter data.root prf))) message
      rw [signingOracle, map_logging_query, map_logging_query]
      have hsign : (fun message => simulateQ (fixedCostSource f table)
          (signCostDet parameter data rnd message)) =
          (fun message => simulateQ (fixedWorldCost f)
            (liftM (Seeded.sign (Completeness.honestKey f seed parameter data.root prf) message :
              OracleComp HashSpec (Option Signature)) : OracleComp OracleWorld (Option Signature))) := by
        funext message
        exact signCostDet_correct f parameter seed data table hdata htable prf rnd hrnd message
      exact congrArg (fun impl : QueryImpl SigningSpec (AddWriterT Nat PMF) =>
        impl.withLogging message) hsign

theorem fixedCostSource_restDet (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (prf : HashOutput) (rnd : RTable)
    (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (adversary : Adversary) :
    simulateQ (fixedCostSource f table) (costRestDet parameter data rnd adversary) =
      simulateQ (fixedWorldCost f) (do
        let pk : PublicKey := ⟨data.root, parameter⟩
        let (forgery, log) ← (simulateQ (QueryImpl.ofLift OracleWorld
          (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) +
          signingOracle (Completeness.honestKey f seed parameter data.root prf)) (adversary.main pk)).run
        let verified ← liftM (Concrete.verify pk forgery.message forgery.signature : OracleComp HashSpec Bool)
        return decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery) && verified) := by
  simp only [costRestDet, simulateQ_bind, simulateQ_pure, QueryImpl.simulateQ_writerTMapBase_run,
    fixedCostSource_interactionDet f parameter seed data table hdata htable prf rnd hrnd, fixedCostSource_lift_hash]

/-- Fixed-oracle equality for the complete deterministic game, with its original hash budget. -/
theorem costGameDet_correct (f : QueryImpl HashSpec Id) (parameter : PublicParameter)
    (seed : MasterSeed) (data : PublicData) (table : HiddenGraph.Table)
    (hdata : DataCorrect f parameter seed data) (htable : CoordinatesCorrect f parameter seed table)
    (hparameter : keyParameter (ShakeTable.fn (keygenHashInput keyTag .keys seed)) = parameter)
    (prf : HashOutput) (hprf : keyPrf (ShakeTable.fn (keygenHashInput keyTag .keys seed)) = prf)
    (rnd : RTable)
    (hrnd : ∀ message, f (randomizerHashInput prf parameter message) = rnd message)
    (adversary : Adversary) :
    simulateQ (fixedCostSource f table) (costGameDet parameter data rnd adversary) =
      simulateQ (fixedWorldCost f) (gameAfterSeedDet adversary seed) := by
  simp only [costGameDet, gameAfterSeedDet, simulateQ_bind, fixedCostSource_tick]
  rw [fixedWorldCost_keygen_graph f parameter seed data hdata hparameter prf hprf]
  apply WriterT.ext
  simp only [WriterT.run_bind, WriterT.run_mk, AddWriterT.run_addTell,
    ← PMF.monad_pure_eq_pure, pure_bind]
  rw [fixedCostSource_restDet f parameter seed data table hdata htable prf rnd hrnd]
  simp only [simulateQ_bind, WriterT.run_bind]

end leanSphincs.Security.Det

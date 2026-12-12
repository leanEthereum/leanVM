module

public import LeanSphincs.Proof.Reduction.PreparedSample

@[expose] public section

/-! Internalizing long adversarial hash inputs for the deterministic-randomizer game (`Seeded.sign` only
makes short queries), and the fixed-function form of the game. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.Det

variable [Params] [ShakeTable]

open Completeness SeedCoupling Short Internalize

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

omit [ShakeTable] in
theorem randomizerHashInput_short (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) :
    IsShort (randomizerHashInput prf parameter message) := by
  have := bound_ge; have := hashBytes_eq
  simp only [IsShort, randomizerHashInput_length]
  omega

omit [ShakeTable] in
theorem Only.deriveRandomizer (prf : HashOutput) (parameter : PublicParameter)
    (message : Message) :
    Only (leanSphincs.deriveRandomizer prf parameter message :
      OracleComp HashSpec Randomness) := by
  unfold leanSphincs.deriveRandomizer
  exact Only.bind (Only.query (randomizerHashInput_short _ _ _)) (fun _ => Only.pure' _)


attribute [local irreducible] digestAttemptLimit encodingAttemptLimit Seeded.finishSign
  leanSphincs.Seeded.signAttempt

omit [ShakeTable] in
theorem Only.seededLoop (sk : leanSphincs.Seeded.SecretKey) (message : Message) :
    ∀ attempts randomness, Only (leanSphincs.Seeded.signDigestLoop sk message attempts randomness :
      OracleComp HashSpec (Option (Randomness × Index)))
  | 0, _ => Only.pure' _
  | attempts + 1, randomness => by
      rw [leanSphincs.Seeded.signDigestLoop]
      refine Only.bind (Short.Seeded.Only.signAttempt _ _ _) (fun result => ?_)
      cases result with
      | none => exact Only.seededLoop sk message attempts (randomness + 1)
      | some _ => exact Only.pure' _

theorem seededSign_eq (sk : leanSphincs.Seeded.SecretKey) (message : Message) :
    (leanSphincs.Seeded.sign sk message : OracleComp HashSpec (Option Signature)) = (do
      let base ← leanSphincs.deriveRandomizer sk.prf sk.parameter message
      let some (randomness, _) ← leanSphincs.Seeded.signDigestLoop sk message digestAttemptLimit base
        | return none
      Seeded.finishSign sk message randomness) := by
  unfold leanSphincs.Seeded.sign Seeded.finishSign
  rfl

theorem Only.seededSign (sk : leanSphincs.Seeded.SecretKey) (message : Message) :
    Only (leanSphincs.Seeded.sign sk message : OracleComp HashSpec (Option Signature)) := by
  rw [seededSign_eq]
  refine Only.bind (Only.deriveRandomizer _ _ _) (fun base => ?_)
  refine Only.bind (Only.seededLoop sk message _ _) (fun result => ?_)
  rcases result with _ | ⟨randomness, _⟩
  · exact Only.pure' _
  · exact Short.Only.finishSign _ _ _

theorem OnlyW.seededSign (sk : leanSphincs.Seeded.SecretKey) (message : Message) :
    OnlyW (liftM (leanSphincs.Seeded.sign sk message : OracleComp HashSpec (Option Signature)) :
      OracleComp OracleWorld (Option Signature)) :=
  OnlyW.liftHash (Only.seededSign sk message)

/-! ### The Block relation for the deterministic signing oracle -/

noncomputable def gameImplDet (sk : leanSphincs.Seeded.SecretKey) :
    QueryImpl AdvSpec (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) :=
  QueryImpl.ofLift OracleWorld (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) +
    signingOracle sk

noncomputable def leftProgD (sk : leanSphincs.Seeded.SecretKey) {β : Type}
    (M : OracleComp AdvSpec β) : OracleComp OracleWorld (β × QueryLog SigningSpec) :=
  (simulateQ (gameImplDet sk) M).run

noncomputable def rightProgD (sk : leanSphincs.Seeded.SecretKey) {β : Type}
    (M : OracleComp AdvSpec β) (long : QueryCache HashSpec) :
    OracleComp OracleWorld ((β × QueryCache HashSpec) × QueryLog SigningSpec) :=
  (simulateQ (gameImplDet sk) ((simulateQ internalImpl M).run long)).run

theorem leftProgD_bind (sk : leanSphincs.Seeded.SecretKey) {β γ : Type} (M : OracleComp AdvSpec β)
    (k : β → OracleComp AdvSpec γ) :
    leftProgD sk (M >>= k) = leftProgD sk M >>= fun first =>
      (fun second => (second.1, first.2 ++ second.2)) <$> leftProgD sk (k first.1) := by
  simp only [leftProgD, simulateQ_bind, WriterT.run_bind]

theorem rightProgD_bind (sk : leanSphincs.Seeded.SecretKey) {β γ : Type} (M : OracleComp AdvSpec β)
    (k : β → OracleComp AdvSpec γ) (long : QueryCache HashSpec) :
    rightProgD sk (M >>= k) long = rightProgD sk M long >>= fun first =>
      (fun second => (second.1, first.2 ++ second.2)) <$> rightProgD sk (k first.1.1) first.1.2 := by
  simp only [rightProgD, simulateQ_bind, StateT.run_bind, WriterT.run_bind]

def BlockD (sk : leanSphincs.Seeded.SecretKey) {β : Type} (M : OracleComp AdvSpec β) : Prop :=
  ∀ short long, (leftView <$> leftRun (leftProgD sk M) (merge short long)) =ᵈ (rightView <$> rightRun (rightProgD sk M long) short)

theorem BlockD.bind {sk : leanSphincs.Seeded.SecretKey} {β γ : Type} {M : OracleComp AdvSpec β}
    {k : β → OracleComp AdvSpec γ} (hM : BlockD sk M) (hk : ∀ value, BlockD sk (k value)) :
    BlockD sk (M >>= k) := by
  intro short long
  rw [leftProgD_bind, rightProgD_bind, leftRun_bind, rightRun_bind, map_bind, map_bind]
  let combine : (β × QueryLog SigningSpec) × Nat × QueryCache HashSpec →
      (γ × QueryLog SigningSpec) × Nat × QueryCache HashSpec →
      (γ × QueryLog SigningSpec) × Nat × QueryCache HashSpec :=
    fun first second => ((second.1.1, first.1.2 ++ second.1.2), first.2.1 + second.2.1, second.2.2)
  refine evalDist_bind_rel _ _ leftView rightView (hM short long) _ _
    (fun first => combine first <$> (leftView <$> leftRun (leftProgD sk (k first.1.1)) first.2.2))
    (fun first => ?_) (fun first => ?_)
  · simp only [leftRun_map, Functor.map_map]
    rfl
  · simp only [rightRun_map, Functor.map_map]
    exact evalDist_map_rel _ _ rightView leftView (hk first.1.1.1.1 first.2 first.1.1.1.2).symm
      (combine (rightView first)) _ _ (fun _ => rfl) (fun _ => rfl)

theorem BlockD.pure' (sk : leanSphincs.Seeded.SecretKey) {β : Type} (value : β) :
    BlockD sk (pure value : OracleComp AdvSpec β) := by
  intro short long
  simp only [leftProgD, rightProgD, simulateQ_pure, StateT.run_pure, WriterT.run_pure, leftRun,
    rightRun, countShort, countHashQueries, QueryCap.counted_pure,
    StateT.run_pure, map_pure]
  rfl

theorem rightProgD_forward (sk : leanSphincs.Seeded.SecretKey) (input : AdvSpec.Domain)
    (hforward : internalImpl input = forward input) (long : QueryCache HashSpec) :
    rightProgD sk (liftM (AdvSpec.query input)) long =
      (fun result => ((result.1, long), result.2)) <$> leftProgD sk (liftM (AdvSpec.query input)) := by
  simp only [rightProgD, leftProgD, simulateQ_spec_query, hforward]
  change (simulateQ (gameImplDet sk) ((fun answer => (answer, long)) <$>
      (liftM (AdvSpec.query input) : OracleComp AdvSpec _))).run = _
  rw [simulateQ_map, simulateQ_spec_query, WriterT.run_map]

theorem BlockD.forward (sk : leanSphincs.Seeded.SecretKey) (input : AdvSpec.Domain)
    (hforward : internalImpl input = forward input)
    (honly : OnlyW (gameImplDet sk input).run) :
    BlockD sk (liftM (AdvSpec.query input)) := by
  intro short long
  rw [rightProgD_forward sk input hforward long, rightRun_map, Functor.map_map]
  have hleft : leftProgD sk (liftM (AdvSpec.query input)) = (gameImplDet sk input).run := by
    simp only [leftProgD, simulateQ_spec_query]
  rw [hleft, leftRun_short _ honly short long, Functor.map_map]
  rfl

theorem BlockD.draw (sk : leanSphincs.Seeded.SecretKey) (draw : unifSpec.Domain) :
    BlockD sk (liftM (AdvSpec.query (.inl (.inl draw)))) :=
  BlockD.forward sk _ rfl (by
    change OnlyW (liftM (liftM (OracleWorld.query (.inl draw)) : OracleComp OracleWorld _) :
      WriterT (QueryLog SigningSpec) (OracleComp OracleWorld) _).run
    exact OnlyW.writerLift (OnlyW.queryDraw draw))

theorem BlockD.short (sk : leanSphincs.Seeded.SecretKey) {input : HashInput} (h : IsShort input) :
    BlockD sk (liftM (AdvSpec.query (.inl (.inr input)))) :=
  BlockD.forward sk _ (by simp only [internalImpl, h, ↓reduceIte]) (by
    change OnlyW (liftM (liftM (OracleWorld.query (.inr input)) : OracleComp OracleWorld _) :
      WriterT (QueryLog SigningSpec) (OracleComp OracleWorld) _).run
    exact OnlyW.writerLift (OnlyW.queryShort h))

theorem OnlyW.signingDet (sk : leanSphincs.Seeded.SecretKey) (message : Message) :
    OnlyW (signingOracle sk message).run := by
  simp only [signingOracle, QueryImpl.run_withLogging_apply]
  exact OnlyW.bind (OnlyW.seededSign sk message) (fun _ => OnlyW.pure' _)

theorem BlockD.signing (sk : leanSphincs.Seeded.SecretKey) (message : Message) :
    BlockD sk (liftM (AdvSpec.query (.inr message))) :=
  BlockD.forward sk _ rfl (by
    change OnlyW (signingOracle sk message).run
    exact OnlyW.signingDet sk message)

theorem gameImplDet_liftWorld (sk : leanSphincs.Seeded.SecretKey) {α : Type}
    (x : OracleComp OracleWorld α) :
    (simulateQ (gameImplDet sk) (liftWorld x)).run = (fun value => (value, ∅)) <$> x := by
  rw [liftWorld, ← QueryImpl.simulateQ_compose]
  have himpl : (gameImplDet sk ∘ₛ liftWorldImpl) =
      QueryImpl.ofLift OracleWorld (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) := by
    funext t
    change simulateQ (gameImplDet sk) (liftM (AdvSpec.query (Sum.inl t))) = _
    rw [simulateQ_spec_query]
    rfl
  rw [himpl, run_simulateQ_ofLift_writer]

theorem BlockD.long (sk : leanSphincs.Seeded.SecretKey) {input : HashInput} (h : ¬IsShort input) :
    BlockD sk (liftM (AdvSpec.query (.inl (.inr input)))) := by
  intro short long
  have hleft : leftProgD sk (liftM (AdvSpec.query (.inl (.inr input)))) =
      (fun answer => (answer, ∅)) <$>
        (liftM (OracleWorld.query (.inr input)) : OracleComp OracleWorld _) := by
    simp only [leftProgD, simulateQ_spec_query]
    change (liftM (liftM (OracleWorld.query (.inr input)) : OracleComp OracleWorld _) :
      WriterT (QueryLog SigningSpec) (OracleComp OracleWorld) _).run = _
    rw [WriterT.run_liftM]
  have hlookup : merge short long input = long input := by simp [merge, h]
  rw [hleft, leftRun_map]
  have hint : simulateQ internalImpl (liftM (AdvSpec.query (.inl (.inr input))) : OracleComp AdvSpec _) =
      privateRead input := by
    rw [simulateQ_spec_query]
    simp only [internalImpl, h, ↓reduceIte]
  unfold rightProgD
  rw [hint]
  cases hc : long input with
  | some answer =>
      have hread : (privateRead input).run long = pure (answer, long) := by
        simp only [StateT.run, privateRead, hc]
      rw [hread]
      simp only [leftRun, countShort, rightRun, countHashQueries, simulateQ_pure, WriterT.run_pure,
        QueryCap.counted_pure, StateT.run_pure, map_pure]
      rw [QueryCap.counted_query, simulateQ_map, simulateQ_spec_query, StateT.run_map]
      change _ <$> (_ <$> (_ <$> (randomOracle (spec := HashSpec) input).run (merge short long))) =ᵈ _
      rw [QueryImpl.withCaching_run_some _ (hlookup.trans hc)]
      simp [leftView, rightView, ShortQuery, h]
  | none =>
      have hread : (privateRead input).run long =
          (fun answer => (answer, long.cacheQuery input answer)) <$>
            liftWorld (liftM ($ᵗ HashOutput : ProbComp HashOutput) : OracleComp OracleWorld HashOutput) := by
        simp only [StateT.run, privateRead, hc]
      rw [hread, simulateQ_map, WriterT.run_map, gameImplDet_liftWorld, Functor.map_map, rightRun_map,
        rightRun_map, rightRun_liftProb, Functor.map_map, Functor.map_map, leftRun_longQuery h,
        QueryImpl.withCaching_run_none _ (hlookup.trans hc)]
      simp only [Functor.map_map]
      have hsample : (uniformSampleImpl (spec := HashSpec) input : ProbComp HashOutput) =ᵈ ($ᵗ HashOutput : ProbComp HashOutput) := by
        exact EvalDistEq.rfl
      refine evalDist_map_congr_of_evalDist_eq _ _ hsample _ _ (fun answer => ?_)
      simp only [leftView, rightView, merge_cacheQuery_long short long h]

theorem BlockD.query (sk : leanSphincs.Seeded.SecretKey) (input : AdvSpec.Domain) :
    BlockD sk (liftM (AdvSpec.query input)) := by
  rcases input with (draw | bytes) | message
  · exact BlockD.draw sk draw
  · by_cases h : IsShort bytes
    · exact BlockD.short sk h
    · exact BlockD.long sk h
  · exact BlockD.signing sk message

theorem blockD_all (sk : leanSphincs.Seeded.SecretKey) {β : Type} (M : OracleComp AdvSpec β) :
    BlockD sk M := by
  induction M using OracleComp.inductionOn with
  | pure value => exact BlockD.pure' sk value
  | query_bind input next ih => exact (BlockD.query sk input).bind ih

/-! ### The whole deterministic game -/

theorem leftProgD_internal (sk : leanSphincs.Seeded.SecretKey) {β : Type} (M : OracleComp AdvSpec β) :
    leftProgD sk ((simulateQ internalImpl M).run' ∅) =
      (fun result => (result.1.1, result.2)) <$> rightProgD sk M ∅ := by
  simp only [leftProgD, rightProgD, StateT.run'_eq, simulateQ_map, WriterT.run_map]

noncomputable def gameAfterSeedDet (adversary : Adversary) (seed : MasterSeed) :
    OracleComp OracleWorld Bool := do
  let (pk, sk) ← liftM (leanSphincs.Seeded.keygenFromSeed seed :
    OracleComp HashSpec (PublicKey × leanSphincs.Seeded.SecretKey))
  let ((forgery, log) : SignedMessage × QueryLog SigningSpec) ←
    (simulateQ (QueryImpl.ofLift OracleWorld
      (WriterT (QueryLog SigningSpec) (OracleComp OracleWorld)) + signingOracle sk)
      (adversary.main pk)).run
  let verified ← liftM (Concrete.verify pk forgery.message forgery.signature : OracleComp HashSpec Bool)
  return decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery) && verified

theorem gameCore_eq_sampling (adversary : Adversary) :
    gameCore adversary = (liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>=
      gameAfterSeedDet adversary := rfl

theorem gameAfterSeedDet_eq (adversary : Adversary) (seed : MasterSeed) :
    gameAfterSeedDet adversary seed = (liftM (leanSphincs.Seeded.keygenFromSeed seed :
      OracleComp HashSpec (PublicKey × leanSphincs.Seeded.SecretKey)) :
      OracleComp OracleWorld _) >>= fun keys =>
        leftProgD keys.2 (adversary.main keys.1) >>= verifyPart keys.1 := rfl

theorem restD_rel (adversary : Adversary) (keys : PublicKey × leanSphincs.Seeded.SecretKey)
    (short : QueryCache HashSpec) :
    ((fun result => result.1) <$>
        leftRun (leftProgD keys.2 (adversary.main keys.1) >>= verifyPart keys.1) (merge short ∅)) =ᵈ ((fun result => result.1) <$>
        rightRun (leftProgD keys.2 ((internalize adversary).main keys.1) >>= verifyPart keys.1) short) := by
  rw [show (internalize adversary).main keys.1 =
      (simulateQ internalImpl (adversary.main keys.1)).run' ∅ from rfl, leftProgD_internal,
    leftRun_bind, rightRun_bind, map_bind, map_bind]
  simp only [rightRun_map, bind_map_left]
  refine evalDist_bind_rel _ _ leftView rightView (blockD_all keys.2 _ short ∅) _ _
    (fun first => (fun second => (second.1.1, first.2.1 + second.1.2)) <$>
      leftRun (verifyPart keys.1 first.1) first.2.2) (fun first => ?_) (fun first => ?_)
  · simp only [Functor.map_map]
    rfl
  · simp only [Functor.map_map]
    change _ =ᵈ _ <$> leftRun (verifyPart keys.1 (first.1.1.1.1, first.1.1.2))
      (merge first.2 first.1.1.1.2)
    rw [leftRun_short _ (OnlyW.verifyPart _ _), Functor.map_map]
    rfl

theorem gameAfterSeedDet_rel (adversary : Adversary) (seed : MasterSeed) (short : QueryCache HashSpec) :
    ((fun result => result.1) <$> leftRun (gameAfterSeedDet adversary seed) (merge short ∅)) =ᵈ ((fun result => result.1) <$> rightRun (gameAfterSeedDet (internalize adversary) seed) short) := by
  rw [gameAfterSeedDet_eq, gameAfterSeedDet_eq, leftRun_bind, rightRun_bind, map_bind, map_bind]
  refine evalDist_bind_rel _ _ id (fun result => (result.1, merge result.2 ∅))
    (by rw [leftRun_short _ (OnlyW.liftHash (Short.Seeded.Only.keygenFromSeed seed)), Functor.map_map]
        rfl) _ _
    (fun first => (fun second => (second.1.1, first.1.2 + second.1.2)) <$>
      leftRun (leftProgD first.1.1.2 (adversary.main first.1.1.1) >>= verifyPart first.1.1.1) first.2)
    (fun first => ?_) (fun first => ?_)
  · simp only [Functor.map_map]
    rfl
  · simp only [Functor.map_map]
    have h := (restD_rel adversary first.1.1 first.2).symm
    exact evalDist_map_rel
      (rightRun (leftProgD first.1.1.2 ((internalize adversary).main first.1.1.1) >>=
        verifyPart first.1.1.1) first.2)
      (leftRun (leftProgD first.1.1.2 (adversary.main first.1.1.1) >>= verifyPart first.1.1.1)
        (merge first.2 ∅))
      (fun result => result.1) (fun result => result.1) h
      (fun inner : Bool × Nat => (inner.1, first.1.2 + inner.2))
      (fun a => (a.1.1, first.1.2 + a.1.2)) (fun a => (a.1.1, first.1.2 + a.1.2))
      (fun _ => rfl) (fun _ => rfl)

theorem experiment_eq_rightRun (adversary : Adversary) :
    experiment adversary = (fun result => result.1) <$> rightRun (gameCore adversary) ∅ := by
  rw [experiment, rightRun, ← simulateQ_countHashQueries]
  rfl

theorem evalDist_experiment_internalize (adversary : Adversary) :
    experiment (internalize adversary) =ᵈ
      (fun result => result.1) <$> leftRun (gameCore adversary) ∅ := by
  rw [experiment_eq_rightRun, gameCore_eq_sampling, gameCore_eq_sampling,
    show leftRun ((liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>=
      gameAfterSeedDet adversary) ∅ = leftRun ((liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>=
      gameAfterSeedDet adversary) (merge ∅ ∅) by rw [merge_empty],
    leftRun_bind, rightRun_bind, map_bind, map_bind]
  symm
  refine evalDist_bind_rel _ _ id (fun result => (result.1, merge result.2 ∅))
    (by rw [leftRun_short _ (OnlyW.liftProb _), Functor.map_map]; rfl) _ _
    (fun first => (fun second => (second.1.1, first.1.2 + second.1.2)) <$>
      leftRun (gameAfterSeedDet adversary first.1.1) first.2)
    (fun first => ?_) (fun first => ?_)
  · simp only [Functor.map_map]
    rfl
  · simp only [Functor.map_map]
    have h := (gameAfterSeedDet_rel adversary first.1.1 first.2).symm
    exact evalDist_map_rel
      (rightRun (gameAfterSeedDet (internalize adversary) first.1.1) first.2)
      (leftRun (gameAfterSeedDet adversary first.1.1) (merge first.2 ∅))
      (fun result => result.1) (fun result => result.1) h
      (fun inner : Bool × Nat => (inner.1, first.1.2 + inner.2))
      (fun a => (a.1.1, first.1.2 + a.1.2)) (fun a => (a.1.1, first.1.2 + a.1.2))
      (fun _ => rfl) (fun _ => rfl)

section Budgeted

attribute [local irreducible] experiment count2 leftRun rightRun sampleMasterSeed

theorem budgetedWin_le_internalize (adversary : Adversary) (q : Nat) :
    Pr{let result ← experiment adversary}[result.1 = true ∧ result.2 ≤ q] ≤
      Pr{let result ←
        experiment (internalize adversary)}[result.1 = true ∧ result.2 ≤ q] := by
  rw [(evalDist_experiment_internalize adversary).prEvent_eq,
    experiment_eq_rightRun, leftRun_eq_split, rightRun_eq_split, prEvent_map, prEvent_map,
    prEvent_map, prEvent_map]
  refine prEvent_mono_of_support _ _ _ fun result _ hresult => ⟨hresult.1, ?_⟩
  exact le_trans (Nat.le_add_right _ _) hresult.2

end Budgeted

/-! ### The internalized deterministic game only queries short inputs; its fixed-function form -/

theorem OnlyW.gameImplDet (sk : leanSphincs.Seeded.SecretKey) {β : Type} (M : OracleComp AdvSpec β)
    (h : OnlyAdv M) : OnlyW (simulateQ (gameImplDet sk) M).run := by
  induction M using OracleComp.inductionOn with
  | pure value => simp [OnlyW]
  | query_bind input next ih =>
      rw [OnlyAdv, isQueryBoundP_query_bind_iff] at h
      have hnext : ∀ answer, OnlyAdv (next answer) := fun answer => by
        have := h.2 answer
        split at this <;> simpa [OnlyAdv] using this
      rw [simulateQ_bind, WriterT.run_bind]
      refine OnlyW.bind ?_ (fun result => OnlyW.map _ (ih result.1 (hnext result.1)))
      rw [simulateQ_spec_query]
      rcases input with (draw | bytes) | message
      · change OnlyW (liftM (liftM (OracleWorld.query (.inl draw)) : OracleComp OracleWorld _) :
          WriterT (QueryLog SigningSpec) (OracleComp OracleWorld) _).run
        exact OnlyW.writerLift (OnlyW.queryDraw draw)
      · have hshort : IsShort bytes := by
          rcases h.1 with hnot | hzero
          · simpa [LongAdv] using hnot
          · omega
        change OnlyW (liftM (liftM (OracleWorld.query (.inr bytes)) : OracleComp OracleWorld _) :
          WriterT (QueryLog SigningSpec) (OracleComp OracleWorld) _).run
        exact OnlyW.writerLift (OnlyW.queryShort hshort)
      · change OnlyW (signingOracle sk message).run
        exact OnlyW.signingDet sk message

theorem OnlyW.gameAfterSeedDet_internalize (adversary : Adversary) (seed : MasterSeed) :
    OnlyW (gameAfterSeedDet (internalize adversary) seed) := by
  rw [gameAfterSeedDet_eq]
  refine OnlyW.bind (OnlyW.liftHash (Short.Seeded.Only.keygenFromSeed seed)) (fun keys => ?_)
  refine OnlyW.bind ?_ (fun output => OnlyW.verifyPart _ _)
  exact OnlyW.gameImplDet keys.2 _ (OnlyAdv.map _ (OnlyAdv.internal _ _))

open SeedModel Graph Assembly Eager in
noncomputable local instance detLabelsSampleable : SampleableType CanonicalGraphLabels :=
  graphLabelsSampleable

theorem evalDist_experiment_seeds (adversary : Adversary) :
    experiment (internalize adversary) =ᵈ (sampleMasterSeed >>= fun seed =>
      (simulateQ countedOracle (gameAfterSeedDet (internalize adversary) seed)).run.run' ∅) := by
  rw [experiment, gameCore_eq_sampling]
  exact evalDist_seeded_counted _

noncomputable local instance secretOutputsSampleable : SampleableType SeedModel.SecretOutputs :=
  SeedModel.secretOutputsSampleableType

open SeedModel Graph Assembly Eager in
/-- The counted game after a seed as an average of fixed-function counted games, at any value of the
public parameter, the graph being that of any material made from the sampled one. -/
theorem evalDist_gameAfterSeed_fixedW (adversary : Adversary) (seed : MasterSeed)
    (parameterOutput : HashOutput) (W : SecretOutputs → SecretOutputs) :
    ((simulateQ countedOracle (gameAfterSeedDet (internalize adversary) seed)).run.run' ∅) =ᵈ (do
      let outs ← ($ᵗ SecretOutputs : ProbComp SecretOutputs)
      let answers ← $ᵗ CanonicalGraphLabels
      let table ← $ᵗ Eager.Table
      simulateQ (fixedRom (extend (preparedCache (parameterOutput, W outs) answers) table))
        (countHashQueries (gameAfterSeedDet (internalize adversary) seed))) := by
  refine (OracleComp.EvalDistEq.bind_const ($ᵗ SecretOutputs : ProbComp SecretOutputs) _).symm.trans ?_
  refine EvalDistEq.bind_right _ (fun outs => ?_)
  rw [← simulateQ_countHashQueries]
  refine (evalDist_graph_continuation (parameter (parameterOutput, W outs))
    (GraphCorrectness.materialOts (parameterOutput, W outs))
    (GraphCorrectness.materialFts (parameterOutput, W outs)) _
    (PrunedGraph.active)
    (PrunedGraph.initialLabels (GraphCorrectness.materialSurrogates (parameterOutput, W outs)))
    _ (empty_freshStructural (parameter (parameterOutput, W outs)))).trans ?_
  refine EvalDistEq.bind_right _ (fun answers => ?_)
  exact evalDist_romImpl_eq_table _
    (OnlyW.counted _ _ (OnlyW.gameAfterSeedDet_internalize adversary seed)) _

end leanSphincs.Security.Det

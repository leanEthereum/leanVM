module

public import LeanSphincs.Proof.Reduction.TwoOracles
public import LeanSphincs.Proof.Reduction.Natural
public import LeanSphincs.Proof.Reduction.InternalizeGame

@[expose] public section

/-!
# The game of the statement is an average of one-oracle games

The game with its SHAKE256 queries absorbed (`Reduction/TwoOracles`): honest parties, adversary, experiment.
-/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.Absorb

variable [Params]

open Completeness SeedCoupling Short Internalize TwoOracles Natural

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable
attribute [local irreducible] digestAttemptLimit encodingAttemptLimit

abbrev STab := STable IsShort

/-- The table of SHAKE256 answers of the one-oracle world: `gs` on the short inputs, zero elsewhere. -/
@[reducible] def tableOf (gs : STab) : ShakeTable where
  fn input := if h : IsShort input then gs ⟨input, h⟩ else 0

theorem tableOf_fn (gs : STab) {input : HashInput} (h : IsShort input) :
    (tableOf gs).fn input = gs ⟨input, h⟩ := dite_eq_left h

/-! ### State-preserving handlers -/

/-- A handler that runs a program of the one-oracle world and keeps the state. -/
def keepImpl {ι : Type} {S : OracleSpec ι} (σ : Type) (I : QueryImpl S (OracleComp OracleWorld)) :
    QueryImpl S (StateT σ (OracleComp OracleWorld)) :=
  fun t => StateT.mk fun s => (fun a => (a, s)) <$> I t

theorem run_simulateQ_keep {ι : Type} {S : OracleSpec ι} {σ α : Type}
    (I : QueryImpl S (OracleComp OracleWorld)) (x : OracleComp S α) (st : σ) :
    (simulateQ (keepImpl σ I) x).run st = (fun a => (a, st)) <$> simulateQ I x := by
  induction x using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t next ih =>
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_bind, simulateQ_spec_query,
        map_bind]
      change ((fun a => (a, st)) <$> I t) >>= _ = _
      rw [bind_map_left]
      exact bind_congr fun a => ih a

theorem run_absorbW_liftProb {α : Type} (gs : STab) (p : ProbComp α) (st : QueryCache ShakeSpec) :
    (simulateQ (absorbW IsShort gs) (liftM p : OracleComp HashWorld α)).run st =
      (fun a => (a, st)) <$> (liftM p : OracleComp OracleWorld α) := by
  rw [QueryImpl.simulateQ_liftM_eq_of_query (absorbW IsShort gs)
    (keepImpl (QueryCache ShakeSpec) (fun t => (liftM (OracleWorld.query (.inl t)) :
      OracleComp OracleWorld (unifSpec.Range t))))
    (fun t => by
      change simulateQ (absorbW IsShort gs) (liftM (HashWorld.query (.inl t))) = _
      rw [simulateQ_spec_query]
      rfl) p, run_simulateQ_keep]
  congr 1

theorem run_absorbW_liftHash {α : Type} (gs : STab) (x : OracleComp HashSpec α)
    (st : QueryCache ShakeSpec) :
    (simulateQ (absorbW IsShort gs) (liftM x : OracleComp HashWorld α)).run st =
      (fun a => (a, st)) <$> (liftM x : OracleComp OracleWorld α) := by
  rw [QueryImpl.simulateQ_liftM_eq_of_query (absorbW IsShort gs)
    (keepImpl (QueryCache ShakeSpec) (fun t => (liftM (OracleWorld.query (.inr t)) :
      OracleComp OracleWorld (HashSpec.Range t))))
    (fun t => by
      change simulateQ (absorbW IsShort gs) (liftM (HashWorld.query (.inr (.inl t)))) = _
      rw [simulateQ_spec_query]
      rfl) x, run_simulateQ_keep]
  congr 1

/-! ### The honest parties -/

noncomputable def absorbH (gs : STab) :
    QueryImpl HashesSpec (StateT (QueryCache ShakeSpec) (OracleComp OracleWorld))
  | .inl input => forwardW (.inr input)
  | .inr input => absorbShake IsShort gs input

theorem simulateQ_absorbW_liftHashes {α : Type} (gs : STab) (x : OracleComp HashesSpec α) :
    simulateQ (absorbW IsShort gs) (liftM x : OracleComp HashWorld α) = simulateQ (absorbH gs) x :=
  QueryImpl.simulateQ_liftM_eq_of_query (absorbW IsShort gs) (absorbH gs)
    (fun t => by
      rcases t with t | t
      · exact simulateQ_spec_query _ _
      · exact simulateQ_spec_query _ _) x

theorem run_absorbH {α : Type} (gs : STab) (x : OracleComp HashesSpec α)
    (hx : Short.Only (simulateQ (@tableImpl _ (tableOf gs)) x)) (st : QueryCache ShakeSpec) :
    (simulateQ (absorbH gs) x).run st =
      (fun a => (a, st)) <$>
        (liftM (simulateQ (@tableImpl _ (tableOf gs)) x) : OracleComp OracleWorld α) := by
  let := tableOf gs
  induction x using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t next ih =>
      rcases t with input | input
      · have hsim : simulateQ tableImpl (liftM (HashesSpec.query (.inl input)) >>= next) =
            (liftM (HashSpec.query input) : OracleComp HashSpec _) >>= fun a =>
              simulateQ tableImpl (next a) := by
          rw [simulateQ_bind, simulateQ_spec_query]
          rfl
        rw [hsim] at hx ⊢
        rw [Short.Only, isQueryBoundP_query_bind_iff] at hx
        have hnext : ∀ a, Short.Only (simulateQ tableImpl (next a)) := fun a => by
          have := hx.2 a
          split at this <;> simpa [Short.Only] using this
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, liftM_bind, map_bind]
        refine Eq.trans (bind_map_left (m := OracleComp OracleWorld) (fun a => (a, st))
          (liftM (OracleWorld.query (.inr input)) : OracleComp OracleWorld _)
          (fun p => (simulateQ (absorbH gs) (next p.1)).run p.2)) ?_
        exact bind_congr fun a => ih a (hnext a)
      · have hsim : simulateQ tableImpl (liftM (HashesSpec.query (.inr input)) >>= next) =
            (liftM (HashSpec.query input) : OracleComp HashSpec _) >>= fun _ =>
              simulateQ tableImpl (next (ShakeTable.fn input)) := by
          rw [simulateQ_bind, simulateQ_spec_query]
          change (tableQuery input >>= _) = _
          rw [tableQuery, bind_assoc]
          simp only [pure_bind]
        rw [hsim] at hx ⊢
        rw [Short.Only, isQueryBoundP_query_bind_iff] at hx
        have hshort : IsShort input := by
          rcases hx.1 with hnot | hzero
          · exact Classical.not_not.mp hnot
          · omega
        have hnext : Short.Only (simulateQ tableImpl (next (ShakeTable.fn input))) := by
          have := hx.2 default
          split at this <;> simpa [Short.Only] using this
        rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, liftM_bind, map_bind]
        change ((liftM (OracleWorld.query (.inr input)) : OracleComp OracleWorld HashOutput) >>=
          fun _ => (shakeAnswer IsShort gs input).run st) >>= _ = _
        rw [bind_assoc]
        refine bind_congr fun _ => ?_
        rw [shakeAnswer, dite_eq_left hshort, StateT.run_pure, pure_bind, ← tableOf_fn gs hshort]
        exact ih _ hnext

theorem run_absorbW_keygen (gs : STab) (seed : MasterSeed) (st : QueryCache ShakeSpec) :
    (simulateQ (absorbW IsShort gs) (liftM (Seeded.keygenFromSeed seed :
        OracleComp HashesSpec (PublicKey × Seeded.SecretKey)) : OracleComp HashWorld _)).run st =
      (fun a => (a, st)) <$> (liftM (@Seeded.keygenFromSeed _ (OracleComp HashSpec) _ _
        (@shakeTableCall _ (tableOf gs)) seed) : OracleComp OracleWorld _) := by
  let := tableOf gs
  rw [simulateQ_absorbW_liftHashes, run_absorbH gs _ (by
    rw [simulateQ_tableImpl_keygenFromSeed]
    exact Short.Seeded.Only.keygenFromSeed seed), simulateQ_tableImpl_keygenFromSeed]

theorem run_absorbW_sign (gs : STab) (sk : Seeded.SecretKey) (message : Message)
    (st : QueryCache ShakeSpec) :
    (simulateQ (absorbW IsShort gs) (liftM (Seeded.sign sk message :
        OracleComp HashesSpec (Option Signature)) : OracleComp HashWorld _)).run st =
      (fun a => (a, st)) <$> (liftM (@Seeded.sign _ (OracleComp HashSpec) _ _
        (@shakeTableCall _ (tableOf gs)) sk message) : OracleComp OracleWorld _) := by
  let := tableOf gs
  rw [simulateQ_absorbW_liftHashes, run_absorbH gs _ (by
    rw [simulateQ_tableImpl_sign]
    exact Det.Only.seededSign sk message), simulateQ_tableImpl_sign]

/-! ### The adversary -/

/-- The adversary's queries in the one-oracle world: SHAKE256 queries absorbed, the others forwarded. -/
noncomputable def absorbAdv (gs : STab) :
    QueryImpl (HashWorld + SigningSpec) (StateT (QueryCache ShakeSpec) (OracleComp AdvSpec))
  | .inl t => fun st => liftWorld ((absorbW IsShort gs t).run st)
  | .inr message => fun st =>
      (fun answer => (answer, st)) <$> (liftM (AdvSpec.query (.inr message)) : OracleComp AdvSpec _)

/-- The adversary as an adversary of the one-oracle world, which answers its own SHAKE256 queries. -/
noncomputable def absorb (gs : STab) (adversary : Game.Adversary) : Adversary :=
  ⟨fun publicKey => (simulateQ (absorbAdv gs) (adversary.main publicKey)).run' ∅⟩

noncomputable def gameImpl₂ (sk : Seeded.SecretKey) :
    QueryImpl (HashWorld + SigningSpec) (WriterT (QueryLog SigningSpec) (OracleComp HashWorld)) :=
  QueryImpl.ofLift HashWorld (WriterT (QueryLog SigningSpec) (OracleComp HashWorld)) +
    Game.signingOracle sk

theorem run_absorbW_interaction (gs : STab) (sk : Seeded.SecretKey) {β : Type} :
    ∀ (M : OracleComp (HashWorld + SigningSpec) β) (st : QueryCache ShakeSpec),
      (simulateQ (absorbW IsShort gs) (simulateQ (gameImpl₂ sk) M).run).run st =
        (fun r => ((r.1.1, r.2), r.1.2)) <$>
          (simulateQ (@Det.gameImplDet _ (tableOf gs) sk) ((simulateQ (absorbAdv gs) M).run st)).run := by
  let := tableOf gs
  intro M
  induction M using OracleComp.inductionOn with
  | pure a => intro st; simp
  | query_bind t next ih =>
      intro st
      have hstep : (simulateQ (absorbW IsShort gs) (gameImpl₂ sk t).run).run st =
          (fun r => ((r.1.1, r.2), r.1.2)) <$>
            (simulateQ (Det.gameImplDet sk) ((absorbAdv gs t).run st)).run := by
        rcases t with t | message
        · change (simulateQ (absorbW IsShort gs) (liftM (liftM (HashWorld.query t) :
            OracleComp HashWorld _) : WriterT (QueryLog SigningSpec) (OracleComp HashWorld) _).run).run st =
            (fun r => ((r.1.1, r.2), r.1.2)) <$>
              (simulateQ (Det.gameImplDet sk) (liftWorld ((absorbW IsShort gs t).run st))).run
          rw [WriterT.run_liftM, simulateQ_map, simulateQ_spec_query, StateT.run_map,
            Det.gameImplDet_liftWorld, Functor.map_map]
        · change (simulateQ (absorbW IsShort gs) (Game.signingOracle sk message).run).run st =
            (fun r => ((r.1.1, r.2), r.1.2)) <$>
              (simulateQ (Det.gameImplDet sk) ((fun answer => (answer, st)) <$>
                (liftM (AdvSpec.query (.inr message)) : OracleComp AdvSpec _))).run
          rw [simulateQ_map, simulateQ_spec_query, WriterT.run_map]
          change _ = (fun r => ((r.1.1, r.2), r.1.2)) <$>
            ((fun r : Option Signature × QueryLog SigningSpec => ((r.1, st), r.2)) <$>
              (signingOracle sk message).run)
          simp only [Game.signingOracle, signingOracle, QueryImpl.run_withLogging_apply, simulateQ_bind,
            simulateQ_pure, StateT.run_bind, StateT.run_pure, run_absorbW_sign, bind_map_left,
            map_bind, map_pure]
      rw [simulateQ_bind, simulateQ_spec_query, WriterT.run_bind, simulateQ_bind, StateT.run_bind,
        hstep, bind_map_left, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_bind,
        WriterT.run_bind, map_bind]
      refine bind_congr fun r => ?_
      simp only [simulateQ_map, StateT.run_map, ih, Functor.map_map]

theorem absorbW_gameCore (gs : STab) (adversary : Game.Adversary) :
    (simulateQ (absorbW IsShort gs) (Game.gameCore adversary)).run' ∅ =
      @gameCore _ (tableOf gs) (absorb gs adversary) := by
  let := tableOf gs
  simp only [Game.gameCore, gameCore, simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    run_absorbW_liftProb, run_absorbW_keygen, run_absorbW_liftHash, bind_map_left, map_bind,
    simulateQ_pure, StateT.run_pure, map_pure]
  refine bind_congr fun seed => bind_congr fun keys => ?_
  have h := run_absorbW_interaction gs keys.2 (adversary.main keys.1) ∅
  rw [show (simulateQ (QueryImpl.ofLift HashWorld (WriterT (QueryLog SigningSpec) (OracleComp HashWorld)) +
      Game.signingOracle keys.2) (adversary.main keys.1)) =
      simulateQ (gameImpl₂ keys.2) (adversary.main keys.1) from rfl, h, bind_map_left]
  simp only [absorb, StateT.run'_eq, simulateQ_map, WriterT.run_map, bind_map_left]
  rfl

/-- The experiment of the statement is the average, over a uniform table of SHAKE256 answers on the
short inputs, of the one-oracle experiment of the absorbed adversary, the count of hash calls included. -/
theorem evalDist_experiment_absorb (adversary : Game.Adversary) :
    Game.experiment adversary =ᵈ
      (do
        let gs ← $ᵗ STab
        @experiment _ (tableOf gs) (absorb gs adversary)) := by
  rw [Game.experiment]
  refine (evalDist_counted_absorb IsShort _).trans (EvalDistEq.bind_right _ fun gs => ?_)
  rw [absorbW_gameCore]
  exact EvalDistEq.rfl

end leanSphincs.Security.Absorb

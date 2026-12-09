module

public import FORS.TwoOracle.Names
public import FORS.LazyRun.Crate2Eval
public import FORS.LazyRun.Crate2Short
public import Common.TwoHash.AdvBudget

@[expose] public section

/-!
# The crate's game with the XOF absorbed

The two-oracle game of the crate with SHAKE256 secrets (`Common.TwoHash.romGame`, `Crate2.scheme`)
absorbed into the one-oracle world (`absorbW` with the 72-byte XOF inputs and `seedDummy`) samples
`SK.seed` and runs `gameNew` (`absorbed_romGame`), which makes short Keccak-256 queries only
(`onlyW_gameNew`). On fixed answers, `gameNew` with Keccak-256 answered by `f₂` is FORS's game
after the seed (`gameAfterSeedDet`) with Keccak-256 answered by `f`, of the absorbed adversary
reprogrammed to read `f₂` on the inputs that name the seed (`fixedRom_gameNew`), when `f` and `f₂`
agree off those inputs, `f` programs a material at the seed and the XOF table carries it.
-/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.TwoOracle

variable [Params]

open Completeness SeedCoupling Internalize Eager Short SeedModel _root_.FORS.Security.Graph Assembly Stop
  HiddenCost GraphView Reduce DetValue Det AdvCount Agree Crate2 Common.TwoHash

attribute [local instance] Classical.propDecidable
attribute [local irreducible] encodingAttemptLimit digestAttemptLimit

/-- The XOF tables of the game: answers on the 72-byte inputs. -/
abbrev XT := XTable X72 XofAnswer

/-- A table read at every input, zeros off the 72-byte ones. -/
def tableFn (gs : XT) (x : HashInput) : XofAnswer := if h : X72 x then gs ⟨x, h⟩ else xofPad []

/-- The two-oracle world of the crate. -/
abbrev World2C := World2 XofAnswer

/-! ### The absorbed game -/

/-- The crate's two-oracle game after `SK.seed`. -/
noncomputable def gameRest (main : PublicKey → OracleComp (World2C + SigningSpec) Forgery) (seed : MasterSeed) :
    OracleComp World2C Bool := do
  let (pk, sk) ← simulateQ (hashW xofCut) (Crate2.scheme.keygen seed)
  let ((forgery, log) : Forgery × QueryLog SigningSpec) ←
    (simulateQ (QueryImpl.ofLift World2C (WriterT (QueryLog SigningSpec) (OracleComp World2C)) +
      Common.TwoHash.signingOracle xofCut Crate2.scheme sk) (main pk)).run
  let verified ← simulateQ (hashW xofCut) (Crate2.scheme.verify pk forgery)
  return Crate2.scheme.win log forgery && verified

theorem romGame_eq (main : PublicKey → OracleComp (World2C + SigningSpec) Forgery) :
    romGame xofCut Crate2.scheme main =
      (liftM sampleMasterSeed : OracleComp World2C MasterSeed) >>= gameRest main := rfl

/-- The game after `SK.seed`, the XOF absorbed with the table `gs`. -/
noncomputable def gameNew (gs : XT) (main : PublicKey → OracleComp (World2C + SigningSpec) Forgery)
    (seed : MasterSeed) : OracleComp OracleWorld Bool :=
  (simulateQ (absorbW X72 seedDummy gs) (gameRest main seed)).run' (∅, ∅)

theorem absorbW_liftProb (gs : XT) {α : Type} (p : ProbComp α) (st : PState XofAnswer) :
    (simulateQ (absorbW X72 seedDummy gs) (liftM p : OracleComp World2C α)).run st =
      (fun a => (a, st)) <$> (liftM p : OracleComp OracleWorld α) := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure value => simp
  | query_bind input next ih =>
      rw [liftM_bind, liftM_bind, simulateQ_bind, StateT.run_bind, map_bind]
      change (simulateQ (absorbW X72 seedDummy gs)
        (liftM ((World2C).query (.inl input)))).run st >>= _ = _
      rw [simulateQ_spec_query]
      change ((fun answer => (answer, st)) <$> (liftM (OracleWorld.query (.inl input)) :
        OracleComp OracleWorld _)) >>= _ = _
      simp only [ih]
      rfl

/-- **The absorbed game**: sample `SK.seed`, then `gameNew`. -/
theorem absorbed_romGame (gs : XT) (main : PublicKey → OracleComp (World2C + SigningSpec) Forgery) :
    (simulateQ (absorbW X72 seedDummy gs) (romGame xofCut Crate2.scheme main)).run' (∅, ∅) =
      (liftM sampleMasterSeed : OracleComp OracleWorld MasterSeed) >>= gameNew gs main := by
  rw [romGame_eq, simulateQ_bind, StateT.run'_eq, StateT.run_bind, absorbW_liftProb, bind_map_left,
    map_bind]
  rfl

theorem onlyW_absorb_run (gs : XT) {α : Type} (M : OracleComp World2C α) (st : PState XofAnswer) :
    OnlyW ((simulateQ (absorbW X72 seedDummy gs) M).run st) := by
  induction M using OracleComp.inductionOn generalizing st with
  | pure value => exact OnlyW.pure' _
  | query_bind t next ih =>
      rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
      exact OnlyW.bind (onlyW_absorbW X72 seedDummy seedDummy_short gs t st) fun result =>
        ih result.1 result.2

theorem onlyW_gameNew (gs : XT) (main : PublicKey → OracleComp (World2C + SigningSpec) Forgery)
    (seed : MasterSeed) : OnlyW (gameNew gs main seed) := by
  rw [gameNew, StateT.run'_eq]
  exact OnlyW.map _ (onlyW_absorb_run gs _ _)

/-! ### Fixed answers -/

theorem fixedRom_liftHash (f : HashInput → HashOutput) {α : Type} (H : OracleComp HashSpec α) :
    simulateQ (fixedRom f) (liftM H : OracleComp OracleWorld α) = pure (evalWithAnswerFn f H) := by
  have hlift : simulateQ (fixedRom f) (liftM H : OracleComp OracleWorld α) =
      simulateQ (fun x => pure (f x) : QueryImpl HashSpec ProbComp) H :=
    QueryImpl.simulateQ_liftComp_right_eq_of_apply (fixedRom f) _ (fun _ => rfl) H
  rw [hlift]
  clear hlift
  induction H using OracleComp.inductionOn with
  | pure value => rfl
  | query_bind x next ih =>
      rw [simulateQ_bind, simulateQ_spec_query, pure_bind, ih, evalWithAnswerFn_bind,
        evalWithAnswerFn_liftM_query]

/-- The crate's honest computations, absorbed, on fixed answers: Keccak-256 reads `F`, the XOF the
table, and the private tables stay. -/
theorem fixedRom_absorb_honest (F : HashInput → HashOutput) (gs : XT) {α : Type} (H : OracleComp Spec2 α)
    (hH : Only2 H) (st : PState XofAnswer) :
    simulateQ (fixedRom F) ((simulateQ (absorbW X72 seedDummy gs) (simulateQ (hashW xofCut) H)).run st) =
      pure (evalWithAnswerFn (answerTwo F (tableFn gs)) H, st) := by
  induction H using OracleComp.inductionOn with
  | pure value => simp
  | query_bind t next ih =>
      rw [Only2, isQueryBoundP_query_bind_iff] at hH
      have hshort : ¬Long2 t := by
        rcases hH.1 with h | h
        · exact h
        · omega
      have hnext : ∀ answer, Only2 (next answer) := fun answer => by
        have := hH.2 answer
        rwa [ite_eq_right hshort] at this
      rw [simulateQ_bind, simulateQ_bind, StateT.run_bind, simulateQ_bind, simulateQ_spec_query,
        evalWithAnswerFn_bind, evalWithAnswerFn_liftM_query]
      rcases t with x | ⟨x, k⟩
      · have hx : IsShort x := not_not.mp hshort
        change simulateQ (fixedRom F) ((simulateQ (absorbW X72 seedDummy gs)
          (liftM ((World2C).query (.inr (.inl x))))).run st) >>= _ = _
        rw [simulateQ_spec_query]
        change simulateQ (fixedRom F) ((if IsShort x then forwardW (.inr x) else privateH x).run st) >>= _ = _
        rw [ite_eq_left hx]
        change simulateQ (fixedRom F) ((fun answer => (answer, st)) <$>
          (liftM (OracleWorld.query (.inr x)) : OracleComp OracleWorld _)) >>= _ = _
        rw [simulateQ_map, simulateQ_spec_query]
        change ((fun answer => (answer, st)) <$> (pure (F x) : ProbComp _)) >>= _ = _
        rw [map_pure, pure_bind]
        exact ih (F x) (hnext _)
      · have hx : X72 x := not_not.mp hshort
        change simulateQ (fixedRom F) ((simulateQ (absorbW X72 seedDummy gs)
          (xofCut k <$> liftM ((World2C).query (.inr (.inr x))))).run st) >>= _ = _
        rw [simulateQ_map, simulateQ_spec_query, StateT.run_map]
        change simulateQ (fixedRom F) ((fun result => (xofCut k result.1, result.2)) <$>
          ((liftM (OracleWorld.query (.inr (seedDummy x))) : OracleComp OracleWorld HashOutput) >>= fun _ =>
            (xAnswer X72 gs x).run st)) >>= _ = _
        simp only [xAnswer, dite_eq_left hx, StateT.run_pure, map_bind, simulateQ_bind, simulateQ_spec_query,
          simulateQ_map, simulateQ_pure]
        change ((pure (F (seedDummy x)) : ProbComp _) >>= fun _ =>
          (fun result => (xofCut k result.1, result.2)) <$> (pure (gs ⟨x, hx⟩, st) : ProbComp _)) >>= _ = _
        rw [pure_bind, map_pure, pure_bind, ih _ (hnext _)]
        simp only [answerTwo, tableFn, dite_eq_left hx]

/-! ### The adversary on fixed answers -/

section Adversary

variable (f f₂ : HashInput → HashOutput) (gs : XT)

/-- A one-oracle adversary's run with FORS's signing oracle, Keccak-256 read in `f`. -/
noncomputable def runG (sk : FORS.Seeded.SecretKey) {β : Type} (Y : OracleComp AdvSpec β) :
    ProbComp (β × QueryLog SigningSpec) :=
  simulateQ (fixedRom f) ((simulateQ (gameImplDet sk) Y).run)

theorem runG_bind (sk : FORS.Seeded.SecretKey) {β γ : Type} (Y : OracleComp AdvSpec β)
    (K : β → OracleComp AdvSpec γ) :
    runG f sk (Y >>= K) = runG f sk Y >>= fun r =>
      (fun r' => (r'.1, r.2 ++ r'.2)) <$> runG f sk (K r.1) := by
  simp only [runG, simulateQ_bind, WriterT.run_bind', simulateQ_map]
  rfl

/-- A reprogrammed world computation with FORS's signing oracle: Keccak-256 read in `f`, the region
read in `f₂`, is the computation with Keccak-256 read in `f₂` when they agree off the region. -/
theorem runG_reprog_liftWorld (R : HashInput → Prop) (hR : ∀ x, ¬R x → f₂ x = f x)
    (sk : FORS.Seeded.SecretKey) {α : Type} (X : OracleComp OracleWorld α) :
    runG f sk (simulateQ (reprogImpl R f₂) (liftWorld X)) =
      (fun a => (a, ∅)) <$> simulateQ (fixedRom f₂) X := by
  induction X using OracleComp.inductionOn with
  | pure value => simp [runG, liftWorld]
  | query_bind t next ih =>
      have e : liftWorld (liftM (OracleWorld.query t) >>= next) =
          liftM (AdvSpec.query (.inl t)) >>= fun a => liftWorld (next a) := by
        simp only [liftWorld, simulateQ_bind, simulateQ_spec_query]
        rfl
      rw [e, simulateQ_bind, runG_bind]
      simp only [ih]
      rcases t with draw | x
      · change runG f sk (simulateQ (reprogImpl R f₂) (liftM (AdvSpec.query (.inl (.inl draw))))) >>= _ = _
        simp [runG, reprogImpl, gameImplDet, fixedRom, map_bind]
        rfl
      · change runG f sk (simulateQ (reprogImpl R f₂) (liftM (AdvSpec.query (.inl (.inr x))))) >>= _ = _
        by_cases hx : R x
        · simp [runG, reprogImpl, gameImplDet, fixedRom, hx]
          rfl
        · simp [runG, reprogImpl, gameImplDet, fixedRom, hx, hR x hx]
          rfl

/-- The crate's signing oracle in the absorbed game, Keccak-256 read in `f₂`. -/
noncomputable def runL (sk : MasterSeed) {β : Type} (M : OracleComp (World2C + SigningSpec) β)
    (st : PState XofAnswer) : ProbComp ((β × QueryLog SigningSpec) × PState XofAnswer) :=
  simulateQ (fixedRom f₂) ((simulateQ (absorbW X72 seedDummy gs)
    ((simulateQ (QueryImpl.ofLift World2C (WriterT (QueryLog SigningSpec) (OracleComp World2C)) +
      Common.TwoHash.signingOracle xofCut Crate2.scheme sk) M).run)).run st)

theorem runL_bind (sk : MasterSeed) {β γ : Type} (X : OracleComp (World2C + SigningSpec) β)
    (K : β → OracleComp (World2C + SigningSpec) γ) (st : PState XofAnswer) :
    runL f₂ gs sk (X >>= K) st = runL f₂ gs sk X st >>= fun r =>
      (fun r' => ((r'.1.1, r.1.2 ++ r'.1.2), r'.2)) <$> runL f₂ gs sk (K r.1.1) r.2 := by
  simp only [runL, simulateQ_bind, WriterT.run_bind', StateT.run_bind, simulateQ_map, StateT.run_map]
  rfl

/-- The absorbed adversary, reprogrammed on `R`, with FORS's signing oracle, Keccak-256 read in `f`. -/
noncomputable def runR (R : HashInput → Prop) (sk : FORS.Seeded.SecretKey) {β : Type}
    (M : OracleComp (World2C + SigningSpec) β) (st : PState XofAnswer) :
    ProbComp ((β × PState XofAnswer) × QueryLog SigningSpec) :=
  runG f sk (simulateQ (reprogImpl R f₂) ((simulateQ (absorbAdv X72 seedDummy gs) M).run st))

theorem runR_bind (R : HashInput → Prop) (sk : FORS.Seeded.SecretKey) {β γ : Type}
    (X : OracleComp (World2C + SigningSpec) β) (K : β → OracleComp (World2C + SigningSpec) γ)
    (st : PState XofAnswer) :
    runR f f₂ gs R sk (X >>= K) st = runR f f₂ gs R sk X st >>= fun r =>
      (fun r' => (r'.1, r.2 ++ r'.2)) <$> runR f f₂ gs R sk (K r.1.1) r.1.2 := by
  rw [runR, simulateQ_bind, StateT.run_bind, simulateQ_bind, runG_bind]
  rfl

/-- **The adversary's run.** With signatures that agree, the crate's absorbed game with Keccak-256
read in `f₂` runs the adversary as FORS's game runs the absorbed adversary reprogrammed on `R`, with
Keccak-256 read in `f`. -/
theorem runL_eq (R : HashInput → Prop) (hR : ∀ x, ¬R x → f₂ x = f x) (sk : MasterSeed)
    (sk' : FORS.Seeded.SecretKey)
    (hsign : ∀ message, evalWithAnswerFn (answerTwo f₂ (tableFn gs)) (Crate2.sign sk message) =
      evalWithAnswerFn f (FORS.Seeded.sign sk' message : OracleComp HashSpec (Option Signature)))
    {β : Type} (M : OracleComp (World2C + SigningSpec) β) (st : PState XofAnswer) :
    runL f₂ gs sk M st = (fun r => ((r.1.1, r.2), r.1.2)) <$> runR f f₂ gs R sk' M st := by
  induction M using OracleComp.inductionOn generalizing st with
  | pure value => simp [runL, runR, runG]
  | query_bind t next ih =>
      rw [runL_bind, runR_bind]
      have hstep : runL f₂ gs sk (liftM ((World2C + SigningSpec).query t)) st =
          (fun r => ((r.1.1, r.2), r.1.2)) <$> runR f f₂ gs R sk' (liftM ((World2C + SigningSpec).query t)) st := by
        rcases t with u | message
        · have hL : runL f₂ gs sk (liftM ((World2C + SigningSpec).query (.inl u))) st =
              (fun r => ((r.1, ∅), r.2)) <$> simulateQ (fixedRom f₂) ((absorbW X72 seedDummy gs u).run st) := by
            rw [runL, simulateQ_spec_query]
            change simulateQ (fixedRom f₂) ((simulateQ (absorbW X72 seedDummy gs) ((fun a => (a, ∅)) <$>
              (liftM ((World2C).query u) : OracleComp World2C _))).run st) = _
            rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, simulateQ_map]
          have hR' : runR f f₂ gs R sk' (liftM ((World2C + SigningSpec).query (.inl u))) st =
              (fun a => (a, ∅)) <$> simulateQ (fixedRom f₂) ((absorbW X72 seedDummy gs u).run st) := by
            rw [runR, simulateQ_spec_query]
            exact runG_reprog_liftWorld f f₂ R hR sk' _
          rw [hL, hR', Functor.map_map]
        · have hL : runL f₂ gs sk (liftM ((World2C + SigningSpec).query (.inr message))) st =
              pure ((evalWithAnswerFn (answerTwo f₂ (tableFn gs)) (Crate2.sign sk message),
                [⟨message, evalWithAnswerFn (answerTwo f₂ (tableFn gs)) (Crate2.sign sk message)⟩]), st) := by
            simp only [runL, simulateQ_spec_query]
            change simulateQ (fixedRom f₂) ((simulateQ (absorbW X72 seedDummy gs)
              (QueryImpl.withLogging (spec := SigningSpec)
                (fun r => simulateQ (hashW xofCut) (Crate2.scheme.sign sk r)) message).run).run st) = _
            rw [QueryImpl.run_withLogging_apply, simulateQ_bind, StateT.run_bind, simulateQ_bind,
              fixedRom_absorb_honest f₂ gs (Crate2.scheme.sign sk message) (Only2.sign sk message), pure_bind]
            simp
            rfl
          have hR' : runR f f₂ gs R sk' (liftM ((World2C + SigningSpec).query (.inr message))) st =
              pure (((evalWithAnswerFn f (FORS.Seeded.sign sk' message : OracleComp HashSpec (Option Signature)),
                st), [⟨message, evalWithAnswerFn f
                  (FORS.Seeded.sign sk' message : OracleComp HashSpec (Option Signature))⟩])) := by
            rw [runR]
            change runG f sk' (simulateQ (reprogImpl R f₂) ((fun answer => (answer, st)) <$>
              (liftM (AdvSpec.query (.inr message)) : OracleComp AdvSpec _))) = _
            rw [simulateQ_map, simulateQ_spec_query]
            change runG f sk' ((fun answer => (answer, st)) <$>
              (liftM (AdvSpec.query (.inr message)) : OracleComp AdvSpec _)) = _
            rw [runG, simulateQ_map, simulateQ_spec_query, WriterT.run_map']
            change simulateQ (fixedRom f) (Prod.map (fun answer => (answer, st)) id <$>
              (Security.signingOracle sk' message).run) = _
            unfold Security.signingOracle
            rw [QueryImpl.run_withLogging_apply, simulateQ_map, simulateQ_bind, fixedRom_liftHash, pure_bind]
            rfl
          rw [hL, hR', map_pure, hsign]
      rw [hstep, bind_map_left, map_bind]
      refine bind_congr fun r => ?_
      rw [ih, Functor.map_map, Functor.map_map]

end Adversary

/-! ### One sample -/

/-- **The game on fixed answers.** When `f` programs `material` at the seed, `f₂` agrees with `f` off
the inputs that name the seed, and the XOF table carries the material, the absorbed crate's game
with Keccak-256 read in `f₂` is FORS's game after the seed, with Keccak-256 read in `f`, of the
absorbed adversary reprogrammed to read `f₂` on the inputs that name the seed. -/
theorem fixedRom_gameNew (f f₂ : HashInput → HashOutput) (gs : XT) (seed : MasterSeed) (material : Material)
    (hf : PreparedAgreement f seed material) (hoff : ∀ x, ¬SeedGuess.SeedHit x seed → f₂ x = f x)
    (hg : XofAgreement (tableFn gs) seed material)
    (main : PublicKey → OracleComp (World2C + SigningSpec) Forgery) :
    simulateQ (fixedRom f₂) (gameNew gs main seed) =
      simulateQ (fixedRom f) (gameAfterSeedDet
        (reprog (fun x => SeedGuess.SeedHit x seed) f₂ (absorb X72 seedDummy gs main)) seed) := by
  have hkey : evalWithAnswerFn (answerTwo f₂ (tableFn gs)) (Crate2.scheme.keygen seed) =
      ((evalWithAnswerFn f (FORS.Seeded.keygenFromSeed seed : OracleComp HashSpec _)).1, seed) :=
    eval_keygen hf hoff hg
  have hsign : ∀ message, evalWithAnswerFn (answerTwo f₂ (tableFn gs)) (Crate2.sign seed message) =
      evalWithAnswerFn f (FORS.Seeded.sign (evalWithAnswerFn f
        (FORS.Seeded.keygenFromSeed seed : OracleComp HashSpec _)).2 message :
          OracleComp HashSpec (Option Signature)) :=
    fun message => eval_sign hf hoff hg message
  have hver : ∀ pk forgery, evalWithAnswerFn (answerTwo f₂ (tableFn gs)) (Crate2.scheme.verify pk forgery) =
      evalWithAnswerFn f (Concrete.verify pk forgery.message forgery.signature : OracleComp HashSpec Bool) :=
    fun pk forgery => (eval_liftH _ _ _).trans (eval_verify hoff _ _ _)
  set keys := evalWithAnswerFn f (FORS.Seeded.keygenFromSeed seed : OracleComp HashSpec _)
  have hprog : simulateQ (fixedRom f) (leftProgD keys.2
      ((reprog (fun x => SeedGuess.SeedHit x seed) f₂ (absorb X72 seedDummy gs main)).main keys.1)) =
      Prod.map Prod.fst id <$> runR f f₂ gs (fun x => SeedGuess.SeedHit x seed) keys.2 (main keys.1) (∅, ∅) := by
    rw [leftProgD]
    change simulateQ (fixedRom f) ((simulateQ (gameImplDet keys.2) (simulateQ (reprogImpl _ f₂)
      (Prod.fst <$> (simulateQ (absorbAdv X72 seedDummy gs) (main keys.1)).run (∅, ∅)))).run) = _
    rw [simulateQ_map, simulateQ_map, WriterT.run_map', simulateQ_map]
    rfl
  have hverify : ∀ output : Forgery × QueryLog SigningSpec, simulateQ (fixedRom f) (verifyPart keys.1 output) =
      pure (decide (SigningTranscript.Valid output.2 ∧ ¬SigningTranscript.Contains output.2 output.1) &&
        evalWithAnswerFn f (Concrete.verify keys.1 output.1.message output.1.signature :
          OracleComp HashSpec Bool)) := by
    intro output
    rw [verifyPart, simulateQ_bind, fixedRom_liftHash, pure_bind]
    rfl
  conv_rhs => rw [gameAfterSeedDet_eq, simulateQ_bind, fixedRom_liftHash, pure_bind, simulateQ_bind, hprog]
  rw [gameNew, StateT.run'_eq, simulateQ_map, gameRest, simulateQ_bind, StateT.run_bind, simulateQ_bind,
    fixedRom_absorb_honest f₂ gs (Crate2.scheme.keygen seed) (Only2.keygen seed), pure_bind, hkey]
  dsimp only
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind]
  change (Prod.fst <$> (runL f₂ gs seed (main keys.1) (∅, ∅) >>= _)) = _
  rw [runL_eq f f₂ gs (fun x => SeedGuess.SeedHit x seed) hoff seed _ hsign, bind_map_left, map_bind,
    bind_map_left]
  refine bind_congr fun r => ?_
  dsimp only
  rw [simulateQ_bind, StateT.run_bind, simulateQ_bind,
    fixedRom_absorb_honest f₂ gs (Crate2.scheme.verify _ _) (Only2.verify _ _), pure_bind, hver, hverify]
  simp [Crate2.scheme]

/-! ### The count -/

/-- A cost of `0` or `1` a query bounds the queries of cost `1`. -/
theorem isQueryBoundP_of_queryCostAtMost {ι : Type} {spec : OracleSpec.{0, 0} ι} {α : Type}
    (cost : ι → ℕ) (hcost : ∀ t, cost t ≤ 1) (oa : OracleComp spec α) (q : ℕ)
    (h : Common.QueryCostAtMost oa cost q) : oa.IsQueryBoundP (fun t => cost t = 1) q := by
  induction oa using OracleComp.inductionOn generalizing q with
  | pure value => trivial
  | query_bind t next ih =>
      unfold Common.QueryCostAtMost at h
      rw [isQueryBound_query_bind_iff] at h
      rw [isQueryBoundP_query_bind_iff]
      have h1 := hcost t
      refine ⟨?_, fun answer => ih answer _ (h.2 answer) |>.mono ?_⟩
      · by_cases ht : cost t = 1
        · exact Or.inr (by omega)
        · exact Or.inl ht
      · split <;> omega

/-- A Keccak-256 query of the one-oracle world. -/
def HashQ : OracleWorld.Domain → Prop
  | .inl _ => False
  | .inr _ => True

instance : DecidablePred HashQ := fun t => by rcases t with _ | _ <;> unfold HashQ <;> infer_instance

theorem hashQ_liftProb {α : Type} (p : ProbComp α) :
    (liftM p : OracleComp OracleWorld α).IsQueryBoundP HashQ 0 := by
  induction p using OracleComp.inductionOn with
  | pure value => trivial
  | query_bind input next ih =>
      rw [liftM_bind]
      change ((liftM (OracleWorld.query (.inl input)) : OracleComp OracleWorld _) >>= fun answer =>
        liftM (next answer)).IsQueryBoundP HashQ 0
      exact isQueryBoundP_bind_zero _ _ ((isQueryBoundP_query_iff _ _ _).2 fun h => h.elim) ih

theorem liftWorld_bound {α : Type} (X : OracleComp OracleWorld α) {n : ℕ} (h : X.IsQueryBoundP HashQ n) :
    (liftWorld X).IsQueryBoundP AdvHash n := by
  refine IsQueryBoundP.simulateQ_of_step h (fun t ht => ?_) (fun t ht => ?_)
  · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  · rcases t with draw | x
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => h.elim
    · exact (ht trivial).elim

/-- An absorbed query makes one Keccak-256 query for a hash call, none for a private draw. -/
theorem absorbW_bound (gs : XT) (u : (World2C).Domain) (st : PState XofAnswer) :
    ((absorbW X72 seedDummy gs u).run st).IsQueryBoundP HashQ (advHashCalls (Req := Message) (.inl u)) := by
  have hprivX : ∀ x, ((privateX (W := XofAnswer) x).run st).IsQueryBoundP HashQ 0 := by
    intro x
    show IsQueryBoundP (privateX x st) HashQ 0
    unfold privateX
    split
    · trivial
    · exact (isQueryBoundP_map_iff _ _ _).2 (hashQ_liftProb _)
  rcases u with draw | x | x
  · exact (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2 fun h => h.elim)
  · change ((if IsShort x then forwardW (.inr x) else privateH x).run st).IsQueryBoundP HashQ 1
    split
    · exact (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
    · refine IsQueryBoundP.mono ?_ (Nat.zero_le 1)
      show IsQueryBoundP (privateH x st) HashQ 0
      unfold privateH
      split
      · trivial
      · exact (isQueryBoundP_map_iff _ _ _).2 (hashQ_liftProb _)
  · refine isQueryBoundP_bind (n := 1) (m := 0) ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
      fun _ _ => ?_
    unfold xAnswer
    split
    · trivial
    · exact hprivX x

/-- The absorbed adversary, reprogrammed, makes at most as many Keccak-256 queries of its own as
the two-oracle adversary makes hash calls. -/
theorem reprog_absorb_bound (R : HashInput → Prop) (value : HashInput → HashOutput) (gs : XT)
    (main : PublicKey → OracleComp (World2C + SigningSpec) Forgery) (q : ℕ)
    (hq : ∀ pk, Common.QueryCostAtMost (main pk) advHashCalls q) (pk : PublicKey) :
    ((reprog R value (absorb X72 seedDummy gs main)).main pk).IsQueryBoundP AdvHash q := by
  have hcost : ∀ t : (World2C + SigningSpec).Domain, advHashCalls t ≤ 1 := by
    rintro ((_ | _) | _) <;> simp [advHashCalls]
  have habsorb : ((simulateQ (absorbAdv X72 seedDummy gs) (main pk)).run (∅, ∅)).IsQueryBoundP AdvHash q := by
    refine IsQueryBoundP.simulateQ_run_StateT_of_step
      (isQueryBoundP_of_queryCostAtMost _ hcost _ q (hq pk)) (fun t st => ?_) (∅, ∅)
    rcases t with u | message
    · have h := liftWorld_bound _ (absorbW_bound gs u st)
      have h1 := hcost (.inl u)
      split
      · rwa [‹advHashCalls _ = 1›] at h
      · exact h.mono (by omega)
    · show IsQueryBoundP _ AdvHash 0
      exact (isQueryBoundP_map_iff _ _ _).2 ((isQueryBoundP_query_iff _ _ _).2 fun h => h.elim)
  change (simulateQ (reprogImpl R value)
    ((simulateQ (absorbAdv X72 seedDummy gs) (main pk)).run' (∅, ∅))).IsQueryBoundP AdvHash q
  refine IsQueryBoundP.simulateQ_of_step (p := AdvHash) ?_ (fun t ht => ?_) (fun t ht => ?_)
  · rw [StateT.run'_eq]
    exact (isQueryBoundP_map_iff _ _ _).2 habsorb
  · rcases t with (draw | x) | message
    · exact ht.elim
    · exact isQueryBoundP_bind (n := 1) (m := 0) ((isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos)
        (fun _ _ => trivial)
    · exact ht.elim
  · rcases t with (draw | x) | message
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (ht h).elim
    · exact (ht trivial).elim
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h => (ht h).elim

/-- Every run of the game after the seed counts at most `keygenHashCost + q + V`. -/
theorem gameAfterSeedAdv_count_le (adversary : Adversary) (q V : ℕ)
    (hq : ∀ pk, (adversary.main pk).IsQueryBoundP AdvHash q)
    (hV : ∀ pk message signature,
      (Concrete.verify pk message signature : OracleComp HashSpec Bool).IsQueryBoundP (fun _ => True) V)
    (seed : MasterSeed) :
    ∀ result ∈ support (gameAfterSeedAdv adversary seed), result.2 ≤ Prefix.keygenHashCost + q + V := by
  intro result hgame
  rw [gameAfterSeedAdv, mem_support_bind_iff] at hgame
  obtain ⟨keys, _, hgame⟩ := hgame
  rw [mem_support_bind_iff] at hgame
  obtain ⟨output, houtput, hverify⟩ := hgame
  have hcalls := counted_le_of_isQueryBoundP AdvHash _ q (hq keys.1) _
    (fst_mem_support_writer_run _ _ output houtput)
  rw [verifyAdv, support_map] at hverify
  obtain ⟨checked, hchecked, rfl⟩ := hverify
  rw [countHashQueries_liftM] at hchecked
  have hchecks := counted_le_of_isQueryBoundP (fun _ => True) _ V (hV _ _ _) _
    (mem_support_of_mem_support_liftComp _ _ _ hchecked)
  show Prefix.keygenHashCost + output.1.2 + checked.2 ≤ _
  omega

/-! ### The seed's entries programmed independently -/

/-- `preparedCache` with the seed's entries programmed from the material `N`. -/
noncomputable def preparedCacheN (material N : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels) :
    QueryCache HashSpec :=
  programGraphCache (parameter material) (GraphCorrectness.materialOts material)
    (GraphCorrectness.materialFts material) (graphOrder (PrunedGraph.active (parameter material)))
    (labelsOf material answers) (programCache ∅ seed N)

theorem programGraphCache_congr_at (parameter : PublicParameter)
    (otsSecret : Layer → TreeIndex → LeafIndex → ChainIndex → Digest) (ftsSecret : ForsSecrets)
    (positions : List Position) (labels : CanonicalGraphLabels) {c₁ c₂ : QueryCache HashSpec}
    {x : HashInput} (h : c₁ x = c₂ x) :
    programGraphCache parameter otsSecret ftsSecret positions labels c₁ x =
      programGraphCache parameter otsSecret ftsSecret positions labels c₂ x := by
  induction positions generalizing c₁ c₂ with
  | nil => exact h
  | cons first rest ih =>
      refine ih ?_
      by_cases hx : x = canonicalGraphInput parameter otsSecret ftsSecret first labels
      · subst hx
        rw [QueryCache.cacheQuery_self, QueryCache.cacheQuery_self]
      · rw [QueryCache.cacheQuery_of_ne _ _ hx, QueryCache.cacheQuery_of_ne _ _ hx, h]

theorem programCache_offSeed (seed : MasterSeed) (material : Material) {x : HashInput}
    (hx : ¬SeedGuess.SeedHit x seed) : programCache ∅ seed material x = none :=
  (programCache_other ∅ seed material x (fun h => hx (.inr ⟨0, h.symm⟩)) (fun h => hx (.inr ⟨1, h.symm⟩))
    (fun _ h => hx (.inl ⟨_, _, h.symm⟩))).trans rfl

/-- The two prepared answer functions agree off the inputs that name the seed. -/
theorem extend_preparedCacheN (material N : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels)
    (table : Eager.Table) {x : HashInput} (hx : ¬SeedGuess.SeedHit x seed) :
    extend (preparedCacheN material N seed answers) table x = extend (preparedCache material seed answers) table x := by
  unfold extend
  rw [preparedCacheN, preparedCache, programGraphCache_congr_at _ _ _ _ _
    ((programCache_offSeed seed N hx).trans (programCache_offSeed seed material hx).symm)]

/-- **One sample of the absorbed game.** With the seed's entries programmed from `N`, the XOF table
`gs'` carrying `material` and equal to `gs` off the inputs that name the seed, the absorbed crate's
game wins at most as often as the seed-free capped run of the absorbed adversary with `gs` at the
count `keygenHashCost + q + V`, plus naming the seed or `SK.prf` in that run. -/
theorem sample_le (gs gs' : XT) (material N : Material) (seed : MasterSeed) (answers : CanonicalGraphLabels)
    (table : Eager.Table) (rnd : RTable) (main : PublicKey → OracleComp (World2C + SigningSpec) Forgery)
    (q V : ℕ) (hq : ∀ pk, Common.QueryCostAtMost (main pk) advHashCalls q)
    (hV : ∀ pk message signature,
      (Concrete.verify pk message signature : OracleComp HashSpec Bool).IsQueryBoundP (fun _ => True) V)
    (hg : XofAgreement (tableFn gs') seed material) (hgs : ∀ y : XIn X72, ¬NamesSeed seed y.1 → gs' y = gs y) :
    Pr{let b ← (simulateQ (fixedRom (extend (preparedCacheN material N seed answers)
        (plant (prf material) (SeedModel.parameter material) table rnd))) (gameNew gs' main seed))}[b = true] ≤
      Pr{let x ← (detRun (internalize (absorb X72 seedDummy gs main)) (Prefix.keygenHashCost + q + V) material
          answers table rnd)}[Win x] +
        Pr{let result ← (detRun (internalize (absorb X72 seedDummy gs main))
          (Prefix.keygenHashCost + q + V) material answers table rnd)}[
          Hits (Marked seed (prf material)) result.2] := by
  set table' := plant (prf material) (SeedModel.parameter material) table rnd
  set f₂ := extend (preparedCacheN material N seed answers) table'
  set A₁ := reprog (fun x => SeedGuess.SeedHit x seed) f₂ (absorb X72 seedDummy gs' main)
  rw [fixedRom_gameNew (extend (preparedCache material seed answers) table') f₂ gs' seed material
    (sample_agreement material seed answers table') (fun x hx => extend_preparedCacheN material N seed answers
      table' hx) hg main, ← fst_gameAfterSeedAdv, simulateQ_map, prEvent_map]
  refine le_trans (le_of_eq (prEvent_congr_of_support _ _ _ fun result hresult =>
    ⟨fun h => ⟨h, gameAfterSeedAdv_count_le A₁ q V (reprog_absorb_bound _ f₂ gs' main q hq) hV seed result
      (support_simulateQ_subset _ _ hresult)⟩, And.left⟩))
    (per_sample_absorb X72 seedDummy f₂ gs gs' material seed answers table rnd seedDummy_short
      (fun _ hx => seedDummy_seedHit hx) hgs main _)

end FORS.Security.TwoOracle

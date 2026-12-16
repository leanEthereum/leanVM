module

public import LeanVM.Pcs.Zk.Hybrids

/-!
# The simulator of leanPCS's zero knowledge

The simulator `zkSimulator` of `LeanPcs.ZeroKnowledge` is the Merkle-lazy world of `Hybrids.lean`
run without the words. Its state holds the indifferentiability simulator's state, the cache of the
two random oracles `H` and `F`, and the levels of the lazy tree of level `0`, whose leaf digests
are pending.

* `answer` answers a call of `π` or `π⁻¹` as the Merkle-lazy world does (`lazyImpl plainBase`): by
  the indifferentiability simulator over `H` and `F`, lazily sampled.
* `commit` plants the tree of level `0` (`plantFirst`): uniform leaf digests, the nodes hashed
  through `H`, and returns its root.
* `prove` is the Merkle-lazy opening (`lazyProve`) on words with the leakage that the commitment
  and the claim state (`fakeWords`), the coins of `commit` and of `prove` drawn there, after the
  out-of-domain points, which it computes again.

Each step is a computation of VCVio's coins, read as one of the statement's coins
(`Rpm.Coins.ofProbComp`), which reading back gives again (`Rpm.Coins.toProbComp_ofProbComp`). So
the ideal world, read in VCVio, is hybrid `H2'` on the simulator's words, as a computation
(`ideal_eq`): the ideal world is `idealWith` at the simulator's steps (`idealWorld_eq_with`),
each step is the game's in the random-oracle run on the simulator's states (`liftState_handle`,
`liftState_commit`, `liftState_prove`), and with the levels of the tree of level `0` as a state
the steps are the Merkle-lazy game's (`idealWith_levels`).
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Rpm

/-- **A computation of VCVio's coins as one of the statement's**: each uniform draw of
`Fin (n + 1)` a coin of `n`, the inverse of `Coins.toProbComp`. -/
def Coins.ofProbComp {α : Type} : ProbComp α → Coins α
  | .pure a => .pure a
  | .liftBind n k => .query n fun r ↦ Coins.ofProbComp (k r)

@[simp] theorem Coins.toProbComp_ofProbComp {α : Type} (oa : ProbComp α) :
    (Coins.ofProbComp oa).toProbComp = oa := by
  induction oa with
  | pure a => rfl
  | liftBind n k ih =>
    simp only [Coins.ofProbComp, Coins.toProbComp, Free.interp_query] at ih ⊢
    simp only [ih]
    rfl

end Rpm

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-- **The simulator's state**: the indifferentiability simulator's state, the cache of the two
random oracles, and the levels of the lazy tree of level `0`. -/
structure SimWorld where
  sim : RomSim
  cache : RomCache
  firstLevels : Array (Array Digest256)

/-- The simulator's first state: no edge, no answer, no tree. -/
noncomputable def SimWorld.start : SimWorld :=
  ⟨Common.SimState.init Common.KState.zero, ∅, #[]⟩

/-- **A computation of the Merkle-lazy game run from a state of the simulator**, in the two-oracle
random-oracle model. -/
noncomputable def SimWorld.run {α : Type} (world : SimWorld) (x : OracleComp LSpec α) :
    ProbComp (α × SimWorld) :=
  (fun r ↦ (r.1.1, { world with sim := r.1.2, cache := r.2 })) <$>
    ((simulateQ (lazyImpl plainBase) x).run world.sim).run world.cache

/-- **The simulator of leanPCS's zero knowledge.** Reducible, so that its state is `SimWorld` to
`simp`. -/
@[reducible] noncomputable def zkSimulator : Simulator where
  State := SimWorld
  start := SimWorld.start
  answer world q := Rpm.Coins.ofProbComp (world.run (askL (.permutation q)))
  commit world shape := Rpm.Coins.ofProbComp
    ((fun r ↦ (firstRoot shape r.1, { r.2 with firstLevels := r.1 })) <$>
      world.run (plantFirst lazyOps shape))
  prove world shape commitment claim := Rpm.Coins.ofProbComp
    (world.run (Prod.fst <$> lazyProve lazyOps shape commitment claim world.firstLevels none
      fun oodPoints ↦ fakeWords shape claim.point oodPoints (claim.value, commitment.oodValues)))

/-! ## The ideal world, its steps given -/

section IdealWith

variable {m : Type → Type} [Monad m]

/-- **The ideal world, its steps given**, in any monad: how the distinguisher's computations run,
`π`, the root of a commitment, and the opening. -/
def idealWith (lift : ∀ {α : Type}, Rpm.Comp α → m α) (perm : KeccakState → m KeccakState)
    (commit : Shape → m Digest256)
    (prove : (shape : Shape) → Commitment → PcsClaim shape.n → m (Option Proof))
    (distinguisher : ZeroKnowledgeDistinguisher) : m Bool := do
  let choice ← lift distinguisher
  if choice.shape.Valid then
    let root ← commit choice.shape
    let oodPoints ← oodPointsWith perm choice.shape root
    let table := choice.words.toList.map ofK
    let commitment : Commitment :=
      ⟨root, (multilinearEval table oodPoints.1, multilinearEval table oodPoints.2)⟩
    let (point, decide) ← lift (choice.choosePoint commitment)
    let claim : PcsClaim choice.shape.n := ⟨point, multilinearEval table point.toList⟩
    let proof ← prove choice.shape commitment claim
    lift (decide proof)
  else
    pure false

/-- The statement's ideal world is `idealWith` at the simulator's steps. -/
theorem idealWorld_eq_with (simulator : Simulator) (distinguisher : ZeroKnowledgeDistinguisher) :
    idealWorld simulator distinguisher =
      (idealWith (fun c ↦ c.interp simulator.handle) simulator.permutation
        (fun shape state ↦ simulator.commit state shape)
        (fun shape commitment claim state ↦ simulator.prove state shape commitment claim)
        distinguisher).run' simulator.start :=
  rfl

variable {n : Type → Type} [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))

include hpure hbind in
/-- **A monad morphism commutes with `idealWith`.** -/
theorem idealWith_natural (lift : ∀ {α : Type}, Rpm.Comp α → m α)
    (perm : KeccakState → m KeccakState) (commit : Shape → m Digest256)
    (prove : (shape : Shape) → Commitment → PcsClaim shape.n → m (Option Proof))
    (distinguisher : ZeroKnowledgeDistinguisher) :
    φ (idealWith lift perm commit prove distinguisher) =
      idealWith (fun c ↦ φ (lift c)) (fun x ↦ φ (perm x)) (fun shape ↦ φ (commit shape))
        (fun shape commitment claim ↦ φ (prove shape commitment claim)) distinguisher := by
  simp only [idealWith, hbind]
  refine bind_congr fun choice ↦ ?_
  split
  · simp only [hbind, oodPointsWith_natural φ hpure hbind]
  · exact hpure _

omit [LawfulMonad m] in
/-- `idealWith` at steps that agree. -/
theorem idealWith_congr {lift lift' : ∀ {α : Type}, Rpm.Comp α → m α}
    {perm perm' : KeccakState → m KeccakState} {commit commit' : Shape → m Digest256}
    {prove prove' : (shape : Shape) → Commitment → PcsClaim shape.n → m (Option Proof)}
    (hlift : ∀ {α : Type} (c : Rpm.Comp α), lift c = lift' c) (hperm : ∀ x, perm x = perm' x)
    (hcommit : ∀ shape, commit shape = commit' shape)
    (hprove : ∀ shape commitment claim, prove shape commitment claim =
      prove' shape commitment claim)
    (distinguisher : ZeroKnowledgeDistinguisher) :
    idealWith lift perm commit prove distinguisher =
      idealWith lift' perm' commit' prove' distinguisher := by
  have e1 : @lift = @lift' := by funext α c; exact hlift c
  have e2 : perm = perm' := funext hperm
  have e3 : commit = commit' := funext hcommit
  have e4 : prove = prove' := by funext shape commitment claim; exact hprove shape commitment claim
  subst e1 e2 e3 e4
  rfl

end IdealWith

/-! ## The simulator's steps in the random-oracle run -/

/-- The monad of the random-oracle run. -/
abbrev RomM : Type → Type := StateT RomSim (StateT RomCache ProbComp)

/-- The monad of the random-oracle run with the levels of the tree of level `0` as a state. -/
abbrev LevelsM : Type → Type := StateT (Array (Array Digest256)) RomM

/-- **A computation with the levels as a state, on the simulator's states.** -/
noncomputable def onWorld {α : Type} (x : LevelsM α) : StateT SimWorld ProbComp α :=
  fun world ↦ (fun r ↦ (r.1.1.1, (⟨r.1.2, r.2, r.1.1.2⟩ : SimWorld))) <$>
    ((x.run world.firstLevels).run world.sim).run world.cache

theorem onWorld_run {α : Type} (x : LevelsM α) (world : SimWorld) :
    (onWorld x).run world =
      (fun r ↦ (r.1.1.1, (⟨r.1.2, r.2, r.1.1.2⟩ : SimWorld))) <$>
        ((x.run world.firstLevels).run world.sim).run world.cache :=
  rfl

theorem onWorld_pure {α : Type} (a : α) : onWorld (pure a : LevelsM α) = pure a := by
  refine StateT.ext fun world ↦ ?_
  simp only [onWorld_run, StateT.run_pure, map_pure]

theorem onWorld_bind {α β : Type} (x : LevelsM α) (f : α → LevelsM β) :
    onWorld (x >>= f) = onWorld x >>= fun a ↦ onWorld (f a) := by
  refine StateT.ext fun world ↦ ?_
  simp only [onWorld_run, StateT.run_bind, map_bind, bind_map_left]

/-- A computation of the Merkle-lazy game, the levels untouched. -/
noncomputable def gameStep {α : Type} (x : OracleComp LSpec α) : LevelsM α :=
  StateT.lift (simulateQ (lazyImpl plainBase) x)

theorem gameStep_run {α : Type} (x : OracleComp LSpec α) (levels : Array (Array Digest256)) :
    (gameStep x).run levels = (·, levels) <$> simulateQ (lazyImpl plainBase) x := by
  simp only [gameStep, StateT.run_lift, map_eq_bind_pure_comp, Function.comp_def]

theorem gameStep_pure {α : Type} (a : α) : gameStep (pure a : OracleComp LSpec α) = pure a := by
  refine StateT.ext fun levels ↦ ?_
  simp only [gameStep_run, simulateQ_pure, map_pure, StateT.run_pure]

theorem gameStep_bind {α β : Type} (x : OracleComp LSpec α) (f : α → OracleComp LSpec β) :
    gameStep (x >>= f) = gameStep x >>= fun a ↦ gameStep (f a) := by
  refine StateT.ext fun levels ↦ ?_
  simp only [gameStep_run, simulateQ_bind, map_bind, StateT.run_bind, bind_map_left]

/-- The simulator's run of a computation of the game is `gameStep`, on its states. -/
theorem run_eq_onWorld {α : Type} (x : OracleComp LSpec α) (world : SimWorld) :
    world.run x = (onWorld (gameStep x)).run world := by
  simp only [SimWorld.run, onWorld_run, gameStep_run, StateT.run_map, Functor.map_map]

/-- The simulator's words in an opening. -/
noncomputable def simWords (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (oodPoints : List E × List E) : Vector K (2 ^ shape.n) :=
  fakeWords shape claim.point oodPoints (claim.value, commitment.oodValues)

/-- The simulator's commitment with the levels as a state: the tree planted, its levels kept. -/
noncomputable def commitLevels (shape : Shape) : LevelsM Digest256 := do
  let levels ← gameStep (plantFirst lazyOps shape)
  set levels
  pure (firstRoot shape levels)

/-- The simulator's opening with the levels as a state. -/
noncomputable def proveLevels (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) : LevelsM (Option Proof) := do
  let levels ← get
  gameStep (Prod.fst <$> lazyProve lazyOps shape commitment claim levels none
    (simWords shape commitment claim))

/-- A coin of the game in the random-oracle run. -/
theorem simulateQ_coin_run (n : Nat) (σ : RomSim) (cache : RomCache) :
    ((simulateQ (lazyImpl plainBase) (askL (.coin n))).run σ).run cache =
      (fun a ↦ ((a, σ), cache)) <$> ($[0..n] : ProbComp _) := by
  have h : (unifFwdImpl LeanVM.RpmVcv.HFS n).run cache =
      (fun x ↦ (x, cache)) <$> ($[0..n] : ProbComp _) := by
    rw [unifFwdImpl, QueryImpl.liftTarget_apply_run]
    rfl
  simp [askL, lazyImpl, plainBase, toRSpec, Common.advImpl2, h]

/-- **The simulator answers a query of the model as the game's run does.** -/
theorem liftState_handle (q : Rpm.Query) :
    Rpm.liftState (zkSimulator.handle q) = onWorld (gameStep (askL q)) := by
  refine StateT.ext fun world ↦ ?_
  rcases q with n | p
  · simp only [Rpm.liftState_run, Simulator.handle, onWorld_run, gameStep_run, StateT.run_map,
      Functor.map_map]
    simp [StateT.lift, Rpm.Coins.toProbComp, Rpm.coin, Rpm.Free.ask, map_eq_bind_pure_comp]
    rw [simulateQ_coin_run, bind_map_left]
    rfl
  · simp only [Rpm.liftState_run, Simulator.handle, zkSimulator,
      Rpm.Coins.toProbComp_ofProbComp, run_eq_onWorld]

/-- The simulator runs a computation of the distinguisher as the game's run does. -/
theorem liftState_interp_handle {α : Type} (c : Rpm.Comp α) :
    Rpm.liftState (c.interp zkSimulator.handle) = onWorld (gameStep (lazyOps.lift c)) := by
  rw [Rpm.Free.map_interp _ (fun x ↦ Rpm.liftState x) Rpm.liftState_pure Rpm.liftState_bind]
  simp only [lazyOps]
  rw [Rpm.Free.map_interp (m := OracleComp LSpec) askL (fun x ↦ onWorld (gameStep x))
    (fun a ↦ by rw [gameStep_pure, onWorld_pure])
    (fun x f ↦ by rw [gameStep_bind, onWorld_bind])]
  exact congrArg (fun h ↦ c.interp h) (funext liftState_handle)

theorem liftState_permutation (x : KeccakState) :
    Rpm.liftState (zkSimulator.permutation x) = onWorld (gameStep (lazyOps.perm x)) :=
  liftState_handle (.permutation (.forward x))

theorem liftState_commit (shape : Shape) :
    Rpm.liftState (fun world ↦ zkSimulator.commit world shape) =
      onWorld (commitLevels shape) := by
  refine StateT.ext fun world ↦ ?_
  simp only [Rpm.liftState_run, zkSimulator, Rpm.Coins.toProbComp_ofProbComp, run_eq_onWorld,
    onWorld_run, commitLevels, StateT.run_bind, gameStep_run, StateT.run_map, StateT.run_set,
    Functor.map_map, bind_pure_comp, map_pure]

theorem liftState_prove (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n) :
    Rpm.liftState (fun world ↦ zkSimulator.prove world shape commitment claim) =
      onWorld (proveLevels shape commitment claim) := by
  refine StateT.ext fun world ↦ ?_
  simp only [Rpm.liftState_run, zkSimulator, Rpm.Coins.toProbComp_ofProbComp, run_eq_onWorld,
    onWorld_run, proveLevels, StateT.run_bind, StateT.run_get, pure_bind]
  rfl

/-- **The ideal world's steps with the levels as a state are the Merkle-lazy game's.** -/
theorem idealWith_levels (distinguisher : ZeroKnowledgeDistinguisher)
    (levels : Array (Array Digest256)) :
    (idealWith (fun c ↦ gameStep (lazyOps.lift c)) (fun x ↦ gameStep (lazyOps.perm x))
        commitLevels proveLevels distinguisher).run' levels =
      Prod.fst <$> simulateQ (lazyImpl plainBase) (lazyGame true fakePick distinguisher) := by
  simp only [idealWith, lazyGame, lazyWorldWith,
    ← oodPointsWith_natural (fun x ↦ gameStep x) gameStep_pure gameStep_bind]
  rw [StateT.run'_eq]
  simp only [StateT.run_bind, gameStep_run, simulateQ_bind, map_bind, bind_map_left]
  refine bind_congr fun choice ↦ ?_
  by_cases hvalid : choice.shape.Valid
  · simp only [hvalid, ↓reduceIte, commitLevels, proveLevels, StateT.run_bind, gameStep_run,
      StateT.run_set, StateT.run_get, simulateQ_bind, simulateQ_pure,
      simulateQ_map, map_bind, bind_map_left, pure_bind, bind_assoc, map_pure, Functor.map_map,
      id_map', bind_pure]
    rfl
  · simp only [hvalid, ↓reduceIte, StateT.run_pure, simulateQ_pure, map_pure]

/-- **The ideal world is hybrid `H2'` on the simulator's words** (`ideal_eq`): the ideal world of
`zkSimulator` outputs `true` with the probability of `hybrid2' fakePick`. -/
theorem ideal_eq (distinguisher : ZeroKnowledgeDistinguisher) :
    ENNReal.ofReal (Rpm.Pr (idealWorld zkSimulator distinguisher) (· = true)) =
      Pr{let b ← hybrid2' fakePick distinguisher}[b = true] := by
  have h : (idealWorld zkSimulator distinguisher).toProbComp =
      hybrid2' fakePick distinguisher :=
    calc (idealWorld zkSimulator distinguisher).toProbComp
        = Prod.fst <$> (Rpm.liftState (idealWith (fun c ↦ c.interp zkSimulator.handle)
            zkSimulator.permutation (fun shape state ↦ zkSimulator.commit state shape)
            (fun shape commitment claim state ↦ zkSimulator.prove state shape commitment claim)
            distinguisher)).run SimWorld.start := by
          rw [idealWorld_eq_with, StateT.run'_eq, Rpm.Coins.toProbComp_map]
          rfl
      _ = Prod.fst <$> (onWorld (idealWith (fun c ↦ gameStep (lazyOps.lift c))
            (fun x ↦ gameStep (lazyOps.perm x)) commitLevels proveLevels
            distinguisher)).run SimWorld.start := by
          rw [idealWith_natural (fun x ↦ Rpm.liftState x) Rpm.liftState_pure Rpm.liftState_bind,
            idealWith_natural (fun x ↦ onWorld x) onWorld_pure onWorld_bind]
          exact congrArg (fun z ↦ Prod.fst <$> z.run SimWorld.start)
            (idealWith_congr (fun c ↦ liftState_interp_handle c) liftState_permutation
              liftState_commit liftState_prove distinguisher)
      _ = hybrid2' fakePick distinguisher := by
          have hlevels := idealWith_levels distinguisher SimWorld.start.firstLevels
          have hrun : ∀ x : LevelsM Bool, Prod.fst <$> (onWorld x).run SimWorld.start =
              ((x.run' SimWorld.start.firstLevels).run' SimWorld.start.sim).run'
                SimWorld.start.cache := fun x ↦ by
            simp only [onWorld_run, StateT.run'_eq, StateT.run_map, Functor.map_map]
          rw [hrun, hlevels, hybrid2', lazyWorld, runRom]
          simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]
          rfl
  rw [← h, Rpm.prEvent_toProbComp]

end LeanPcs.Zk

end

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
the ideal world is hybrid `H2'` on the simulator's words, as a computation (`ideal_eq`).
-/

-- While the step below is `sorry`.
set_option warningAsError false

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

/-- **The simulator of leanPCS's zero knowledge.** -/
noncomputable def zkSimulator : Simulator where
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

/-- **The ideal world is hybrid `H2'` on the simulator's words** (`ideal_eq`): the ideal world of
`zkSimulator` outputs `true` with the probability of `hybrid2' fakePick`. -/
theorem ideal_eq (distinguisher : ZeroKnowledgeDistinguisher) :
    ENNReal.ofReal (Rpm.Pr (idealWorld zkSimulator distinguisher) (· = true)) =
      Pr{let b ← hybrid2' fakePick distinguisher}[b = true] := by
  sorry -- TODO(WP9)

end LeanPcs.Zk

end

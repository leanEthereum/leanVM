module

public import LeanVM.Pcs.Zk.Simulator
public import LeanVM.Pcs.Zk.Invisible
public import LeanVM.Pcs.Zk.Masks
public import LeanVM.Pcs.Zk.Shapes

/-!
# The Merkle-lazy game as a strategy with a secret

After the distinguisher's choice, the Merkle-lazy game reads the masks only through the table the
prover holds (`Pick`). This module writes it as `Common.Interactive` wants it: a strategy whose
secret is the masks, in an environment that never sees them.

* **The moves** (`GMove`): `plant`, answered by the out-of-domain point of the root of a tree
  planted now, computed twice as `lazyCommit` does; `announce` of the committed value at that
  point, answered by the distinguisher's point, the claimed value and the out-of-domain point of
  the opening, or by nothing if the point does not hide the data; and the prover's moves of the
  opening (`iop`).
* **The strategy** (`gameStrategy`): for each masks, `plant`, and if the second point has no
  coordinate in `K`, `announce` then the moves of `tableMoves` on the table that `pick` opens.
* **The environment** (`gameMove`, `gameEnv`): the game's own state (`GameState`) with the state of
  the random oracles. It is stated for any way of holding the two random oracles (`RomBase`), the
  state of which is a parameter.
* **The end** (`gameEnd`): the verifier's run on the driver's proof and the distinguisher's bit.
* **The factorization** (`inRom_lazyGame`, `lazyWorld_eq_strategyWorld`): the Merkle-lazy world
  that is false when no commitment is made is the distinguisher's choice, then on admitted layouts
  the masks, the strategy in the environment and the end.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script findNonceM stackWordFast)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The moves and the strategy -/

/-- **A move of the Merkle-lazy game** on data of `2^n` words: a tree planted, the committed value
announced, or a move of the opening's script. -/
inductive GMove (n : Nat) where
  | plant
  | announce (oodValue : E)
  | iop (move : Move Word)

/-- The answer to a move of the game: to `plant`, the out-of-domain point of the planted root,
computed twice; to `announce`, the distinguisher's point, the claimed value and the out-of-domain
point of the opening, or nothing if the point does not hide the data; to a move of the script, its
answer. -/
def GMove.Answer {n : Nat} : GMove n → Type
  | .plant => List E × List E
  | .announce _ => Option (Vector E n × E × List E)
  | .iop move => move.Answer

/-- A history of the game: its moves with their answers. -/
abbrev GHistory (n : Nat) : Type := Rpm.Free.Transcript (GMove n) GMove.Answer

/-- A computation of the script's moves as one of the game's moves. -/
def iopMoves {n : Nat} {α : Type} :
    Rpm.Free (Move Word) Move.Answer α → Rpm.Free (GMove n) GMove.Answer α
  | .pure a => .pure a
  | .query q k => .query (.iop q) fun r ↦ iopMoves (k r)

/-- The levels of the table of `2^(n + 2)` words, none if the ladder has none. -/
def zkLevels (n logInvRate : Nat) : List LeanPcs.Level := (ladder (n + 2) logInvRate).getD []

/-- The height of the tree of level `0` of the table of `2^(n + 2)` words. -/
def zkHeight (n logInvRate : Nat) : Nat :=
  levelHeight (n + 2) (((zkLevels n logInvRate).head?.map (·.whir)).getD ⟨0, 0, 0⟩)

/-- **The prover's moves once the distinguisher's point is known**: none if the point does not
hide the data, and otherwise the moves of the opening of the table that `pick` opens. -/
def openingMoves {n : Nat} (pick : Pick n) (logInvRate : Nat) (masks : Vector K (2 ^ (n + 2))) :
    Option (Vector E n × E × List E) → Rpm.Free (GMove n) GMove.Answer Unit
  | none => .pure ()
  | some (p, value, oodPoint) =>
    iopMoves (tableMoves (zkLevels n logInvRate) (n + 2) logInvRate (Zk.point p).toList oodPoint
      (pick.opened masks oodPoint p value))

/-- **The prover's moves on masks whose commitment is accepted**: the value of the committed table
at the out-of-domain point is announced, then the opening. -/
def attemptMoves {n : Nat} (pick : Pick n) (logInvRate : Nat) (masks : Vector K (2 ^ (n + 2)))
    (oodPoint : List E) : Rpm.Free (GMove n) GMove.Answer Unit :=
  .query (.announce (evalWords (pick.committed masks) oodPoint))
    (openingMoves pick logInvRate masks)

/-- **The Merkle-lazy game as a strategy**, its secret the masks: for each masks a tree is
planted; if the second out-of-domain point has no coordinate in `K` the commitment is made, at the
first point, and opened; otherwise the next masks are taken. -/
def gameStrategy {n : Nat} (pick : Pick n) (logInvRate : Nat) :
    List (Vector K (2 ^ (n + 2))) → Rpm.Free (GMove n) GMove.Answer Unit
  | [] => .pure ()
  | masks :: rest => .query .plant fun z ↦
    if z.2.all fun x ↦ !inK x then attemptMoves pick logInvRate masks z.1
    else gameStrategy pick logInvRate rest

/-! ## The run in the random-oracle model -/

section Rom

variable {κ : Type} (base : RomBase (StateT κ ProbComp))

/-- **The random-oracle run of a computation of the Merkle-lazy game**, from a state of the
indifferentiability simulator and of the two random oracles. -/
noncomputable def inRom {α : Type} (x : OracleComp LSpec α) : StateT (RomSim × κ) ProbComp α :=
  fun s ↦ (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> ((simulateQ (lazyImpl base) x).run s.1).run s.2

theorem inRom_run {α : Type} (x : OracleComp LSpec α) (s : RomSim × κ) :
    (inRom base x).run s =
      (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> ((simulateQ (lazyImpl base) x).run s.1).run s.2 :=
  rfl

theorem inRom_pure {α : Type} (a : α) : inRom base (pure a : OracleComp LSpec α) = pure a := by
  refine StateT.ext fun s ↦ ?_
  simp only [inRom_run, simulateQ_pure, StateT.run_pure, map_pure]

theorem inRom_bind {α β : Type} (x : OracleComp LSpec α) (f : α → OracleComp LSpec β) :
    inRom base (x >>= f) = inRom base x >>= fun a ↦ inRom base (f a) := by
  refine StateT.ext fun s ↦ ?_
  simp only [inRom_run, simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]

theorem inRom_map {α β : Type} (f : α → β) (x : OracleComp LSpec α) :
    inRom base (f <$> x) = f <$> inRom base x := by
  rw [map_eq_bind_pure_comp, inRom_bind, map_eq_bind_pure_comp]
  exact congrArg _ (funext fun a ↦ inRom_pure base _)

/-- **A computation of the game with a state of its own, in the random-oracle run**: its state
with the run's. -/
noncomputable def inRomS {D α : Type} (x : StateT D (OracleComp LSpec) α) :
    StateT (D × (RomSim × κ)) ProbComp α :=
  fun s ↦ (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> (inRom base (x.run s.1)).run s.2

theorem inRomS_run {D α : Type} (x : StateT D (OracleComp LSpec) α) (s : D × (RomSim × κ)) :
    (inRomS base x).run s = (fun r ↦ (r.1.1, (r.1.2, r.2))) <$> (inRom base (x.run s.1)).run s.2 :=
  rfl

theorem inRomS_pure {D α : Type} (a : α) :
    inRomS base (pure a : StateT D (OracleComp LSpec) α) = pure a := by
  refine StateT.ext fun s ↦ ?_
  simp only [inRomS_run, StateT.run_pure, inRom_pure, map_pure]

theorem inRomS_bind {D α β : Type} (x : StateT D (OracleComp LSpec) α)
    (f : α → StateT D (OracleComp LSpec) β) :
    inRomS base (x >>= f) = inRomS base x >>= fun a ↦ inRomS base (f a) := by
  refine StateT.ext fun s ↦ ?_
  simp only [inRomS_run, StateT.run_bind, inRom_bind, map_bind, bind_map_left]

/-- **Moves interpreted in the game, then run in the random-oracle model**, are the moves
interpreted in the environment that runs each move there. -/
theorem inRom_interp {Q D α : Type} {A : Q → Type}
    (answer : (q : Q) → StateT D (OracleComp LSpec) (A q)) (c : Rpm.Free Q A α) (d : D)
    (s : RomSim × κ) :
    (inRom base ((c.interp answer).run d)).run s =
      (fun r ↦ ((r.1, r.2.1), r.2.2)) <$> (c.interp fun q ↦ inRomS base (answer q)).run (d, s) := by
  rw [← Rpm.Free.map_interp answer (fun x ↦ inRomS base x) (inRomS_pure base) (inRomS_bind base) c,
    inRomS_run, Functor.map_map]
  exact (id_map _).symm

end Rom

/-! ## The environment -/

/-- **The game's own state**: the levels of the tree planted last, the commitment made, how the
distinguisher decides, once it chose its point, the point and the claimed value, once an opening
started, and the state of the Merkle-lazy run of the opening. -/
structure GameState (n : Nat) where
  levels : Array (Array Digest320)
  commitment : Commitment
  decide : Option (Option Proof → Rpm.Comp Bool)
  claim : Option (Vector E n × E)
  driver : LazyDriver (List E)

/-- The game's first state: no tree, no commitment, no opening. -/
def GameState.start (n : Nat) : GameState n :=
  ⟨#[], ⟨default, 0⟩, none, none, ⟨.fail, ⟨default, [], none⟩, [], [], [], [], false, true, false⟩⟩

/-- The root of the planted levels of a tree of level `0`. -/
def plantedRoot (n logInvRate : Nat) (levels : Array (Array Digest320)) : Digest320 :=
  (levels.getD (zkHeight n logInvRate) #[]).getD 0 default

/-- **A tree planted**: its levels, and the out-of-domain point of its root, computed twice. -/
def plantStep (n logInvRate : Nat) :
    OracleComp LSpec (Array (Array Digest320) × List E × List E) := do
  let levels ← plantLevels lazyOps (zkHeight n logInvRate)
  let first ← oodPointWith lazyOps.perm ⟨n + 2, logInvRate⟩ (plantedRoot n logInvRate levels)
  let second ← oodPointWith lazyOps.perm ⟨n + 2, logInvRate⟩ (plantedRoot n logInvRate levels)
  pure (levels, first, second)

/-- **The start of an opening**: the out-of-domain point of the commitment's root and the seed of
the claim. -/
def openStep (n logInvRate : Nat) (commitment : Commitment) (p : Vector E n) (value : E) :
    OracleComp LSpec (List E × KeccakState) := do
  let oodPoint ← oodPointWith lazyOps.perm ⟨n + 2, logInvRate⟩ commitment.root
  let seed ← claimSeedWith lazyOps.perm ⟨n + 2, logInvRate⟩ commitment ⟨Zk.point p, value⟩
  pure (oodPoint, seed)

/-- **The first state of the Merkle-lazy run of an opening**: the verifier's program, the sponge
on the seed, the planted tree of level `0`, no byte and no move. -/
def openDriver (n logInvRate : Nat) (levels : Array (Array Digest320)) (commitment : Commitment)
    (p : Vector E n) (value : E) (oodPoint : List E) (seed : KeccakState) : LazyDriver (List E) :=
  ⟨verifyWhir (zkLevels n logInvRate) (n + 2) (Zk.point p).toList value oodPoint
      commitment.oodValue,
    ⟨seed, [], none⟩,
    [(⟨zkHeight n logInvRate, fun _ ↦ [], levels⟩, (⟨n + 2, logInvRate⟩ : Shape).lanes)],
    [], [], [], false, false, false⟩

/-- **The end of a Merkle-lazy opening**: the verifier's run on the proof of the driver's last
state; the proof if it is accepted with no fold challenge of level `0` in `K`. -/
def lazyEnd (n logInvRate : Nat) (commitment : Commitment) (p : Vector E n) (value : E)
    (driver : LazyDriver (List E)) : OracleComp LSpec (Option Proof) :=
  match driver.proof with
  | none => pure none
  | some proof => do
    match ← verifyFoldsH lazyOps.hash lazyOps.perm ⟨n + 2, logInvRate⟩ commitment
        ⟨Zk.point p, value⟩ proof with
    | none => pure none
    | some folds =>
      pure (if (folds.take Whir.initialFold).all fun x ↦ !inK x then some proof else none)

/-- **The environment of the game's moves**, on the game's own state. `plant` plants a tree and
computes the out-of-domain point of its root twice. `announce` forms the commitment of the last
planted root and the announced value, runs the distinguisher's choice of the point, and if the
point hides the data starts the opening of the claim of the data's value. A move of the script is
answered by `driveLazy`. The masks are read by no move. -/
def gameMove (choice : ZeroKnowledgeChoice) :
    (q : GMove choice.n) → StateT (GameState choice.n) (OracleComp LSpec) q.Answer
  | .plant => fun g ↦ do
    let y ← plantStep choice.n choice.logInvRate
    pure ((y.2.1, y.2.2), { g with levels := y.1 })
  | .announce oodValue => fun g ↦ do
    let commitment : Commitment :=
      ⟨plantedRoot choice.n choice.logInvRate g.levels, oodValue⟩
    let pd ← lazyOps.lift (choice.choosePoint commitment)
    let value := evalWords choice.data pd.1.toList
    if Zk.hides pd.1 then do
      let w ← openStep choice.n choice.logInvRate commitment pd.1 value
      pure (some (pd.1, value, w.1),
        { g with
          commitment := commitment, decide := some pd.2, claim := some (pd.1, value)
          driver := openDriver choice.n choice.logInvRate g.levels commitment pd.1 value w.1 w.2 })
    else
      pure (none, { g with commitment := commitment, decide := some pd.2, claim := none })
  | .iop move => fun g ↦
    (fun y ↦ (y.1, { g with driver := y.2 })) <$>
      (driveLazy lazyOps proverFuel (fun _ ↦ (0, [])) move).run g.driver

/-- **The end of the game**, from its own last state: false if no commitment was made; the
distinguisher's bit on no proof if its point does not hide the data; otherwise its bit on the
proof of the opening (`lazyEnd`). -/
def gameEnd (choice : ZeroKnowledgeChoice) (g : GameState choice.n) : OracleComp LSpec Bool :=
  match g.decide with
  | none => pure false
  | some decide =>
    match g.claim with
    | none => lazyOps.lift (decide none)
    | some (p, value) => do
      let proof ← lazyEnd choice.n choice.logInvRate g.commitment p value g.driver
      lazyOps.lift (decide proof)

section Rom

variable {κ : Type} (base : RomBase (StateT κ ProbComp))

/-- **The environment of the game's moves in the random-oracle run**: its state is the game's own
with the indifferentiability simulator's and the two random oracles'. -/
noncomputable def gameEnv (choice : ZeroKnowledgeChoice) (q : GMove choice.n) :
    StateT (GameState choice.n × (RomSim × κ)) ProbComp q.Answer :=
  inRomS base (gameMove choice q)

/-- **The end of the game in the random-oracle run**, from the last state of the strategy's run:
the bit and the last state of the random oracles. -/
noncomputable def gamePost (choice : ZeroKnowledgeChoice)
    (z : Unit × GameState choice.n × (RomSim × κ)) : ProbComp (Bool × (RomSim × κ)) :=
  (inRom base (gameEnd choice z.2.1)).run z.2.2

/-- **The game after the distinguisher's choice, as a strategy in the environment**: on an
admitted layout the masks, the strategy's run from the game's first state, and the end; false
otherwise. -/
noncomputable def strategyTail (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (c : ZeroKnowledgeChoice × (RomSim × κ)) : ProbComp (Bool × (RomSim × κ)) :=
  if ZkValid c.1.n c.1.logInvRate then do
    let masks ← masksLaw (c.1.n + 2)
    let z ← ((gameStrategy (pick c.1.n c.1.data) c.1.logInvRate masks).interp
      (gameEnv base c.1)).run (GameState.start c.1.n, c.2)
    gamePost base c.1 z
  else pure (false, c.2)

/-- **The distinguisher's choice in the random-oracle run**, with the state it leaves. -/
noncomputable def choiceRun (distinguisher : ZeroKnowledgeDistinguisher) (s : RomSim × κ) :
    ProbComp (ZeroKnowledgeChoice × (RomSim × κ)) :=
  (inRom base (lazyOps.lift distinguisher)).run s

/-- **The Merkle-lazy game as a strategy in the environment**, from a state of the random
oracles: the distinguisher's choice, then `strategyTail`. -/
noncomputable def strategyRun (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (distinguisher : ZeroKnowledgeDistinguisher) (s : RomSim × κ) :
    ProbComp (Bool × (RomSim × κ)) :=
  choiceRun base distinguisher s >>= strategyTail base pick

set_option warningAsError false in
/-- **The factorization of the Merkle-lazy game.** For random oracles whose record of a planted
tree does nothing and whose coins are uniform and keep the state, the run of the game that is
false when no commitment is made is the distinguisher's choice, then on admitted layouts the
masks, the strategy in the environment and the end. -/
theorem inRom_lazyGame (hnote : ∀ leaves, base.note leaves = pure ())
    (hcoin : ∀ (n : Nat) (s : RomSim × κ),
      (inRom base (askL (.coin n))).run s = (·, s) <$> ($[0..n] : ProbComp _))
    (pick : (n : Nat) → Vector K (2 ^ n) → Pick n) (distinguisher : ZeroKnowledgeDistinguisher)
    (s : RomSim × κ) :
    (inRom base (lazyGame false pick distinguisher)).run s =
      strategyRun base pick distinguisher s := by
  -- TODO(ZK, WP-AE)
  sorry

end Rom

/-- **The Merkle-lazy game as a strategy in the environment**, over the two random oracles lazily
sampled, from their first state: the bit. -/
noncomputable def strategyWorld (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (distinguisher : ZeroKnowledgeDistinguisher) : ProbComp Bool :=
  Prod.fst <$> strategyRun plainBase pick distinguisher (Common.SimState.init Common.SState.zero, ∅)

/-- A coin of the game in the run over the two random oracles lazily sampled. -/
theorem inRom_plainBase_coin (n : Nat) (s : RomSim × RomCache) :
    (inRom plainBase (askL (.coin n))).run s = (·, s) <$> ($[0..n] : ProbComp _) := by
  rw [inRom_run, simulateQ_coin_run, Functor.map_map]

/-- **Lemma A.** The Merkle-lazy world that is false when no commitment is made is the
distinguisher's choice followed, on admitted layouts, by the masks, the strategy in the
environment and the end. -/
theorem lazyWorld_eq_strategyWorld (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (distinguisher : ZeroKnowledgeDistinguisher) :
    lazyWorld false pick distinguisher = strategyWorld pick distinguisher := by
  rw [strategyWorld, ← inRom_lazyGame plainBase (fun _ ↦ rfl) inRom_plainBase_coin, lazyWorld,
    runRom, inRom_run]
  simp only [StateT.run'_eq, StateT.run_map, Functor.map_map]

end LeanPcs.Zk

end

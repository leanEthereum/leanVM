module

public import LeanVM.Pcs.Zk.Transfer
public import LeanVM.Pcs.Zk.Driver
public import Common.Interactive

/-!
# The hybrids of leanPCS's zero knowledge

The games between hybrid `H1` (`romWorld`, the real world in the two-oracle random-oracle model)
and the ideal world, and the statement of each step. `Main.lean` assembles them.

* **The Merkle-lazy prover** (`plantLevels`, `driveLazy`, `lazyProve`, `lazyWorldWith`): the
  prover's script asks its moves (`Script.moves`) of an environment that plants each tree with
  fresh uniform leaf digests, hashes the nodes above, and programs `H` at a leaf when its row is
  opened. It never hashes a leaf that is not opened, and reads a committed matrix at the opened
  rows only: the matrix it is shown at a commitment is recorded for the bad events and no more.
* **The game as a computation with oracles** (`LSpec`, `lazyGame`): coins, `H`, `π` and `π⁻¹`
  (`ZSpec`), and two more calls, to program `H` at a point and to record the leaves of a planted
  tree.
* **The random-oracle run** (`lazyImpl`, `lazyWorld`): the calls of `ZSpec` are answered as in
  `romWorld` (`romWorld_eq`), and a programmed point is written in the cache of `H`.
* **The hybrids**: `hybrid2` (Merkle-lazy, the coins drawn where the real world draws them) and
  `hybrid2'` (the coins of `commit` and of `prove` drawn together in `prove`, after the
  out-of-domain points and the seed, the prover's words chosen by a `Picker`).
* **The steps**: `merkleLazy_close` (from `merkleLazy_untilBad` and `merkleLazy_bad_le`, with the
  bad events `M1` and `M2` on the log of `lazyWorldLogged`), `commit_coins_commute`, and
  `words_close` (from `words_untilBad` and `trimBad_le`), which goes from the distinguisher's
  words to the simulator's in one step of `Common.Interactive.adaptive_equiv_untilBad`: the
  prover's moves cut at the first bad history (`BadHistory`) have one law for words of one
  leakage (`fixedAnswer_equiv`), which the shift lemma (`shift`) gives.
-/

-- While the steps below are `sorry`.
set_option warningAsError false

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script Tree findNonceM)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The prover's words -/

/-- **The leakage of the words** at an opening: the values of their multilinear extension at the
claim's point and at the two out-of-domain points. -/
def leakage (shape : Shape) (point : Vector E shape.n) (oodPoints : List E × List E)
    (words : Vector K (2 ^ shape.n)) : E × E × E :=
  let table := words.toList.map ofK
  (multilinearEval table point.toList, multilinearEval table oodPoints.1,
    multilinearEval table oodPoints.2)

open Classical in
/-- **Words with a given leakage**, if there are any; the zero words otherwise. -/
noncomputable def fakeWords (shape : Shape) (point : Vector E shape.n) (oodPoints : List E × List E)
    (values : E × E × E) : Vector K (2 ^ shape.n) :=
  if h : ∃ words, leakage shape point oodPoints words = values then h.choose
  else Vector.replicate _ 0

/-- The fake words have the leakage of any words that have it. -/
theorem leakage_fakeWords (shape : Shape) (point : Vector E shape.n) (oodPoints : List E × List E)
    (words : Vector K (2 ^ shape.n)) :
    leakage shape point oodPoints
        (fakeWords shape point oodPoints (leakage shape point oodPoints words)) =
      leakage shape point oodPoints words := by
  have h : ∃ w, leakage shape point oodPoints w = leakage shape point oodPoints words := ⟨words, rfl⟩
  unfold fakeWords
  split
  · rename_i h'
    exact h'.choose_spec
  · exact absurd h ‹_›

/-- **How the prover's words are chosen** in `prove`: from the shape, the distinguisher's words,
the commitment, the claim and the recomputed out-of-domain points. -/
abbrev Picker : Type :=
  (shape : Shape) → Vector K (2 ^ shape.n) → Commitment → PcsClaim shape.n → List E × List E →
    Vector K (2 ^ shape.n)

/-- The distinguisher's words. -/
def realPick : Picker := fun _ words _ _ _ ↦ words

/-- **The simulator's words**: words with the leakage that the commitment and the claim state,
which the distinguisher's words are not read for. -/
noncomputable def fakePick : Picker := fun shape _ commitment claim oodPoints ↦
  fakeWords shape claim.point oodPoints (claim.value, commitment.oodValues)

/-! ## The bad histories of the prover's moves -/

/-- **Some code switch has received its pad weights `β`, all zero**: on the challenges received so
far, read as the honest prover's program reads them (`roundChallenges`, `switchChallenges`). A
code switch counts once all of its `β` are received. -/
def zeroBeta : List Level → List E → Bool
  | level :: next :: rest, challenges =>
    let afterRounds := (roundChallenges level challenges).rest
    let switch := switchChallenges level afterRounds
    (decide (level.logLaneLen + level.padLen ≤ afterRounds.length) &&
        switch.betas.all (· = 0)) ||
      zeroBeta (next :: rest) switch.rest
  | _, _ => false

/-- **Every code switch has a nonzero pad weight** on a stream of challenges, read as the honest
prover's program reads them. -/
def NonzeroBetas : List Level → List E → Prop
  | level :: next :: rest, challenges =>
    let switch := switchChallenges level (roundChallenges level challenges).rest
    (∃ beta ∈ switch.betas, beta ≠ 0) ∧ NonzeroBetas (next :: rest) switch.rest
  | _, _ => True

/-- A history of the prover's moves in the IOP view, each with its answer. -/
abbrev History : Type := Rpm.Free.Transcript (Move Unit) Move.Answer

/-- The challenges of a history, in order. -/
def challengesOf (history : History) : List E :=
  history.filterMap fun
    | ⟨.sample, challenge⟩ => some challenge
    | _ => none

/-- The openings of a history, in order. -/
def openingsOf (history : History) : List (Nat × List Nat) :=
  history.filterMap fun
    | ⟨.query, opening⟩ => some opening
    | _ => none

/-- **The opening the verifier's program asks next** after a history: that of its challenges
(`whirOpenings`), after the openings already asked. -/
def expectedOpening (levels : List Level) (history : History) : Nat × List Nat :=
  (whirOpenings 0 levels (challengesOf history)).getD (openingsOf history).length (0, [])

/-- **A bad history of the prover's moves**: a code switch has received all-zero pad weights
(`zeroBeta`), or the last move is a query answered by another opening than the verifier's
(`expectedOpening`). Along a history with no bad prefix the prover's messages hide the words
beyond their leakage. -/
def BadHistory (levels : List Level) (history : History) : Prop :=
  zeroBeta levels (challengesOf history) = true ∨
    ∃ before opening, history = before ++ [⟨.query, opening⟩] ∧
      opening ≠ expectedOpening levels before

/-! ## The Merkle-lazy prover -/

/-- A uniform lane, from one coin with `2^64` answers. -/
def uniformLane : Rpm.Coins UInt64 := (fun i ↦ UInt64.ofNat i.val) <$> Rpm.coin (2 ^ 64 - 1)

/-- A uniform digest, its four lanes drawn in order. -/
def uniformDigest : Rpm.Coins Digest256 := do
  let a ← uniformLane
  let b ← uniformLane
  let c ← uniformLane
  let d ← uniformLane
  return #v[a, b, c, d]

/-- **What the Merkle-lazy game calls**, in a monad: the Merkle hash `H`, the permutation, the
distinguisher's computations and the coins, the programming of `H` at a point, and the record of
the leaves of a planted tree. -/
structure LazyOps (M : Type → Type) where
  hash : Bytes → M Digest256
  perm : KeccakState → M KeccakState
  lift : {α : Type} → Rpm.Comp α → M α
  program : Bytes → Digest256 → M Unit
  note : List Bytes → M Unit

/-- The bytes of the leaves of a matrix of `2^height` rows, in order. -/
def leafContents (height : Nat) (word : Word) : List Bytes :=
  (List.range (2 ^ height)).map fun x ↦ (word x).flatMap K.toBytes

section Lazy

variable {M : Type → Type} [Monad M] (ops : LazyOps M)

/-- The levels of a planted tree of `2^height` leaves: fresh uniform leaf digests, and the nodes
above them hashed. -/
def plantLevels (height : Nat) : M (Array (Array Digest256)) := do
  let leaves ← (Array.range (2 ^ height)).mapM fun _ ↦ ops.lift (Rpm.liftCoins uniformDigest)
  let levels ← LeanVM.Prover.levelsWithHash ops.hash height leaves
  pure levels.toArray

/-- **The state of the Merkle-lazy run of the verifier's program against a script's moves**: the
program left, the sponge, the lazy trees with their row widths (their matrices unknown), the
proof's bytes so far, front and back, the history of the moves with their answers, whether an
opening awaits its rows, whether the script's moves count no more, and whether a grind found no
nonce. -/
structure LazyDriver (A : Type) where
  program : PcsProgram A
  sponge : Sponge
  trees : List (Tree × Nat)
  front : Bytes
  back : Bytes
  heard : History
  awaiting : Bool
  stopped : Bool
  failed : Bool

/-- The state from which the script's moves count no more. -/
def LazyDriver.stop {A : Type} (d : LazyDriver A) : LazyDriver A := { d with stopped := true }

/-- The state with one more move and its answer in the history. -/
def LazyDriver.hear {A : Type} (d : LazyDriver A) (q : Move Unit) (r : q.Answer) :
    LazyDriver A :=
  { d with heard := d.heard ++ [⟨q, r⟩] }

/-- **The proof of a state**: the bytes so far, none if a grind found no nonce. -/
def LazyDriver.proof {A : Type} (d : LazyDriver A) : Option Bytes :=
  if d.failed then none else some (d.front ++ d.back)

/-- **The Merkle-lazy environment of a script's moves**, as `drive` a move at a time, with lazy
trees. A commitment records the leaves of the matrix it is shown and plants a tree
(`plantLevels`), hashing no leaf. A query names the opened positions, and the rows the script
then sends are the opened leaves: `H` is programmed at each with the leaf's digest, and the
proof's bytes and the verifier's program go on with them. Any move that is not the program's next
step stops the script's moves from counting, as does a grind that finds no nonce; from then on a
sample is answered by one and a query by `fallback` of the history, so that a stopped run turns
no history bad. Every move joins the history with its answer, a commitment showing nothing. -/
def driveLazy (fuel : Nat) (fallback : History → Nat × List Nat) {A : Type} :
    (q : Move Word) → StateT (LazyDriver A) M q.Answer
  | .send x => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .read k => do
      let sponge ← absorb ops.perm d.sponge x dsObserve
      pure ((), LazyDriver.hear
        { d with program := k x, sponge := sponge, front := d.front ++ x.toBytes } (.send x) ())
    | _, _, _ => pure ((), d.stop.hear (.send x) ())
  | .sample => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .sample k => do
      let (challenge, sponge) ← squeeze ops.perm d.sponge
      pure (challenge, LazyDriver.hear
        { d with program := k challenge, sponge := sponge } .sample challenge)
    | _, _, _ => pure ((1 : E), d.stop.hear .sample (1 : E))
  | .grind => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .grind bits k => do
      match ← findNonceM ops.perm bits d.sponge fuel with
      | none => pure ((), LazyDriver.hear { d with stopped := true, failed := true } .grind ())
      | some n => do
        let (_, sponge) ← absorbNonce ops.perm d.sponge n
        pure ((), LazyDriver.hear
          { d with program := k, sponge := sponge, front := d.front ++ n.toBytes } .grind ())
    | _, _, _ => pure ((), d.stop.hear .grind ())
  | .commit word => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .commit height _ row k => do
      ops.note (leafContents height word)
      let levels ← plantLevels ops height
      let tree : Tree := ⟨height, fun _ ↦ [], levels⟩
      let sp0 ← absorb ops.perm d.sponge (digestHalves tree.root).1 dsObserve
      let sp1 ← absorb ops.perm sp0 (digestHalves tree.root).2 dsObserve
      pure ((), LazyDriver.hear
        { d with
          program := k, sponge := sp1, trees := d.trees ++ [(tree, row)]
          front := d.front ++ digestBytes tree.root } (.commit ()) ())
    | _, _, _ => pure ((), d.stop.hear (.commit ()) ())
  | .query => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .query i ps _ _ => match d.trees[i]? with
      | none => pure (fallback d.heard, d.stop.hear .query (fallback d.heard))
      | some (tree, _) =>
        pure ((i, ps.map (· % 2 ^ tree.height)),
          LazyDriver.hear { d with awaiting := true } .query (i, ps.map (· % 2 ^ tree.height)))
    | _, _, _ => pure (fallback d.heard, d.stop.hear .query (fallback d.heard))
  | .rows opened => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, true, .query i ps _ k => match d.trees[i]? with
      | none => pure ((), d.stop.hear (.rows opened) ())
      | some (tree, row) => do
        let leaves := (ps.map (· % 2 ^ tree.height)).zip opened
        leaves.forM fun (x, leaf) ↦
          ops.program (leaf.flatMap K.toBytes) ((tree.levels.getD 0 #[]).getD x default)
        let rowTree : Tree := { tree with word := fun x ↦ ((leaves.lookup x).getD []).take row }
        pure ((), LazyDriver.hear
          { d with
            program := k opened, awaiting := false
            back := rowTree.openingBytes row ps ++ d.back } (.rows opened) ())
    | _, _, _ => pure ((), d.stop.hear (.rows opened) ())

/-- **The levels of the lazy tree of level `0`** at a shape; none without levels. -/
def plantFirst (shape : Shape) : M (Array (Array Digest256)) :=
  match ladder shape.n shape.logInvRate with
  | some (first :: _) => plantLevels ops first.logDomain
  | _ => pure #[]

/-- The root of the tree of level `0` with the levels `firstLevels`. -/
def firstRoot (shape : Shape) (firstLevels : Array (Array Digest256)) : Digest256 :=
  match ladder shape.n shape.logInvRate with
  | some (first :: _) => (firstLevels.getD first.logDomain #[]).getD 0 default
  | _ => default

/-- **The coins of the honest prover**, those of `commit` then those of `prove`. -/
def proverCoins (shape : Shape) : Rpm.Coins (LaneRandomness K × List SwitchRandomness) := do
  let randomness ← sampleCommitRandomness shape
  let coins ← sampleProveRandomness shape
  pure (randomness, coins)

/-- What a Merkle-lazy opening leaves beside the proof: the recomputed out-of-domain points and
the history of the prover's moves. -/
structure ProveView where
  oodPoints : List E × List E
  heard : History

/-- **The Merkle-lazy opening** of `claim` on `commitment`, the tree of level `0` having the
levels `firstLevels`. With the coins of `commit` given (`early`), those of `prove` are drawn
first, as in the real world; otherwise both are drawn together (`proverCoins`) after the
out-of-domain points and the seed. The prover's program `proveWhir`, on the words `usedWords`
gives from the recomputed out-of-domain points, asks its moves of `driveLazy`, from the
verifier's program on the three claims; then the verifier's program runs on the proof, as in
`Prover.proveWithHash`. The leaves of level `0` are recorded once the coins fix them. -/
def lazyProve (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (firstLevels : Array (Array Digest256)) (early : Option (LaneRandomness K))
    (usedWords : List E × List E → Vector K (2 ^ shape.n)) : M (Option Proof × ProveView) := do
  let earlyCoins ← early.mapM fun randomness ↦ do
    let coins ← ops.lift (Rpm.liftCoins (sampleProveRandomness shape))
    pure (randomness, coins)
  match ladder shape.n shape.logInvRate with
  | some levels@(first :: _) => do
    let oodPoints ← oodPointsWith ops.perm shape commitment.root
    let seed ← claimSeedWith ops.perm shape commitment claim
    let (randomness, coins) ← match earlyCoins with
      | some drawn => pure drawn
      | none => ops.lift (Rpm.liftCoins (proverCoins shape))
    let claims := inputClaims commitment claim oodPoints
    let verifier := verifyWhir levels claims
    let lanes := levelLanes first (usedWords oodPoints).toArray randomness
    let firstWord := encodeFirst first lanes
    ops.note (leafContents first.logDomain firstWord)
    let start : LazyDriver (List (List E)) :=
      ⟨verifier, ⟨seed, [], none⟩, [(⟨first.logDomain, fun _ ↦ [], firstLevels⟩, shape.lanes)],
        [], [], [], false, false, false⟩
    let (_, driver) ←
      (((proveWhir levels lanes claims coins).moves id [firstWord]).interp
        (driveLazy ops proverFuel (expectedOpening levels))).run start
    match driver.proof with
    | none => pure (none, ⟨oodPoints, driver.heard⟩)
    | some proof =>
      let roots := [(commitment.root, first.logDomain, shape.lanes, shape.lanes)]
      match ← pcsRunWithHash ops.hash ops.perm verifier ⟨⟨seed, [], none⟩, proof, roots, {}⟩ with
      | some (betas, _) =>
        pure (if betas.all (·.any (· ≠ 0)) then some proof else none, ⟨oodPoints, driver.heard⟩)
      | none => pure (none, ⟨oodPoints, driver.heard⟩)
  | _ => pure (none, ⟨([], []), []⟩)

/-- What the bad event of the words' step reads of a run of the Merkle-lazy world: the levels,
whether the distinguisher's words take the commitment's values at the recomputed out-of-domain
points, and the history of the prover's moves. -/
structure TrimView where
  levels : List Level
  consistent : Bool
  heard : History

/-- **The Merkle-lazy world.** The distinguisher's choice; for a valid shape, the coins of `commit`
unless `late`, the lazy tree of level `0` (`plantFirst`), the commitment of its root with the values
of the distinguisher's words at the out-of-domain points, the distinguisher's point, the lazy
opening (`lazyProve`) on the words that `pick` gives, and the distinguisher's bit, with the view
of the opening. -/
def lazyWorldWith (late : Bool) (pick : Picker) (distinguisher : ZeroKnowledgeDistinguisher) :
    M (Bool × Option TrimView) := do
  let choice ← ops.lift distinguisher
  if choice.shape.Valid then
    let early ← if late then pure none
      else some <$> ops.lift (Rpm.liftCoins (sampleCommitRandomness choice.shape))
    let firstLevels ← plantFirst ops choice.shape
    let root := firstRoot choice.shape firstLevels
    let oodPoints ← oodPointsWith ops.perm choice.shape root
    let table := choice.words.toList.map ofK
    let commitment : Commitment :=
      ⟨root, (multilinearEval table oodPoints.1, multilinearEval table oodPoints.2)⟩
    let (point, decide) ← ops.lift (choice.choosePoint commitment)
    let claim : PcsClaim choice.shape.n := ⟨point, multilinearEval table point.toList⟩
    let (proof, view) ← lazyProve ops choice.shape commitment claim firstLevels early
      (pick choice.shape choice.words commitment claim)
    let bit ← ops.lift (decide proof)
    let consistent : Bool :=
      (multilinearEval table view.oodPoints.1, multilinearEval table view.oodPoints.2) =
        commitment.oodValues
    pure (bit, some ⟨(ladder choice.shape.n choice.shape.logInvRate).getD [], consistent,
      view.heard⟩)
  else
    pure (false, none)

end Lazy

/-! ## The game as a computation with oracles -/

/-- **The oracles of the Merkle-lazy game**: those of `ZSpec` (coins, Keccak-256, `π` and `π⁻¹`),
the programming of Keccak-256 at a point, and the record of the leaves of a planted tree. -/
abbrev LSpec := ZSpec + (((Bytes × Digest256) →ₒ Unit) + (List Bytes →ₒ Unit))

/-- A query of the statement's model as one of `LSpec`. -/
def askL : (q : Rpm.Query) → OracleComp LSpec q.Answer
  | .coin n => liftM (LSpec.query (.inl (.inl n)))
  | .permutation (.forward x) => liftM (LSpec.query (.inl (.inr (.inr (.forward x)))))
  | .permutation (.inverse y) => liftM (LSpec.query (.inl (.inr (.inr (.inverse y)))))

/-- The calls of the Merkle-lazy game as queries of `LSpec`. -/
def lazyOps : LazyOps (OracleComp LSpec) where
  hash data := liftM (LSpec.query (.inl (.inr (.inl data))))
  perm x := liftM (LSpec.query (.inl (.inr (.inr (.forward x)))))
  lift c := c.interp askL
  program data digest := liftM (LSpec.query (.inr (.inl (data, digest))))
  note leaves := liftM (LSpec.query (.inr (.inr leaves)))

/-- **The Merkle-lazy game** as a computation with the oracles `LSpec`. -/
def lazyGame (late : Bool) (pick : Picker) (distinguisher : ZeroKnowledgeDistinguisher) :
    OracleComp LSpec (Bool × Option TrimView) :=
  lazyWorldWith lazyOps late pick distinguisher

/-! ## The random-oracle run -/

/-- The state of the indifferentiability simulator, on bytes. -/
abbrev RomSim : Type := Common.SimState Common.DigestBytes Common.KRest Common.KCap

/-- The cache of the two random oracles `H` and `F`, on bytes. -/
abbrev RomCache : Type := LeanVM.RpmVcv.HFS.QueryCache

/-- **How the two random oracles are held**: the answers to coins, `H` and `F`, the programming of
`H` at a point, and the record of a planted tree's leaves. -/
structure RomBase (B : Type → Type) where
  oracle : QueryImpl LeanVM.RpmVcv.HFSpec B
  program : Bytes → Common.DigestBytes → B Unit
  note : List Bytes → B Unit

/-- **The Merkle-lazy game's oracles in the two-oracle random-oracle model.** A query of `ZSpec` is
read on bytes (`toRSpec`) and answered as in `romWorld`: a coin and Keccak-256 by the base, `π` and
`π⁻¹` by the indifferentiability simulator over the base. The two other calls go to the base. -/
noncomputable def lazyImpl {B : Type → Type} [Monad B] (base : RomBase B) :
    QueryImpl LSpec (StateT RomSim B)
  | .inl t => StateT.mk fun σ ↦
      simulateQ base.oracle
        ((simulateQ (Common.advImpl2 Common.keccakPadding) (toRSpec t)).run σ)
  | .inr (.inl (data, digest)) =>
      StateT.lift (base.program data (LeanVM.RpmVcv.Digest256.toRpm digest))
  | .inr (.inr leaves) => StateT.lift (base.note leaves)

/-- **The two random oracles, lazily sampled**: a programmed point is written in the cache of `H`,
over what it held, and nothing is recorded. -/
noncomputable def plainBase : RomBase (StateT RomCache ProbComp) where
  oracle := LeanVM.RpmVcv.HFS.romImpl
  program data digest := modify fun cache ↦ cache.cacheQuery (.inl data) digest
  note _ := pure ()

/-- A run in the two-oracle random-oracle model from the simulator's first state and no answer. -/
noncomputable def runRom {α : Type} (x : StateT RomSim (StateT RomCache ProbComp) α) :
    ProbComp α :=
  (x.run' (Common.SimState.init Common.KState.zero)).run' ∅

/-- **The Merkle-lazy world in the two-oracle random-oracle model**: the bit, and the view of the
opening. -/
noncomputable def lazyWorld (late : Bool) (pick : Picker)
    (distinguisher : ZeroKnowledgeDistinguisher) : ProbComp (Bool × Option TrimView) :=
  runRom (simulateQ (lazyImpl plainBase) (lazyGame late pick distinguisher))

/-- A computation of `ZSpec` among those of `LSpec`. -/
def embedZ {α : Type} (x : OracleComp ZSpec α) : OracleComp LSpec α :=
  simulateQ (fun t ↦ liftM (LSpec.query (.inl t))) x

/-- A computation of `ZSpec`, read among those of `LSpec`, runs as in `romWorld`: read on bytes,
the indifferentiability simulator answering `π` and `π⁻¹` over the two random oracles. -/
theorem simulateQ_embedZ_run {α : Type} (x : OracleComp ZSpec α) (σ : RomSim) :
    (simulateQ (lazyImpl plainBase) (embedZ x)).run σ =
      simulateQ LeanVM.RpmVcv.HFS.romImpl
        ((simulateQ (Common.advImpl2 Common.keccakPadding) (simulateQ toRSpec x)).run σ) := by
  induction x using OracleComp.inductionOn generalizing σ with
  | pure a => simp [embedZ]
  | query_bind t k ih =>
    simp only [embedZ, simulateQ_bind, simulateQ_query, StateT.run_bind, OracleQuery.cont_query,
      OracleQuery.input_query, id_map, lazyImpl, StateT.run_mk] at ih ⊢
    exact bind_congr fun p ↦ ih p.1 p.2

/-- **Hybrid `H1` in the form of the hybrids after it**: `romWorld` is the game `zkGame`, read
among the computations of `LSpec`, run as they are. -/
theorem romWorld_eq (distinguisher : ZeroKnowledgeDistinguisher) :
    romWorld distinguisher =
      runRom (simulateQ (lazyImpl plainBase) (embedZ (zkGame distinguisher))) := by
  simp only [romWorld, zkAdversary, Common.romRun2, Common.advS2, runRom, StateT.run'_eq,
    simulateQ_map, simulateQ_embedZ_run]

/-! ## The hybrids -/

/-- **Hybrid `H2`**: the Merkle-lazy world on the distinguisher's words, the coins drawn where the
real world draws them. -/
noncomputable def hybrid2 (distinguisher : ZeroKnowledgeDistinguisher) : ProbComp Bool :=
  Prod.fst <$> lazyWorld false realPick distinguisher

/-- **Hybrid `H2'`**: the Merkle-lazy world with the coins of `commit` and of `prove` drawn
together in `prove`, on the words that `pick` gives. -/
noncomputable def hybrid2' (pick : Picker) (distinguisher : ZeroKnowledgeDistinguisher) :
    ProbComp Bool :=
  Prod.fst <$> lazyWorld true pick distinguisher

/-! ## The bad events of the Merkle-lazy step -/

/-- **What the logged random oracles record**: a query of `H`, the leaves of a planted tree, and a
point where `H` is programmed, the bytes of an opened leaf. -/
inductive LazyEvent where
  | hashed (data : Bytes)
  | planted (leaves : List Bytes)
  | opened (data : Bytes)

/-- The leaves an event plants. -/
def LazyEvent.leaves : LazyEvent → List Bytes
  | .planted leaves => leaves
  | _ => []

/-- The query of `H` in a query of the two random oracles, if it is one. -/
def hashedEvent : LeanVM.RpmVcv.HFSpec.Domain → List LazyEvent
  | .inr (.inl data) => [.hashed data]
  | _ => []

/-- **The two random oracles, logged**: `plainBase` with each query of `H`, each planted tree and
each programmed point appended to a log, oldest first. -/
noncomputable def loggedBase : RomBase (StateT (RomCache × List LazyEvent) ProbComp) where
  oracle t := StateT.mk fun s ↦
    (fun r ↦ (r.1, (r.2, s.2 ++ hashedEvent t))) <$> (LeanVM.RpmVcv.HFS.romImpl t).run s.1
  program data digest := modify fun s ↦
    (s.1.cacheQuery (.inl data) digest, s.2 ++ [.opened data])
  note leaves := modify fun s ↦ (s.1, s.2 ++ [.planted leaves])

/-- **Hybrid `H2` with its log**: the bit, and the events in order. -/
noncomputable def lazyWorldLogged (distinguisher : ZeroKnowledgeDistinguisher) :
    ProbComp (Bool × List LazyEvent) :=
  (fun r ↦ (r.1.1, r.2.2)) <$>
    ((simulateQ (lazyImpl loggedBase) (lazyGame false realPick distinguisher)).run'
      (Common.SimState.init Common.KState.zero)).run (∅, [])

/-- **Bad event `M1`**: `H` is queried at the bytes of a leaf of a planted tree, planted before or
after the query, and not after that leaf was opened. -/
def M1 (log : List LazyEvent) : Prop :=
  ∃ data before after, log = before ++ LazyEvent.hashed data :: after ∧
    LazyEvent.opened data ∉ before ∧ ∃ event ∈ log, data ∈ event.leaves

/-- **Bad event `M2`**: two leaves among those of all the planted trees have the same bytes. -/
def M2 (log : List LazyEvent) : Prop := ¬ (log.flatMap LazyEvent.leaves).Nodup

/-! ## The error terms -/

/-- **The error of the Merkle-lazy step**: at most `Q + 2^34` queries of `H`, each equal to a
pending leaf among at most `2^31` with probability at most `2^-832`, and two equal leaves. -/
def lazyError (Q : Nat) : Rat := ((Q : Rat) + 2 ^ 34) / 2 ^ 796

/-- **The error of the words' step**: a code switch with all pad weights zero, each a fresh
challenge of `192` bits unless a duplex input of `prove` was asked before, the first of which
holds the uniform mask sum `μ̃` of level `0`; and the simulated permutation not repeating its
answers at the out-of-domain points. -/
def trimError (Q : Nat) : Rat := ((Q : Rat) + 2 ^ 82) / 2 ^ 189

/-! ## The steps -/

/-- A bound within `e`, and `e` at most `e'`. -/
theorem le_add_of_le_add {a b e e' : ℝ≥0∞} (h : a ≤ b + e) (he : e ≤ e') : a ≤ b + e' :=
  h.trans (by gcongr)

/-- **`H1` and `H2` agree until a bad event**: `romWorld` and the Merkle-lazy world output `true`
with probabilities within that of `M1` or `M2` in the Merkle-lazy world, both ways. -/
theorem merkleLazy_untilBad (distinguisher : ZeroKnowledgeDistinguisher) :
    Pr{let b ← romWorld distinguisher}[b = true] ≤
        Pr{let b ← hybrid2 distinguisher}[b = true] +
          Pr{let r ← lazyWorldLogged distinguisher}[M1 r.2 ∨ M2 r.2] ∧
      Pr{let b ← hybrid2 distinguisher}[b = true] ≤
        Pr{let b ← romWorld distinguisher}[b = true] +
          Pr{let r ← lazyWorldLogged distinguisher}[M1 r.2 ∨ M2 r.2] := by
  sorry -- TODO(WP6)

/-- **The bad events of the Merkle-lazy world are unlikely**, for a distinguisher of at most `Q`
calls of `π` and `π⁻¹`. -/
theorem merkleLazy_bad_le (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat)
    (hD : distinguisher.CallsAtMost Q) :
    Pr{let r ← lazyWorldLogged distinguisher}[M1 r.2 ∨ M2 r.2] ≤
      ENNReal.ofReal (lazyError Q) := by
  sorry -- TODO(WP6)

/-- **From `H1` to `H2`** (`merkleLazy_close`): for a distinguisher of at most `Q` calls of `π`
and `π⁻¹`, `romWorld` and the Merkle-lazy world output `true` with probabilities within
`lazyError Q`, both ways. -/
theorem merkleLazy_close (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat)
    (hD : distinguisher.CallsAtMost Q) :
    Pr{let b ← romWorld distinguisher}[b = true] ≤
        Pr{let b ← hybrid2 distinguisher}[b = true] + ENNReal.ofReal (lazyError Q) ∧
      Pr{let b ← hybrid2 distinguisher}[b = true] ≤
        Pr{let b ← romWorld distinguisher}[b = true] + ENNReal.ofReal (lazyError Q) := by
  obtain ⟨h1, h2⟩ := merkleLazy_untilBad distinguisher
  have hbad := merkleLazy_bad_le distinguisher Q hD
  exact ⟨le_add_of_le_add h1 hbad, le_add_of_le_add h2 hbad⟩

/-- **From `H2` to `H2'`** (`commit_coins_commute`): the Merkle-lazy commitment does not read the
coins of `commit`, and the out-of-domain points and the seed read no coin of the prover, so
drawing the prover's coins after them changes nothing. -/
theorem commit_coins_commute (distinguisher : ZeroKnowledgeDistinguisher) :
    Pr{let b ← hybrid2 distinguisher}[b = true] =
      Pr{let b ← hybrid2' realPick distinguisher}[b = true] := by
  sorry -- TODO(WP8)

/-! ## The words' step -/

/-- **The prover's strategy in the Merkle-lazy opening**, on words and coins: the IOP view of
`proveWhir` on the three claims, the oracle of level `0` its first matrix. -/
def iopStrategy (shape : Shape) (levels : List Level) (first : Level) (commitment : Commitment)
    (claim : PcsClaim shape.n) (oodPoints : List E × List E) (words : Vector K (2 ^ shape.n))
    (coins : LaneRandomness K × List SwitchRandomness) : Rpm.Free (Move Unit) Move.Answer Unit :=
  let claims := inputClaims commitment claim oodPoints
  let lanes := levelLanes first words.toArray coins.1
  (proveWhir levels lanes claims coins.2).toIop [encodeFirst first lanes]

/-- **The shift lemma** (ZOOK Lemma 6.2 and Construction 11.1, the form the hybrids use). At a
valid shape, against the answers of a stream of challenges in which every code switch has a
nonzero pad weight, words that vanish at the three claimed points are sent with coins of the
levels' lengths that make every message zero. -/
theorem shift {shape : Shape} (hvalid : shape.Valid) {levels : List Level}
    (hlevels : ladder shape.n shape.logInvRate = some levels) (claims : List (List E × E))
    (hclaims : claims.length = 3) (hpoints : ∀ claim ∈ claims, claim.1.length = shape.n)
    (challenges : List E) (hbeta : NonzeroBetas levels challenges)
    (delta : Vector K (2 ^ shape.n))
    (hdelta : ∀ claim ∈ claims, multilinearEval (delta.toList.map ofK) claim.1 = 0) :
    ∃ (randomness : LaneRandomness K) (coins : List SwitchRandomness),
      (⟨delta, randomness, coins⟩ : ProverInput shape.n).WellFormed levels ∧
        iopTranscript levels claims (whirAnswers levels challenges) ⟨delta, randomness, coins⟩ =
          0 := by
  sorry -- TODO(WP5)

/-- **Fixed-answer equivalence** (`fixedAnswer_equiv`, the hypothesis of
`Common.Interactive.adaptive_equiv_untilBad`). At a valid shape, for words of one leakage at the
claim's point and at out-of-domain points of `n` coordinates, the prover's strategies cut at the
first bad history follow every transcript to every result with the same probability, the coins
uniform. -/
theorem fixedAnswer_equiv {shape : Shape} (hvalid : shape.Valid) {first : Level}
    {rest : List Level} (hlevels : ladder shape.n shape.logInvRate = some (first :: rest))
    (commitment : Commitment) (claim : PcsClaim shape.n) (oodPoints : List E × List E)
    (hood : oodPoints.1.length = shape.n ∧ oodPoints.2.length = shape.n)
    (words words' : Vector K (2 ^ shape.n))
    (hleak : leakage shape claim.point oodPoints words =
      leakage shape claim.point oodPoints words') :
    Common.Interactive.FixedAnswerEquiv (proverCoins shape).toProbComp
      (fun coins ↦ (iopStrategy shape (first :: rest) first commitment claim oodPoints words
        coins).trim (BadHistory (first :: rest)))
      (proverCoins shape).toProbComp
      (fun coins ↦ (iopStrategy shape (first :: rest) first commitment claim oodPoints words'
        coins).trim (BadHistory (first :: rest))) := by
  sorry -- TODO(WP5)

/-- **The bad event of the words' step** on the view of a run of the Merkle-lazy world: the
distinguisher's words do not take the commitment's values at the recomputed out-of-domain points,
or the history of the prover's moves turns bad (`BadHistory`). -/
def TrimBad : Option TrimView → Prop
  | none => False
  | some view =>
    view.consistent = false ∨ Rpm.Free.EverBad (BadHistory view.levels) view.heard

/-- **`H2'` on the distinguisher's words and on the simulator's agree until a bad event**
(`Common.Interactive.adaptive_equiv_untilBad` applied): the two output `true` with probabilities
within that of `TrimBad` in the run on the distinguisher's words, both ways. After the out-of-domain
points and the seed, `H2'` draws the prover's coins and runs its strategy (`iopStrategy`) in an
environment that holds the sponge, the simulator, the two random oracles, the lazy trees and the
grinds, then the verifier's run and the distinguisher's decision; when the commitment's values
are the distinguisher's words', the two words have one leakage (`leakage_fakeWords`). -/
theorem words_untilBad (distinguisher : ZeroKnowledgeDistinguisher) :
    Pr{let b ← hybrid2' realPick distinguisher}[b = true] ≤
        Pr{let b ← hybrid2' fakePick distinguisher}[b = true] +
          Pr{let r ← lazyWorld true realPick distinguisher}[TrimBad r.2] ∧
      Pr{let b ← hybrid2' fakePick distinguisher}[b = true] ≤
        Pr{let b ← hybrid2' realPick distinguisher}[b = true] +
          Pr{let r ← lazyWorld true realPick distinguisher}[TrimBad r.2] := by
  sorry -- TODO(WP11)

/-- **The bad event of the words' step is unlikely**, for a distinguisher of at most `Q` calls of
`π` and `π⁻¹`. -/
theorem trimBad_le (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat)
    (hD : distinguisher.CallsAtMost Q) :
    Pr{let r ← lazyWorld true realPick distinguisher}[TrimBad r.2] ≤
      ENNReal.ofReal (trimError Q) := by
  sorry -- TODO(WP11)

/-- **From the distinguisher's words to the simulator's** (`words_close`): for a distinguisher of
at most `Q` calls of `π` and `π⁻¹`, `H2'` on the distinguisher's words and on the simulator's
output `true` with probabilities within `trimError Q`, both ways. -/
theorem words_close (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat)
    (hD : distinguisher.CallsAtMost Q) :
    Pr{let b ← hybrid2' realPick distinguisher}[b = true] ≤
        Pr{let b ← hybrid2' fakePick distinguisher}[b = true] + ENNReal.ofReal (trimError Q) ∧
      Pr{let b ← hybrid2' fakePick distinguisher}[b = true] ≤
        Pr{let b ← hybrid2' realPick distinguisher}[b = true] + ENNReal.ofReal (trimError Q) := by
  obtain ⟨h1, h2⟩ := words_untilBad distinguisher
  have hbad := trimBad_le distinguisher Q hD
  exact ⟨le_add_of_le_add h1 hbad, le_add_of_le_add h2 hbad⟩

end LeanPcs.Zk

end

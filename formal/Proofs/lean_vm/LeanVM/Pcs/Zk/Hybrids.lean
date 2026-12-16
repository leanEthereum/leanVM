module

public import LeanVM.Pcs.Zk.Transfer
public import LeanVM.Pcs.Zk.Iop

/-!
# The hybrids of leanPCS's zero knowledge

The games between hybrid `H1` (`romWorld`, the real world in the two-oracle random-oracle model)
and the ideal world, and the statement of each step. `Main.lean` assembles them.

* **The Merkle-lazy prover** (`plantTree`, `openLeaves`, `runFromLazy`, `lazyProve`,
  `lazyWorldWith`): every leaf digest of every tree is a fresh uniform digest, the nodes above are
  hashed, and `H` is programmed at a leaf when it is opened. It never hashes a leaf it does not
  open, so it reads the committed matrices at the opened rows only.
* **The game as a computation with oracles** (`LSpec`, `lazyGame`): coins, `H`, `π` and `π⁻¹`
  (`ZSpec`), and two more calls, to program `H` at a point and to record the leaves of a planted
  tree, which only the bad events read.
* **The random-oracle run** (`lazyImpl`, `lazyWorld`): the calls of `ZSpec` are answered as in
  `romWorld` (`romWorld_eq`), and a programmed point is written in the cache of `H`.
* **The hybrids**: `hybrid2` (Merkle-lazy, the coins of `commit` drawn before it), `hybrid2'` (the
  coins of `commit` drawn in `prove`, the prover's words chosen by a `Picker`), `hybrid3` (the
  prover silent after a code switch whose pad weights are all zero, and on the distinguisher's
  words when the commitment's values are not theirs at the recomputed points).
* **The steps**: `merkleLazy_close` (from `merkleLazy_untilBad` and `merkleLazy_bad_le`, with the
  bad events `M1` and `M2` on the log of `lazyWorldLogged`), `commit_coins_commute`, `trim_close`,
  `words_equiv`. The last one applies the interactive engine (`adaptive_equiv`, stated here as
  the interface expected of `Common.Interactive`) to the prover as a strategy (`toStrategy`),
  whose plays against a fixed answerer have one law for words of one leakage
  (`fixedAnswer_equiv`), which the shift lemma (`shift`) gives.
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

/-- **A choice guarded by the commitment's values**: the distinguisher's words unless they take the
commitment's values at the recomputed out-of-domain points. The simulated permutation repeats its
answers except on a collision, so the guard fails with a small probability only. -/
def guardPick (pick : Picker) : Picker := fun shape words commitment claim oodPoints ↦
  let table := words.toList.map ofK
  if (multilinearEval table oodPoints.1, multilinearEval table oodPoints.2) = commitment.oodValues
  then pick shape words commitment claim oodPoints else words

/-! ## The silent prover -/

/-- **A script that sends zero once the challenges it has received are `bad`**: the same moves, and
the same committed matrices. -/
def _root_.LeanVM.Prover.Script.muteWhen {α : Type} (bad : List E → Bool) :
    Script α → List E → Script α
  | .ret a, _ => .ret a
  | .send x k, seen => .send (if bad seen then 0 else x) (k.muteWhen bad seen)
  | .sample k, seen => .sample fun c ↦ (k c).muteWhen bad (seen ++ [c])
  | .grind k, seen => .grind (k.muteWhen bad seen)
  | .commit word k, seen => .commit word (k.muteWhen bad seen)
  | .query k, seen => .query fun rows ↦ (k rows).muteWhen bad seen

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

/-- **The prover's program in `prove`**: the honest `proveWhir`, silent after an all-zero `β` when
`trim` is set. -/
def provingScript (trim : Bool) (levels : List Level) (lanes : List (List K))
    (claims : List (List E × E)) (coins : List SwitchRandomness) : Script Unit :=
  if trim then (proveWhir levels lanes claims coins).muteWhen (zeroBeta levels) []
  else proveWhir levels lanes claims coins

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

/-- **A tree planted lazily** on a matrix: its leaves recorded, its leaf digests fresh
(`plantLevels`). No leaf is hashed. -/
def plantTree (height : Nat) (word : Word) : M Tree := do
  ops.note (leafContents height word)
  let levels ← plantLevels ops height
  pure ⟨height, word, levels⟩

/-- **The leaves of a tree opened**: `H` programmed at each opened row with the leaf's digest. -/
def openLeaves (tree : Tree) (positions : List Nat) (rows : List (List K)) : M Unit :=
  (positions.zip rows).forM fun (x, row) ↦
    ops.program (row.flatMap K.toBytes) ((tree.levels.getD 0 #[]).getD (x % 2 ^ tree.height) default)

/-- **`Prover.runFromWithHash` with lazy trees**: a `commit` plants its tree (`plantTree`), and a
`query` programs `H` at the opened leaves before the run goes on (`openLeaves`). -/
def runFromLazy (fuel : Nat) {A B : Type} :
    PcsProgram A → Option (Script B) → Sponge → List (Tree × Nat) → M (Option Bytes)
  | .ret _, _, _, _ => pure (some [])
  | .fail, _, _, _ => pure (some [])
  | .read k, S, sp, cs => do
    let sp' ← absorb ops.perm sp (Script.msgOf S) dsObserve
    let rest ← runFromLazy fuel (k (Script.msgOf S)) (Script.afterSend S) sp' cs
    pure (rest.map ((Script.msgOf S).toBytes ++ ·))
  | .sample k, S, sp, cs => do
    let (challenge, sponge) ← squeeze ops.perm sp
    runFromLazy fuel (k challenge) (Script.afterSample challenge S) sponge cs
  | .grind bits k, S, sp, cs => do
    match ← findNonceM ops.perm bits sp fuel with
    | none => pure none
    | some n => do
      let (_, sponge) ← absorbNonce ops.perm sp n
      let rest ← runFromLazy fuel k (Script.afterGrind S) sponge cs
      pure (rest.map (n.toBytes ++ ·))
  | .commit ht _ row k, S, sp, cs => do
    let tree ← plantTree ops ht (Script.wordOf S)
    let sp0 ← absorb ops.perm sp (digestHalves tree.root).1 dsObserve
    let sp1 ← absorb ops.perm sp0 (digestHalves tree.root).2 dsObserve
    let rest ← runFromLazy fuel k (Script.afterCommit S) sp1 (cs ++ [(tree, row)])
    pure (rest.map (digestBytes tree.root ++ ·))
  | .query i ps _ k, S, sp, cs => match cs[i]? with
    | none => pure (some [])
    | some (tree, row) => do
      let rows := ps.map fun x ↦ tree.word (x % 2 ^ tree.height)
      openLeaves ops tree ps rows
      let rest ← runFromLazy fuel (k rows) (Script.afterQuery rows S) sp cs
      let rowTree := { tree with word := fun x ↦ (tree.word x).take row }
      pure (rest.map (· ++ rowTree.openingBytes row ps))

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

/-- **The Merkle-lazy opening**, of `claim` on `commitment`, the tree of level `0` having the
levels `firstLevels`. The coins of `commit` are `early`, or drawn here; then the coins of the code
switches; then `Prover.proveWithHash` on the words `usedWords` gives from the recomputed
out-of-domain points, with the trees lazy (`runFromLazy`) and the prover's program
`provingScript trim`. The leaves of level `0` are recorded once the coins fix them. -/
def lazyProve (trim : Bool) (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (firstLevels : Array (Array Digest256)) (early : Option (LaneRandomness K))
    (usedWords : List E × List E → Vector K (2 ^ shape.n)) : M (Option Proof) := do
  let randomness ← match early with
    | some randomness => pure randomness
    | none => ops.lift (Rpm.liftCoins (sampleCommitRandomness shape))
  let coins ← ops.lift (Rpm.liftCoins (sampleProveRandomness shape))
  match ladder shape.n shape.logInvRate with
  | some levels@(first :: _) => do
    let oodPoints ← oodPointsWith ops.perm shape commitment.root
    let seed ← claimSeedWith ops.perm shape commitment claim
    let claims := inputClaims commitment claim oodPoints
    let verifier := verifyWhir levels claims
    let lanes := levelLanes first (usedWords oodPoints).toArray randomness
    let tree : Tree := ⟨first.logDomain, encodeFirst first lanes, firstLevels⟩
    ops.note (leafContents tree.height tree.word)
    let prover := provingScript trim levels lanes claims coins
    match ← runFromLazy ops proverFuel verifier (some prover) ⟨seed, [], none⟩
        [(tree, shape.lanes)] with
    | none => pure none
    | some proof =>
      let roots := [(commitment.root, first.logDomain, shape.lanes, shape.lanes)]
      match ← pcsRunWithHash ops.hash ops.perm verifier ⟨⟨seed, [], none⟩, proof, roots, {}⟩ with
      | some (betas, _) => pure (if betas.all (·.any (· ≠ 0)) then some proof else none)
      | none => pure none
  | _ => pure none

/-- **The Merkle-lazy world.** The distinguisher's choice; for a valid shape, the coins of `commit`
unless `late`, the lazy tree of level `0` (`plantFirst`), the commitment of its root with the values
of the distinguisher's words at the out-of-domain points, the distinguisher's point, the lazy
opening (`lazyProve`) on the words that `pick` gives, and the distinguisher's bit. -/
def lazyWorldWith (late trim : Bool) (pick : Picker) (distinguisher : ZeroKnowledgeDistinguisher) :
    M Bool := do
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
    let proof ← lazyProve ops trim choice.shape commitment claim firstLevels early
      (pick choice.shape choice.words commitment claim)
    ops.lift (decide proof)
  else
    pure false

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
def lazyGame (late trim : Bool) (pick : Picker) (distinguisher : ZeroKnowledgeDistinguisher) :
    OracleComp LSpec Bool :=
  lazyWorldWith lazyOps late trim pick distinguisher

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

/-- **The Merkle-lazy world in the two-oracle random-oracle model.** -/
noncomputable def lazyWorld (late trim : Bool) (pick : Picker)
    (distinguisher : ZeroKnowledgeDistinguisher) : ProbComp Bool :=
  runRom (simulateQ (lazyImpl plainBase) (lazyGame late trim pick distinguisher))

/-- A computation of `ZSpec` among those of `LSpec`. -/
def embedZ {α : Type} (x : OracleComp ZSpec α) : OracleComp LSpec α :=
  simulateQ (fun t ↦ liftM (LSpec.query (.inl t))) x

/-- **Hybrid `H1` in the form of the hybrids after it**: `romWorld` is the game `zkGame`, read
among the computations of `LSpec`, run as they are. -/
theorem romWorld_eq (distinguisher : ZeroKnowledgeDistinguisher) :
    romWorld distinguisher =
      runRom (simulateQ (lazyImpl plainBase) (embedZ (zkGame distinguisher))) := by
  sorry -- TODO(WP6)

/-! ## The hybrids -/

/-- **Hybrid `H2`**: the Merkle-lazy world on the distinguisher's words, the coins of `commit`
drawn before it as in the real world. -/
noncomputable def hybrid2 (distinguisher : ZeroKnowledgeDistinguisher) : ProbComp Bool :=
  lazyWorld false false realPick distinguisher

/-- **Hybrid `H2'`**: the Merkle-lazy world with the coins of `commit` drawn in `prove`, on the
words that `pick` gives. -/
noncomputable def hybrid2' (pick : Picker) (distinguisher : ZeroKnowledgeDistinguisher) :
    ProbComp Bool :=
  lazyWorld true false pick distinguisher

/-- **Hybrid `H3`**: `H2'` with the prover silent after an all-zero `β`, on the words that `pick`
gives when the commitment's values are the distinguisher's words' at the recomputed out-of-domain
points, and on the distinguisher's words otherwise (`guardPick`). -/
noncomputable def hybrid3 (pick : Picker) (distinguisher : ZeroKnowledgeDistinguisher) :
    ProbComp Bool :=
  lazyWorld true true (guardPick pick) distinguisher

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
  (fun r ↦ (r.1, r.2.2)) <$>
    ((simulateQ (lazyImpl loggedBase) (lazyGame false false realPick distinguisher)).run'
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

/-- **The error of the silent prover**: a code switch with all pad weights zero, each a fresh
challenge of `192` bits unless a duplex input of `prove` was asked before, the first of which
holds the uniform mask sum `μ̃` of level `0`; and the simulated permutation repeating its answers
at the out-of-domain points. -/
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
coins of `commit`, so drawing them in `prove` changes nothing. -/
theorem commit_coins_commute (distinguisher : ZeroKnowledgeDistinguisher) :
    Pr{let b ← hybrid2 distinguisher}[b = true] =
      Pr{let b ← hybrid2' realPick distinguisher}[b = true] := by
  sorry -- TODO(WP8)

/-- **From `H2'` to `H3`** (`trim_close`): for a distinguisher of at most `Q` calls of `π` and
`π⁻¹` and any choice of the prover's words, `H2'` and `H3` output `true` with probabilities within
`trimError Q`, both ways. -/
theorem trim_close (pick : Picker) (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat)
    (hD : distinguisher.CallsAtMost Q) :
    Pr{let b ← hybrid2' pick distinguisher}[b = true] ≤
        Pr{let b ← hybrid3 pick distinguisher}[b = true] + ENNReal.ofReal (trimError Q) ∧
      Pr{let b ← hybrid3 pick distinguisher}[b = true] ≤
        Pr{let b ← hybrid2' pick distinguisher}[b = true] + ENNReal.ofReal (trimError Q) := by
  sorry -- TODO(WP11)

/-! ## The prover as a strategy -/

/-- **A move of the prover** in `prove`, as the verifier's program orders them: a scalar sent, a
challenge asked, a proof of work of `bits` bits passed, a matrix of `2^height` rows committed
(its rows withheld), and the rows of commitment `index` opened at `positions`. -/
inductive ProverMove where
  | send (x : E)
  | sample
  | grind (bits : Nat)
  | commit (height row : Nat)
  | openRows (index : Nat) (positions : List Nat) (rows : List (List K))

/-- The answer to a move: a challenge to `sample`, nothing otherwise. -/
@[reducible] def ProverMove.Answer : ProverMove → Type
  | .sample => E
  | _ => Unit

/-- **The script `S` against the verifier's program `P` as a strategy**: the moves of `runFromLazy`
that depend on the script, in order, the matrices committed so far kept with their heights. A
committed matrix is read at the opened rows only. -/
def toStrategy {A B : Type} :
    PcsProgram A → Option (Script B) → List (Word × Nat) →
      Rpm.Free ProverMove ProverMove.Answer Unit
  | .ret _, _, _ => .pure ()
  | .fail, _, _ => .pure ()
  | .read k, S, words =>
    .query (.send (Script.msgOf S)) fun _ ↦
      toStrategy (k (Script.msgOf S)) (Script.afterSend S) words
  | .sample k, S, words =>
    .query .sample fun c ↦ toStrategy (k c) (Script.afterSample c S) words
  | .grind bits k, S, words =>
    .query (.grind bits) fun _ ↦ toStrategy k (Script.afterGrind S) words
  | .commit height _ row k, S, words =>
    .query (.commit height row) fun _ ↦
      toStrategy k (Script.afterCommit S) (words ++ [(Script.wordOf S, height)])
  | .query i ps _ k, S, words => match words[i]? with
    | none => .pure ()
    | some (word, height) =>
      .query (.openRows i ps (ps.map fun x ↦ word (x % 2 ^ height))) fun _ ↦
        toStrategy (k (ps.map fun x ↦ word (x % 2 ^ height)))
          (Script.afterQuery (ps.map fun x ↦ word (x % 2 ^ height)) S) words

/-- **The prover's strategy in `prove`** on words and coins: `provingScript` against `verifyWhir`
on the three claims, the oracle of level `0` its first matrix. -/
def proverStrategy (trim : Bool) (shape : Shape) (levels : List Level) (first : Level)
    (commitment : Commitment) (claim : PcsClaim shape.n) (oodPoints : List E × List E)
    (words : Vector K (2 ^ shape.n)) (randomness : LaneRandomness K)
    (coins : List SwitchRandomness) : Rpm.Free ProverMove ProverMove.Answer Unit :=
  let claims := inputClaims commitment claim oodPoints
  let lanes := levelLanes first words.toArray randomness
  toStrategy (verifyWhir levels claims) (some (provingScript trim levels lanes claims coins))
    [(encodeFirst first lanes, first.logDomain)]

/-! ## The interactive engine: the interface expected of `Common.Interactive` -/

/-- **A deterministic answerer** of a strategy's moves: the answer to a move, from the moves and
the answers before it. -/
abbrev Answerer (Q : Type) (A : Q → Type) : Type := List ((q : Q) × A q) → (q : Q) → A q

/-- **The play of a strategy against an answerer** after `history`: the moves with their answers,
in order, and the strategy's value. -/
def playAgainst {Q : Type} {A : Q → Type} {α : Type} (answerer : Answerer Q A) :
    Rpm.Free Q A α → List ((q : Q) × A q) → List ((q : Q) × A q) × α
  | .pure a, history => (history, a)
  | .query q k, history =>
    playAgainst answerer (k (answerer history q)) (history ++ [⟨q, answerer history q⟩])

/-- **Adaptive lifting** (the engine's `L1`): two families of strategies, on secrets of the laws
`μ` and `μ'`, whose plays against each deterministic answerer have one law, have one law of
outcome in every randomized environment with a state. -/
theorem adaptive_equiv {Ω Ω' Q : Type} {A : Q → Type} {α σ : Type}
    (μ : ProbComp Ω) (μ' : ProbComp Ω') (P : Ω → Rpm.Free Q A α) (P' : Ω' → Rpm.Free Q A α)
    (hfixed : ∀ answerer : Answerer Q A,
      ((fun ρ ↦ playAgainst answerer (P ρ) []) <$> μ) =ᵈ
        ((fun ρ ↦ playAgainst answerer (P' ρ) []) <$> μ'))
    (env : (q : Q) → StateT σ ProbComp (A q)) (s : σ) :
    (μ >>= fun ρ ↦ ((P ρ).interp env).run s) =ᵈ
      (μ' >>= fun ρ ↦ ((P' ρ).interp env).run s) := by
  sorry -- TODO(WP1)

/-! ## The algebraic steps -/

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

/-- **Fixed-answer equivalence** (`fixedAnswer_equiv`). At a valid shape, for words of one leakage
at the claim's point and at out-of-domain points of `n` coordinates, the plays of the silent
prover's strategy against a deterministic answerer have one law, the coins uniform. -/
theorem fixedAnswer_equiv {shape : Shape} (hvalid : shape.Valid) {first : Level}
    {rest : List Level} (hlevels : ladder shape.n shape.logInvRate = some (first :: rest))
    (commitment : Commitment) (claim : PcsClaim shape.n) (oodPoints : List E × List E)
    (hood : oodPoints.1.length = shape.n ∧ oodPoints.2.length = shape.n)
    (words words' : Vector K (2 ^ shape.n))
    (hleak : leakage shape claim.point oodPoints words =
      leakage shape claim.point oodPoints words')
    (answerer : Answerer ProverMove ProverMove.Answer) :
    ((sampleCommitRandomness shape).toProbComp >>= fun randomness ↦
      (sampleProveRandomness shape).toProbComp >>= fun coins ↦
        pure (playAgainst answerer (proverStrategy true shape (first :: rest) first commitment
          claim oodPoints words randomness coins) [])) =ᵈ
      ((sampleCommitRandomness shape).toProbComp >>= fun randomness ↦
        (sampleProveRandomness shape).toProbComp >>= fun coins ↦
          pure (playAgainst answerer (proverStrategy true shape (first :: rest) first commitment
            claim oodPoints words' randomness coins) [])) := by
  sorry -- TODO(WP5)

/-- **From `H3` on the distinguisher's words to `H3` on the simulator's** (`words_equiv`, the
application of `adaptive_equiv`): the two output `true` with the same probability. After the
distinguisher's point, `H3` draws the coins and runs the prover's strategy in an environment that
holds the sponge, the simulator, the two random oracles, the lazy trees, the grinds, the
verifier's run and the distinguisher's decision, and the guarded words have one leakage
(`leakage_fakeWords`). -/
theorem words_equiv (distinguisher : ZeroKnowledgeDistinguisher) :
    Pr{let b ← hybrid3 realPick distinguisher}[b = true] =
      Pr{let b ← hybrid3 fakePick distinguisher}[b = true] := by
  sorry -- TODO(WP6)

end LeanPcs.Zk

end

module

public import LeanVM.Pcs.Zk.Transfer
public import LeanVM.Pcs.Zk.Moves
public import Common.Interactive

/-!
# The hybrids of leanPCS's zero knowledge

The games between hybrid `H1` (`romWorld`, the real world in the two-oracle random-oracle model)
and the ideal world, and the errors of the steps between them, which `Main.lean` assembles.

* **The table the prover holds** (`Pick`): the table it commits, of which the commitment shows
  the value at the out-of-domain point, and the table it opens, from the point and the claimed
  value. `realPick`: the layout's table of the data, for both. `fakePick`: the table of zero data
  for the commitment, and for the opening a table of data with the claimed value at the point,
  its masks shifted so that it keeps the committed value at the out-of-domain point. It never
  reads the data.
* **The Merkle-lazy prover** (`plantLevels`, `lazyCommit`, `driveLazy`, `lazyProve`): the tree of
  level `0` of each commitment is planted with fresh uniform leaf digests, the nodes above
  hashed, and `H` is programmed at a leaf when its row is opened. The trees of the later levels
  are built as the honest prover builds them. No leaf of level `0` is hashed unless it is opened,
  and the table is read at the out-of-domain point and by the prover's moves only.
* **The game as a computation with oracles** (`LSpec`, `lazyGame`) and **its run in the
  random-oracle model** (`lazyImpl`, `lazyWorld`), where a programmed point is written in the
  cache of `H`.
* **The steps** (`RomCloseLazy`, `LazyCloseFake`, `RefuseClose`) and their errors.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script findNonceM stackWordFast)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The table the prover holds -/

/-- The value of the multilinear extension of a table of words at a point. -/
def evalWords {m : Nat} (words : Vector K (2 ^ m)) (point : List E) : E :=
  multilinearEval (words.toList.map ofK) point

/-- The sum of two tables of words, word by word. -/
def addWords {m : Nat} (a b : Vector K m) : Vector K m := Vector.zipWith (· + ·) a b

/-- **The table the prover holds**, from the masks of a commitment: the table it commits, and
the table it opens from the out-of-domain point, the data point and the claimed value. -/
structure Pick (n : Nat) where
  committed : Vector K (2 ^ (n + 2)) → Vector K (2 ^ (n + 2))
  opened : Vector K (2 ^ (n + 2)) → List E → Vector E n → E → Vector K (2 ^ (n + 2))

/-- **The honest prover's table**: the data in the layout with the masks. -/
def realPick (n : Nat) (data : Vector K (2 ^ n)) : Pick n where
  committed masks := Zk.table data masks
  opened masks _ _ _ := Zk.table data masks

open Classical in
/-- **Data with a given value at a point**, if there is any; the zero data otherwise. -/
noncomputable def fakeData {n : Nat} (p : Vector E n) (value : E) : Vector K (2 ^ n) :=
  if h : ∃ data : Vector K (2 ^ n), evalWords data p.toList = value then h.choose
  else Vector.replicate _ 0

open Classical in
/-- **Masks that cancel the data** `fakeData p value` at the out-of-domain point, if there are
any; the zero masks otherwise. -/
noncomputable def fakeMask {n : Nat} (oodPoint : List E) (p : Vector E n) (value : E) :
    Vector K (2 ^ (n + 2)) :=
  if h : ∃ masks : Vector K (2 ^ (n + 2)),
      evalWords (Zk.table (fakeData p value) masks) oodPoint = 0 then h.choose
  else Vector.replicate _ 0

/-- **The simulator's table**: the layout's table of zero data for the commitment; for the
opening, data with the claimed value at the point, the masks shifted so that the table keeps
its value at the out-of-domain point. -/
noncomputable def fakePick (n : Nat) : Pick n where
  committed masks := Zk.table (Vector.replicate _ 0) masks
  opened masks oodPoint p value :=
    Zk.table (fakeData p value) (addWords masks (fakeMask oodPoint p value))

/-! ## The Merkle-lazy prover -/

/-- A uniform lane, from one coin with `2^64` answers. -/
def uniformLane : Rpm.Coins UInt64 := (fun i ↦ UInt64.ofNat i.val) <$> Rpm.coin (2 ^ 64 - 1)

/-- A uniform digest, its five lanes drawn in order. -/
def uniformDigest : Rpm.Coins Digest320 := do
  let a ← uniformLane
  let b ← uniformLane
  let c ← uniformLane
  let d ← uniformLane
  let e ← uniformLane
  return #v[a, b, c, d, e]

/-- **What the Merkle-lazy game calls**, in a monad: the tree hash `H`, the permutation, the
distinguisher's computations and the coins, the programming of `H` at a point, and the record of
the leaves of a planted tree. -/
structure LazyOps (M : Type → Type) where
  hash : Bytes → M Digest320
  perm : KeccakState → M KeccakState
  lift : {α : Type} → Rpm.Comp α → M α
  program : Bytes → Digest320 → M Unit
  note : List Bytes → M Unit

/-- The bytes of the leaves of a matrix of `2^height` rows, in order. -/
def leafContents (height : Nat) (word : Word) : List Bytes :=
  (List.range (2 ^ height)).map fun x ↦ (word x).flatMap K.toBytes

/-- A history of the prover's moves, each with its answer, the committed matrices shown. -/
abbrev History : Type := Rpm.Free.Transcript (Move Word) Move.Answer

/-- **A commitment of the Merkle-lazy prover**: the masks, the levels of the planted tree of
level `0`, and the commitment. -/
structure LazyCommitted (n : Nat) where
  masks : Vector K (2 ^ (n + 2))
  levels : Array (Array Digest320)
  commitment : Commitment

/-- The commitment that stands for none: no masks, no tree. -/
def LazyCommitted.none (n : Nat) : LazyCommitted n :=
  ⟨Vector.replicate _ 0, #[], ⟨default, 0⟩⟩

section Lazy

variable {M : Type → Type} [Monad M] (ops : LazyOps M)

/-- The levels of a planted tree of `2^height` leaves: fresh uniform leaf digests, and the nodes
above them hashed. -/
def plantLevels (height : Nat) : M (Array (Array Digest320)) := do
  let leaves ← (Array.range (2 ^ height)).mapM fun _ ↦ ops.lift (Rpm.liftCoins uniformDigest)
  let levels ← levelsH ops.hash height leaves
  pure levels.toArray

/-- **The Merkle-lazy commitment in the layout**, as `Prover.Zk.commitH` with the tree of level
`0` planted: for each masks, the leaves of the committed table are recorded, a tree is planted,
and the commitment is its root with the value of the committed table at the out-of-domain point
of the root; the next masks are taken while that point has a coordinate in `K`. -/
def lazyCommit {n : Nat} (pick : Pick n) (logInvRate : Nat) :
    List (Vector K (2 ^ (n + 2))) → M (Option (LazyCommitted n))
  | [] => pure none
  | masks :: rest => do
    if n + 2 < LeanPcs.Zk.minVariables then return none
    let some (first :: _) := ladder (n + 2) logInvRate | pure none
    let height := levelHeight (n + 2) first.whir
    ops.note (leafContents height (stackWordFast (n + 2) logInvRate (pick.committed masks).toArray))
    let levels ← plantLevels ops height
    let root := (levels.getD height #[]).getD 0 default
    let oodPoint ← oodPointWith ops.perm ⟨n + 2, logInvRate⟩ root
    let oodValue := evalWords (pick.committed masks) oodPoint
    let oodPoint ← oodPointWith ops.perm ⟨n + 2, logInvRate⟩ root
    if oodPoint.all fun x ↦ !inK x then return some ⟨masks, levels, ⟨root, oodValue⟩⟩
    lazyCommit pick logInvRate rest

/-- **The state of the Merkle-lazy run of the verifier's program against a script's moves**: the
program left, the sponge, the trees with their row widths, the planted tree of level `0` first,
its matrix unknown, the proof's bytes so far, front and back, the history of the moves with their
answers, whether an opening awaits its rows, whether the script's moves count no more, and
whether a grind found no nonce. -/
structure LazyDriver (A : Type) where
  program : VerifierProgram A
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
def LazyDriver.hear {A : Type} (d : LazyDriver A) (q : Move Word) (r : q.Answer) :
    LazyDriver A :=
  { d with heard := d.heard ++ [⟨q, r⟩] }

/-- **The proof of a state**: the bytes so far, none if a grind found no nonce. -/
def LazyDriver.proof {A : Type} (d : LazyDriver A) : Option Bytes :=
  if d.failed then none else some (d.front ++ d.back)

/-- **The Merkle-lazy environment of a script's moves**, as `Prover.runFromH` a move at a time,
the tree of level `0` planted. A commitment builds the tree of its matrix, as the honest prover
does. A query names the opened positions, and the rows the script then sends are the opened
leaves: for the planted tree, `H` is programmed at each with the leaf's digest. The proof's bytes
and the verifier's program go on with them. Any move that is not the program's next step stops
the script's moves from counting, as does a grind that finds no nonce; from then on a sample is
answered by one and a query by `fallback` of the history. Every move joins the history with its
answer. -/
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
      let tree ← buildTreeH ops.hash height word
      let (low, high) := rootScalars tree.root
      let sp0 ← absorb ops.perm d.sponge low dsObserve
      let sp1 ← absorb ops.perm sp0 high dsObserve
      pure ((), LazyDriver.hear
        { d with
          program := k, sponge := sp1, trees := d.trees ++ [(tree, row)]
          front := d.front ++ (low.toBytes ++ high.toBytes) } (.commit word) ())
    | _, _, _ => pure ((), d.stop.hear (.commit word) ())
  | .query => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, false, .query i ps _ => match d.trees[i]? with
      | none => pure (fallback d.heard, d.stop.hear .query (fallback d.heard))
      | some (tree, _) =>
        pure ((i, ps.map (· % 2 ^ tree.height)),
          LazyDriver.hear { d with awaiting := true } .query (i, ps.map (· % 2 ^ tree.height)))
    | _, _, _ => pure (fallback d.heard, d.stop.hear .query (fallback d.heard))
  | .rows opened => fun d ↦ match d.stopped, d.awaiting, d.program with
    | false, true, .query i ps k => match d.trees[i]? with
      | none => pure ((), d.stop.hear (.rows opened) ())
      | some (tree, row) => do
        let leaves := (ps.map (· % 2 ^ tree.height)).zip opened
        if i = 0 then
          leaves.forM fun (x, leaf) ↦
            ops.program (leaf.flatMap K.toBytes) ((tree.levels.getD 0 #[]).getD x default)
        let rowTree : Tree := { tree with word := fun x ↦ (leaves.lookup x).getD [] }
        pure ((), LazyDriver.hear
          { d with
            program := k opened, awaiting := false
            back := rowTree.openingBytes row ps ++ d.back } (.rows opened) ())
    | _, _, _ => pure ((), d.stop.hear (.rows opened) ())

/-- The challenges of a history, in order. -/
def challengesOf (history : History) : List E :=
  history.filterMap fun
    | ⟨.sample, challenge⟩ => some challenge
    | _ => none

/-- **The Merkle-lazy opening in the layout**, as `Prover.Zk.proveH` with the tree of level `0`
planted: none if the point does not hide the data. Otherwise the out-of-domain point and the
seed of the claim of `value` at the point of the table; then the prover's program on the table
that `pick` opens asks its moves of `driveLazy`, from the verifier's program; then the verifier
runs on the proof, and the proof is refused if a fold challenge of level `0` is in `K`. With the
proof, the history of the prover's moves. -/
def lazyProve {n : Nat} (pick : Pick n) (logInvRate : Nat) (committed : LazyCommitted n)
    (p : Vector E n) (value : E) : M (Option Proof × History) := do
  if !LeanPcs.Zk.hides p then return (none, [])
  let shape : Shape := ⟨n + 2, logInvRate⟩
  let point := LeanPcs.Zk.point p
  let some levels := ladder shape.n shape.logInvRate | pure (none, [])
  let claim : PcsClaim shape.n := ⟨point, value⟩
  let oodPoint ← oodPointWith ops.perm shape committed.commitment.root
  let seed ← claimSeedWith ops.perm shape committed.commitment claim
  let verifier :=
    verifyWhir levels shape.n point.toList value oodPoint committed.commitment.oodValue
  let table := pick.opened committed.masks oodPoint p value
  let prover := proveWhir levels shape.n table.toArray point.toList oodPoint
  let height := levelHeight shape.n ((levels.head?.map (·.whir)).getD ⟨0, 0, 0⟩)
  let planted : Tree := ⟨height, fun _ ↦ [], committed.levels⟩
  let start : LazyDriver (List E) :=
    ⟨verifier, ⟨seed, [], none⟩, [(planted, shape.lanes)], [], [], [], false, false, false⟩
  let (_, driver) ←
    ((prover.moves id [stackWordFast shape.n shape.logInvRate table.toArray]).interp
      (driveLazy ops proverFuel fun _ ↦ (0, []))).run start
  let some proof := driver.proof | pure (none, driver.heard)
  let some folds ← verifyFoldsH ops.hash ops.perm shape committed.commitment claim proof
    | pure (none, driver.heard)
  return (if (folds.take Whir.initialFold).all fun x ↦ !inK x then some proof else none,
    driver.heard)

/-- **The Merkle-lazy world.** The distinguisher's choice; if the layout is admitted, the masks,
the Merkle-lazy commitment (`lazyCommit`), the distinguisher's point, the Merkle-lazy opening
(`lazyProve`) of the claim of the data's value there, and the distinguisher's bit. If no
commitment is made, it is false, or, if `total`, the game goes on with the commitment that
stands for none. -/
def lazyWorldWith (total : Bool) (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (distinguisher : ZeroKnowledgeDistinguisher) : M Bool := do
  let choice ← ops.lift distinguisher
  if ZkValid choice.n choice.logInvRate then
    let masks ← ops.lift (Rpm.liftCoins (draws zkAttempts (uniformTable (choice.n + 2))))
    let made ← lazyCommit ops (pick choice.n choice.data) choice.logInvRate masks
    match if total then some (made.getD (LazyCommitted.none choice.n)) else made with
    | none => pure false
    | some committed =>
      let (p, decide) ← ops.lift (choice.choosePoint committed.commitment)
      let value := multilinearEval (choice.data.toList.map ofK) p.toList
      let (proof, _) ← lazyProve ops (pick choice.n choice.data) choice.logInvRate committed p value
      ops.lift (decide proof)
  else
    pure false

end Lazy

/-! ## The game as a computation with oracles -/

/-- **The oracles of the Merkle-lazy game**: those of `ZSpec` (coins, SHAKE256-320, `π` and
`π⁻¹`), the programming of SHAKE256-320 at a point, and the record of the leaves of a planted
tree. -/
abbrev LSpec := ZSpec + (((Bytes × Digest320) →ₒ Unit) + (List Bytes →ₒ Unit))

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
def lazyGame (total : Bool) (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (distinguisher : ZeroKnowledgeDistinguisher) : OracleComp LSpec Bool :=
  lazyWorldWith lazyOps total pick distinguisher

/-! ## The random-oracle run -/

/-- The state of the indifferentiability simulator, on bytes. -/
abbrev RomSim : Type := Common.SimState Common.DigestBytes320 Common.KRest320 Common.KCap

/-- The cache of the two random oracles `H` and `F`, on bytes. -/
abbrev RomCache : Type := HFS.QueryCache

/-- **How the two random oracles are held**: the answers to coins, `H` and `F`, the programming of
`H` at the bytes of a point, and the record of a planted tree's leaves. -/
structure RomBase (B : Type → Type) where
  oracle : QueryImpl HFSpec B
  program : Bytes → Common.DigestBytes320 → B Unit
  note : List Bytes → B Unit

/-- **The Merkle-lazy game's oracles in the two-oracle random-oracle model.** A query of `ZSpec` is
read on bytes (`toRSpec`) and answered as in `romWorld`: a coin and SHAKE256-320 by the base, `π`
and `π⁻¹` by the indifferentiability simulator over the base. The two other calls go to the
base, which programs `H` at the input of the hash for the point (`hKey`). -/
noncomputable def lazyImpl {B : Type → Type} [Monad B] (base : RomBase B) :
    QueryImpl LSpec (StateT RomSim B)
  | .inl t => StateT.mk fun σ ↦
      simulateQ base.oracle
        ((simulateQ (Common.advImpl2 Common.padding320) (toRSpec t)).run σ)
  | .inr (.inl (data, digest)) => StateT.lift (base.program data (digest320Equiv digest))
  | .inr (.inr leaves) => StateT.lift (base.note leaves)

/-- **The two random oracles, lazily sampled**: a programmed point is written in the cache of `H`
at its input of the hash (`hKey`), over what it held, and nothing is recorded. -/
noncomputable def plainBase : RomBase (StateT RomCache ProbComp) where
  oracle := HFS.romImpl
  program data digest := modify fun cache ↦ cache.cacheQuery (.inl (hKey data)) digest
  note _ := pure ()

/-- A run in the two-oracle random-oracle model from the simulator's first state and no answer. -/
noncomputable def runRom {α : Type} (x : StateT RomSim (StateT RomCache ProbComp) α) :
    ProbComp α :=
  (x.run' (Common.SimState.init Common.KState320.zero)).run' ∅

/-- **The Merkle-lazy world in the two-oracle random-oracle model.** -/
noncomputable def lazyWorld (total : Bool) (pick : (n : Nat) → Vector K (2 ^ n) → Pick n)
    (distinguisher : ZeroKnowledgeDistinguisher) : ProbComp Bool :=
  runRom (simulateQ (lazyImpl plainBase) (lazyGame total pick distinguisher))

/-! ## The error terms -/

/-- **A fold challenge of level `0` in `K`**: six challenges, each with probability `2^-128`. -/
def foldInKError : Rat := 6 / 2 ^ 128

/-- **The error left to the bad histories** of the Merkle-lazy step: a fold challenge of level `0`
in `K`; the challenges that are not good, the leaves whose lane the out-of-domain point
vanishes on, a proof of work that finds no nonce, and the freshness of the oracles' answers, for
a leaf of a planted tree to stop being hidden. -/
def leafBadError (Q : Nat) : Rat :=
  foldInKError + ((Q : Rat) + 2 ^ 38) / 2 ^ 191 + ((Q : Rat) + 2 ^ 37) / 2 ^ 309

/-- The error of `M1`: each call of `H` meets a planted leaf that is not opened with probability
at most `2^-1088` for each leaf, for good challenges, and the challenges are good but rarely. -/
def m1Error (Q : Nat) : Rat := leafBadError Q + ((Q : Rat) + 2 ^ 82) / 2 ^ 1000

/-- The error of `M2`: two rows of a table with uniform masks, or of two such tables, agree on
their first `17` words with probability `2^-1088`. -/
def m2Error : Rat := 1 / 2 ^ 200

/-- **The error of the Merkle-lazy step**: `H` asked at the bytes of a planted leaf that is not
opened, two equal leaves, and the challenges for which a leaf is not hidden. -/
def lazyError (Q : Nat) : Rat := m1Error Q + m2Error

/-- **The error of the tables' step**: a duplex input of the opening asked before the opening,
the first of which holds the first round message, uniform given the commitment; then, every
challenge fresh, the challenges for which the opening does not hide the data, a fold challenge of
level `0` in `K` among them. -/
def wordsError (Q : Nat) : Rat :=
  foldInKError + ((Q : Rat) + 2 ^ 37) / 2 ^ 191 + ((Q : Rat) + 2 ^ 37) / 2 ^ 309

/-- **The error of the refusals' step**: every commitment refused, each by an out-of-domain
point, a fresh hash of its root, with a coordinate in `K`. The first attempt is refused with
probability at most `32 / 2^128` plus the freshness of its root and of the point's inputs, and
the second, from any state the first leaves, with at most as much: the probability of both is
the product. -/
def refuseError (Q : Nat) : Rat := ((Q : Rat) + 2 ^ 41) / 2 ^ 200

/-! ## The steps -/

/-- **`H1` and the Merkle-lazy world on the honest table** output `true` with probabilities
within `lazyError Q`, both ways. -/
def RomCloseLazy : Prop :=
  ∀ (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat), distinguisher.CallsAtMost Q →
    Pr{let b ← romWorld distinguisher}[b = true] ≤
        Pr{let b ← lazyWorld false realPick distinguisher}[b = true] +
          ENNReal.ofReal (lazyError Q) ∧
      Pr{let b ← lazyWorld false realPick distinguisher}[b = true] ≤
        Pr{let b ← romWorld distinguisher}[b = true] + ENNReal.ofReal (lazyError Q)

/-- **The Merkle-lazy worlds on the honest table and on the simulator's** output `true` with
probabilities within `wordsError Q`, both ways. -/
def LazyCloseFake : Prop :=
  ∀ (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat), distinguisher.CallsAtMost Q →
    Pr{let b ← lazyWorld false realPick distinguisher}[b = true] ≤
        Pr{let b ← lazyWorld false (fun n _ ↦ fakePick n) distinguisher}[b = true] +
          ENNReal.ofReal (wordsError Q) ∧
      Pr{let b ← lazyWorld false (fun n _ ↦ fakePick n) distinguisher}[b = true] ≤
        Pr{let b ← lazyWorld false realPick distinguisher}[b = true] +
          ENNReal.ofReal (wordsError Q)

/-- **The Merkle-lazy world on the simulator's table, false or going on when no commitment is
made**, outputs `true` with probabilities within `refuseError Q`, both ways. -/
def RefuseClose : Prop :=
  ∀ (distinguisher : ZeroKnowledgeDistinguisher) (Q : Nat), distinguisher.CallsAtMost Q →
    Pr{let b ← lazyWorld false (fun n _ ↦ fakePick n) distinguisher}[b = true] ≤
        Pr{let b ← lazyWorld true (fun n _ ↦ fakePick n) distinguisher}[b = true] +
          ENNReal.ofReal (refuseError Q) ∧
      Pr{let b ← lazyWorld true (fun n _ ↦ fakePick n) distinguisher}[b = true] ≤
        Pr{let b ← lazyWorld false (fun n _ ↦ fakePick n) distinguisher}[b = true] +
          ENNReal.ofReal (refuseError Q)

end LeanPcs.Zk

end

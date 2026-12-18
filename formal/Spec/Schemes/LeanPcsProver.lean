module

public import Spec.Schemes.LeanPcsVerifier
public import Spec.Prover.Run
public import Spec.Prover.Whir

/-!
# The honest prover of leanPCS

This file defines the honest commitment `commit` and the honest opening `prove` of leanPCS over
a permutation `π` in any monad, SHAKE256-320 the sponge over `π`. Both are deterministic.

* **The commitment** is the tree of SHAKE256-320 over leanVM's level-`0` word of the words
  (`stackWordFast`), every lane committed, with the value of the words' multilinear extension at
  the out-of-domain point of the root.
* **The opening.** `prove` runs the prover's program beside the verifier's program, with the same
  steps: leanVM's honest prover of the WHIR levels (`LeanVM.Prover.levelsA`) with a grind before
  each fold challenge, from the weight table of the two batched claims. Its only search is the
  proof-of-work nonce search of each grind, bounded by `fuel`.
* **The zero-knowledge layout** (`Zk.commit`, `Zk.prove`): the commitment to data inside a table
  whose other words are the prover's coins, and the opening of a claim on the data, with the
  cases in which the prover commits again or gives no opening.
-/

@[expose] public section

namespace LeanPcs.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

/-! ## The levels -/

/-- `k` rounds of the sumcheck on the product of the weight `w` and the folded polynomial `p`, as
the stock `foldRoundsA`, with a grind of `bits` bits before the challenge of each round; the tables
left. -/
def groundFoldRounds (bits : Nat) : Nat → Array E → Array E → Script (Array E × Array E)
  | 0, w, p => return (w, p)
  | k + 1, w, p => do
    Script.sendList (wire none (prodRound (w, p)))
    Script.grindBits bits
    let alpha ← Script.sampleE
    let (w, p) := prodFold (w, p) alpha
    groundFoldRounds bits k w p

/-- **The WHIR levels** from a level whose weight and folded polynomial are the tables `w` and
`p`, `mu` the variables before its folds: the stock `levelsA`, with a grind before each fold
challenge of a level (`groundFoldRounds`). -/
def levelsA : Nat → List Level → Array E → Array E → Script Unit
  | _, [], _, _ => return ()
  | mu, ⟨level, foldGrindingBits⟩ :: rest, w, p => do
    let (w, p) ← groundFoldRounds foldGrindingBits level.fold w p
    let mu := mu - level.fold
    let depth := mu + level.logInvRate
    match rest with
    | [] => do
      Script.sendList p.toList
      Script.grindBits Whir.queryGrindingBits
      let _ ← Script.follow (sampleQueries depth level.queries)
      let _ ← Script.queryS
      (foldRoundsA mu w p).bind fun _ ↦ .ret ()
    | ⟨next, _⟩ :: _ => do
      Script.commitS (levelWordFast (mu - next.fold) next.fold next.logInvRate p)
      let z ← Script.sampleN mu
      let e := eqTable z
      Script.sendE (dotA p e)
      Script.grindBits Whir.queryGrindingBits
      let queries ← Script.follow (sampleQueries depth level.queries)
      let lam ← Script.sampleE
      let _ ← Script.queryS
      levelsA mu rest (glueTablesA lam w [e, queryTableA mu queries (powers lam queries.length)])
        p

/-- **The prover's program of the opening** (`verifyWhir`) on `levels` of the claim at `point` and
of the out-of-domain claim at `oodPoint` on the `2^n` words: receive the batching challenge `ε`,
then run the levels from the table of the words and the weight table
`eq(point, ·) + ε eq(oodPoint, ·)`. -/
def proveWhir (levels : List Level) (n : Nat) (words : Array K) (point oodPoint : List E) :
    Script Unit := do
  let epsilon ← Script.sampleE
  levelsA n levels (basisTableA n [1, epsilon] [.ood point 0, .ood oodPoint 0])
    (stackTableA n words)

/-! ## The Merkle tree -/

/-- A committed matrix with its Merkle tree of SHAKE256-320: the height, the rows, and the levels
of the tree, the `2^height` leaf digests first and the root, alone, last. -/
structure Tree where
  height : Nat
  word : Word
  levels : Array (Array Digest320)

/-- The root of a tree. -/
def Tree.root (t : Tree) : Digest320 := (t.levels.getD t.height #[]).getD 0 default

/-- The bytes of the pruned opening of a tree at `positions` (`openWith`), which the verifier reads
from the back: its tokens, the last read first. In the order they are read, the tokens are the
last `row` words of the leaf at each distinct position, ascending; then, a level at a time from
the leaves up, the sibling of each node the paths climb through that no other path gives. -/
def Tree.openingBytes (t : Tree) (row : Nat) (positions : List Nat) : Bytes :=
  let distinct := positions.eraseDups.mergeSort (· ≤ ·)
  let rows := distinct.map fun q ↦
    ((t.word (q % 2 ^ t.height)).drop ((t.word (q % 2 ^ t.height)).length - row)).flatMap K.toBytes
  let siblings := (List.range t.height).foldl (fun (acc : List Bytes × List Nat) l ↦
      let nodes := acc.2
      (acc.1 ++ (nodes.filter fun i ↦ sibling i ∉ nodes).map fun i ↦
          digestBytes ((t.levels.getD l #[]).getD (sibling i) default),
        (nodes.map (· / 2)).eraseDups))
    ([], distinct)
  (rows ++ siblings.1).reverse.flatten

/-! ## The run -/

section Run

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- The levels of a tree from a level of `2^k` nodes up to the root: parent `j` hashes nodes `2j`
and `2j + 1` (`hashPairWith`). -/
def levelsM : Nat → Array Digest320 → M (List (Array Digest320))
  | 0, level => pure [level]
  | k + 1, level => do
    let parents ← (Array.range (2 ^ k)).mapM fun j ↦
      hashPairWith π (level.getD (2 * j) default) (level.getD (2 * j + 1) default)
    let rest ← levelsM k parents
    pure (level :: rest)

/-- The Merkle tree of the `2^height` rows of a matrix, each leaf the hash of its row
(`hashLeafWith`). -/
def buildTreeM (height : Nat) (word : Word) : M Tree := do
  let leaves ← (Array.range (2 ^ height)).mapM fun x ↦ hashLeafWith π (word x)
  let levels ← levelsM π height leaves
  pure ⟨height, word, levels.toArray⟩

/-- **The prover's program `S` against the verifier's program `P`**, as the stock
`LeanVM.Prover.runFrom`, in the tree of SHAKE256-320: the same moves. A `commit` builds the tree
and sends its root as its two scalars (`rootScalars`). It is none if a grind finds no nonce below
`fuel`. -/
def runFrom (fuel : Nat) {A B : Type} :
    VerifierProgram A → Option (Script B) → Sponge → List (Tree × Nat) → M (Option Bytes)
  | .ret _, _, _, _ => pure (some [])
  | .fail, _, _, _ => pure (some [])
  | .read k, S, sp, cs => do
    let sp' ← absorb π sp (Script.msgOf S) dsObserve
    let rest ← runFrom fuel (k (Script.msgOf S)) (Script.afterSend S) sp' cs
    pure (rest.map ((Script.msgOf S).toBytes ++ ·))
  | .sample k, S, sp, cs => do
    let (challenge, sponge) ← squeeze π sp
    runFrom fuel (k challenge) (Script.afterSample challenge S) sponge cs
  | .grind bits k, S, sp, cs => do
    match ← findNonceM π bits sp fuel with
    | none => pure none
    | some n => do
      let (_, sponge) ← absorbNonce π sp n
      let rest ← runFrom fuel k (Script.afterGrind S) sponge cs
      pure (rest.map (n.toBytes ++ ·))
  | .commit ht _ row k, S, sp, cs => do
    let tree ← buildTreeM π ht (Script.wordOf S)
    let (low, high) := rootScalars tree.root
    let sp0 ← absorb π sp low dsObserve
    let sp1 ← absorb π sp0 high dsObserve
    let rest ← runFrom fuel k (Script.afterCommit S) sp1 (cs ++ [(tree, row)])
    pure (rest.map (low.toBytes ++ high.toBytes ++ ·))
  | .query i ps k, S, sp, cs => match cs[i]? with
    | none => pure (some [])
    | some (tree, row) => do
      let rows := ps.map fun x ↦ tree.word (x % 2 ^ tree.height)
      let rest ← runFrom fuel (k rows) (Script.afterQuery rows S) sp cs
      pure (rest.map (· ++ tree.openingBytes row ps))

/-! ## `commit` and `prove` -/

/-- **The honest prover's state** from `commit` to `prove` on `2^n` words. -/
structure Committed (shape : Shape) where
  words : Vector K (2 ^ shape.n)
  commitment : Commitment
  tree : Tree

/-- **The claim at `point`** on the committed words: the value of their multilinear extension. -/
def Committed.claimAt {shape : Shape} (committed : Committed shape) (point : Vector E shape.n) :
    PcsClaim shape.n :=
  ⟨point, multilinearEval (committed.words.toList.map ofK) point.toList⟩

/-- **The honest commitment** over `π` to the words. It builds the tree of leanVM's level-`0` word
of the words (`stackWordFast`), and the commitment is its root with the value of the words'
multilinear extension `f` at the point that `n` and the root fix (`oodPointWith`). It is none if
the shape has no levels. -/
def commit (shape : Shape) (words : Vector K (2 ^ shape.n)) : M (Option (Committed shape)) := do
  let some (first :: _) := ladder shape.n shape.logInvRate | pure none
  let tree ← buildTreeM π (levelHeight shape.n first.whir)
    (stackWordFast shape.n shape.logInvRate words.toArray)
  let oodPoint ← oodPointWith π shape tree.root
  let oodValue := multilinearEval (words.toList.map ofK) oodPoint
  return some ⟨words, ⟨tree.root, oodValue⟩, tree⟩

/-- **The honest opening** over `π` of the claim at `point` (`Committed.claimAt`), with at most
`fuel` nonce candidates per grind. It runs the prover's program (`proveWhir`) beside the
verifier's program (`verifyWhir`), from `claimSeedWith`, the tree of level `0` as commitment `0`.
It is none if the shape has no levels or if a grind finds no nonce below `fuel`. -/
def prove {shape : Shape} (committed : Committed shape) (point : Vector E shape.n) (fuel : Nat) :
    M (Option Proof) := do
  let some levels := ladder shape.n shape.logInvRate | pure none
  let claim := committed.claimAt point
  let oodPoint ← oodPointWith π shape committed.commitment.root
  let seed ← claimSeedWith π shape committed.commitment claim
  let verifier :=
    verifyWhir levels shape.n point.toList claim.value oodPoint committed.commitment.oodValue
  let prover := proveWhir levels shape.n committed.words.toArray point.toList oodPoint
  LeanPcs.Prover.runFrom π fuel verifier (some prover) ⟨seed, [], none⟩
    [(committed.tree, shape.lanes)]

/-! ## The zero-knowledge layout -/

/-- **The honest commitment to data in the zero-knowledge layout**, over `π`, at the rate exponent
`logInvRate`, with the prover's coins `masks`, each a table of uniform words. It commits to the
table of the data and the first masks (`Zk.table`), and takes the next masks while the
commitment's out-of-domain point has a coordinate in `K`. It is none if the table has fewer than
`2^Zk.minVariables` words, if the shape has no levels, or if every masks of the list is refused. -/
def Zk.commit {n : Nat} (logInvRate : Nat) (data : Vector K (2 ^ n)) :
    List (Vector K (2 ^ (n + 2))) → M (Option (Committed ⟨n + 2, logInvRate⟩))
  | [] => pure none
  | masks :: rest => do
    if n + 2 < LeanPcs.Zk.minVariables then return none
    let some committed ← LeanPcs.Prover.commit π ⟨n + 2, logInvRate⟩
      (LeanPcs.Zk.table data masks) | pure none
    let oodPoint ← oodPointWith π ⟨n + 2, logInvRate⟩ committed.commitment.root
    if oodPoint.all fun x ↦ !inK x then return some committed
    Zk.commit logInvRate data rest

/-- **The honest opening of data in the zero-knowledge layout**, over `π`, at the point `p` of the
data: the opening of the table at `Zk.point p` (`prove`). It is none if `p` does not hide the data
(`Zk.hides`), if `prove` gives none, or if a fold challenge of level `0` of the opening lies in
`K`: the prover then commits again. -/
def Zk.prove {n logInvRate : Nat} (committed : Committed ⟨n + 2, logInvRate⟩) (p : Vector E n)
    (fuel : Nat) : M (Option Proof) := do
  if !LeanPcs.Zk.hides p then return none
  let point := LeanPcs.Zk.point p
  let some proof ← LeanPcs.Prover.prove π committed point fuel | pure none
  let some folds ← verifyFoldsWith π ⟨n + 2, logInvRate⟩ committed.commitment
    (committed.claimAt point) proof | pure none
  return if (folds.take Whir.initialFold).all fun x ↦ !inK x then some proof else none

end Run

end LeanPcs.Prover

end

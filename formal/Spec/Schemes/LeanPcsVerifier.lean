module

public import Spec.Verifier.Whir

/-!
# The leanPCS verifier

leanPCS commits to `2^n` words of `K` and opens their multilinear extension `f` at one point of
`E^n`. The public data hold the claimed value and the value `f` takes at a point that the
commitment fixes. The opening is leanVM's WHIR opening (`Verifier/Whir.lean`, Annex B) of these two
claims, batched by a challenge `ε`, at parameters chosen for a target of `securityBits` bits of
security, with three differences:

* the Merkle trees are of SHAKE256-320 (`shake256_320With`), and a root travels as two scalars
  (`rootScalars`);
* after level `0` the levels are leanPCS's own (`ladderShape`), and so are the query counts
  (`queryTable`);
* each fold challenge follows a proof of work (`foldGrindingTable`).

It is not zero knowledge: an opening reveals linear functions of the words.

Nothing is proved of leanPCS (`formal/LIMITATIONS.md`, the leanPCS item): `securityBits` is the
target its parameters were chosen for.

## The protocol, in order

* **The levels** (`ladder`), from `n`: leanPCS's ladder shape (`ladderShape`) with its query counts
  and fold grinds.
* **The claim.** A commitment is the Merkle root of level `0`, every lane committed, and the value
  of `f` at the point that `n` and the root fix (`oodPointWith`). The transcript starts from the
  hash of the claim's bytes (`claimSeedWith`).
* **The batching.** A challenge `ε`: the target is `value + ε oodValue`, and the weight
  `eq(point, ·) + ε eq(oodPoint, ·)`.
* **The levels' rounds** (`whirLevels`): the stock `whirLevels` with a grind before each fold
  challenge (`foldRounds`).

The verifier is a program of the stock language (`VerifierProgram`), read in the tree of
SHAKE256-320 (`openWith`, `run`). It accepts only if every check passes and it reads every byte of
the proof. The run keeps what it reads (`Read`), which `verifyReadWith` returns.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

/-! ## The public shape -/

/-- The smallest number of variables `n`. -/
def minVariables : Nat := 16

/-- The largest number of variables `n`. -/
def maxVariables : Nat := 32

/-- The security target in bits. The query counts and the fold grinds (`queryTable`,
`foldGrindingTable`) were chosen for a round-by-round error of at most `2^-securityBits` for each
verifier message, that of a ground message after its grind, and the digest length of the hash
(`shake256_320With`) for a collision to cost `2^securityBits` hashes. Both are targets: no theorem
bounds either (`formal/LIMITATIONS.md`, the leanPCS item). -/
def securityBits : Nat := 160

/-- `ν_0`, the rate exponent of level `0`: `2^(ν_0)` domain points for each cell of a lane, the rate
`1/2`. -/
def logInvRate : Nat := 1

/-- `2^(ℓ_0)`, the number of lanes of level `0`. -/
def lanes : Nat := 2 ^ Whir.initialFold

/-- **A valid size**: `16 ≤ n ≤ 32`. -/
def ValidSize (n : Nat) : Prop :=
  minVariables ≤ n ∧ n ≤ maxVariables

instance {n : Nat} : Decidable (ValidSize n) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ## The levels' shape -/

/-- Bits the Reed-Solomon domain shrinks by after level `0`, so that the rate exponent rises by
`Whir.initialFold - initialReduction`. -/
def initialReduction : Nat := 4

/-- Variables folded at every level after level `0`. -/
def subsequentFold : Nat := 5

/-- The levels after the first, as pairs (fold, rate exponent): while more than
`Whir.residualMaxLog` variables remain, fold `subsequentFold` of them (or all that remain) at the
rate exponent the previous level's fold and the pending domain reduction give. `fuel` bounds the
recursion; every level folds at least one variable, so `remaining` fuel is enough. -/
def levelsFrom : (fuel remaining prevFold prevRate reduction : Nat) → List (Nat × Nat)
  | 0, _, _, _, _ => []
  | fuel + 1, remaining, prevFold, prevRate, reduction =>
    if remaining ≤ Whir.residualMaxLog then []
    else
      let rate := prevRate + prevFold - reduction
      let fold := min subsequentFold remaining
      (fold, rate) :: levelsFrom fuel (remaining - fold) fold rate Whir.subsequentReduction

/-- **The ladder's shape**, a pair (fold, rate exponent) for each level of `2^n` words: leanVM's
(`Whir.ladderShape`) with leanPCS's `initialReduction` and `subsequentFold`. Level `0` folds the
`2^Whir.initialFold` lanes at the rate exponent `logInvRate`. -/
def ladderShape (n : Nat) : List (Nat × Nat) :=
  (Whir.initialFold, logInvRate) ::
    levelsFrom n (n - Whir.initialFold) Whir.initialFold logInvRate initialReduction

/-! ## The query counts and the levels -/

/-- The query counts: entry `n - minVariables` for `2^n` words, one count `ω_i` for each level.
They are tabulated, not derived: the output of a
parameter search whose target, by the round-by-round analysis of leanVM's `thm:rbr`, is an error
of at most `2^-securityBits` for each verifier message, with a query grind of
`Whir.queryGrindingBits` bits and the fold grinds of `foldGrindingTable`. No proof checks the
search or its output (`formal/LIMITATIONS.md`, the leanPCS item). -/
def queryTable : List (List Nat) := [
  [286, 94], [286, 95, 36], [287, 95, 39], [287, 96, 40], [287, 96, 41], [287, 96, 41],
  [287, 96, 41, 24], [287, 96, 41, 26], [287, 96, 41, 26], [288, 96, 41, 26], [288, 96, 41, 26],
  [288, 96, 41, 26, 18], [289, 96, 41, 27, 19], [289, 96, 41, 27, 19], [290, 96, 41, 27, 20],
  [291, 96, 41, 27, 20], [292, 96, 42, 27, 20, 15]]

/-- The bits of the proof of work before each fold challenge `α` of a level, indexed as
`queryTable`, one count for each level. They are tabulated, not derived, by the same parameter
search. -/
def foldGrindingTable : List (List Nat) := [
  [8, 0], [13, 0, 0], [9, 9, 0], [10, 0, 1], [12, 2, 0], [13, 3, 1], [14, 5, 4, 5], [15, 6, 6, 0],
  [16, 7, 8, 3], [14, 8, 9, 7], [15, 9, 10, 11], [16, 10, 12, 15, 12], [15, 11, 13, 4, 8],
  [16, 12, 14, 5, 13], [16, 13, 15, 6, 8], [16, 14, 16, 7, 9], [16, 15, 8, 8, 10, 14]]

/-- One level of the opening: a level of leanVM's opening, and its fold grind. -/
structure Level where
  /-- `ℓ_i`, `ν_i` and `ω_i`: the fold rounds, the rate exponent and the queries. -/
  whir : Whir.Level
  /-- The bits of the proof of work before each of its fold challenges. -/
  foldGrindingBits : Nat
  deriving DecidableEq

/-- **The levels of `2^n` words**: the ladder's shape (`ladderShape`) with the tabulated query
counts and fold grinds. `none` outside the valid sizes, and `none` if the tables do not have one
count and one fold grind for each level, so that no level or grind is silently dropped. -/
def ladder (n : Nat) : Option (List Level) :=
  if ValidSize n then
    let shape := ladderShape n
    let queries := queryTable.getD (n - minVariables) []
    let foldGrindingBits := foldGrindingTable.getD (n - minVariables) []
    if shape.length = queries.length ∧ shape.length = foldGrindingBits.length then
      some (List.zipWith (fun ((fold, rate), queries) bits ↦ ⟨⟨fold, rate, queries⟩, bits⟩)
        (shape.zip queries) foldGrindingBits)
    else none
  else none

/-! ## The hash

leanPCS hashes with SHAKE256 (FIPS 202) read to 320 bits: the leaves and the nodes of its Merkle
trees and the seed of the transcript. The digest length is chosen for the target `securityBits`:
`2 * securityBits` bits, for a generic collision search to cost `2^securityBits` hashes, which the
sponge's capacity of 512 bits does not lower. No statement bounds a collision
(`formal/LIMITATIONS.md`, the leanPCS item). -/

/-- A SHAKE256-320 digest: its `40` bytes as five little-endian 64-bit words, the first five lanes
of the last state. -/
abbrev Digest320 := Vector UInt64 5

/-- The digest of `40` bytes, five little-endian words. -/
def digestOfBytes (bytes : Bytes) : Digest320 := Vector.ofFn fun i ↦ littleEndianLane bytes i

/-- The `40` bytes of a digest. -/
def digestBytes (digest : Digest320) : Bytes := digest.toList.flatMap wordBytes

/-- **A root as the two scalars it travels in**: its first three words, then its last two and a
zero word. -/
def rootScalars (root : Digest320) : E × E :=
  (E.ofLimbs (K.ofLane root[0]) (K.ofLane root[1]) (K.ofLane root[2]),
    E.ofLimbs (K.ofLane root[3]) (K.ofLane root[4]) 0)

section Hash

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- The last block of SHAKE256: the remaining `0` to `135` bytes, `0x1F` after them, zeros, and
`padLast` XORed into the last byte of the block. -/
def shakePadBlock (remainingBytes : Bytes) : Bytes :=
  ((remainingBytes ++ List.replicate (rate - remainingBytes.length) 0).modify
      remainingBytes.length (· ^^^ 0x1F)).modify (rate - 1) (· ^^^ padLast)

/-- Absorb `data` into `state` with `π`: `wholeBlockCount` whole blocks of `136` bytes, then the
padded last block (`shakePadBlock`), which holds the remaining `0` to `135` bytes. -/
def shakeAbsorbWith : (wholeBlockCount : Nat) → KeccakState → Bytes → M KeccakState
  | 0, state, data => absorbBlockWith π state (shakePadBlock data)
  | wholeBlockCount + 1, state, data => do
    let state ← absorbBlockWith π state (data.take rate)
    shakeAbsorbWith wholeBlockCount state (data.drop rate)

/-- **SHAKE256-320** over `π`: SHAKE256 (FIPS 202) of `data`, read to 320 bits, the first five
lanes of the state after the last block. -/
def shake256_320With (data : Bytes) : M Digest320 := do
  let state ← shakeAbsorbWith π (data.length / rate) (Vector.replicate 25 0) data
  pure #v[Keccak.lane state 0, Keccak.lane state 1, Keccak.lane state 2, Keccak.lane state 3,
    Keccak.lane state 4]

/-- A leaf of the Merkle tree: the hash of its words, little-endian. -/
def hashLeafWith (leaf : List K) : M Digest320 := shake256_320With π (leaf.flatMap K.toBytes)

/-- A node of the Merkle tree: the hash of its two children, left then right. -/
def hashPairWith (left right : Digest320) : M Digest320 :=
  shake256_320With π (digestBytes left ++ digestBytes right)

end Hash

/-! ## The tree of SHAKE256-320

A program of the stock language is read in the tree of SHAKE256-320: `run` is the stock
`Compile.run` with the roots and the openings of this tree. -/

/-- One query's opening as the verifier rebuilds it: the position, the leaf's words and the
siblings from the leaf up. -/
structure Opening where
  leafIndex : Nat
  leaf : List K
  /-- The siblings from the leaf up. -/
  path : List Digest320

/-- What a run read of the proof, in order: every scalar, nonces and roots' two scalars included,
and for each opening, each query's. -/
structure Read where
  scalars : List E := []
  openings : List (List Opening) := []

/-- The state of a run: the sponge, the bytes not yet read, the roots read so far, each with the
height of its tree, the width of its leaves and the width of its rows, and what was read. -/
structure PcsState where
  sponge : Sponge
  /-- The bytes not yet read: absorbed items are read from the front, openings from the back. -/
  proof : Bytes
  roots : List (Digest320 × Nat × Nat × Nat)
  read : Read := {}

/-- A digest from the back: the last `40` bytes. -/
def takeDigestBack (bytes : Bytes) : Option (Digest320 × Bytes) :=
  (takeBytesBack 40 bytes).map fun (digest, rest) ↦ (digestOfBytes digest, rest)

/-- A root from the front, as its two scalars (`rootScalars`): the root, the scalars and the bytes
left, if the last word of the second scalar is zero. -/
def takeRoot (bytes : Bytes) : Option (Digest320 × E × E × Bytes) := do
  let (low, bytes) ← takeScalar bytes
  let (high, bytes) ← takeScalar bytes
  guard (high.c2 = 0)
  pure (#v[low.c0.lane, low.c1.lane, low.c2.lane, high.c0.lane, high.c1.lane], low, high, bytes)

/-- Node `i` beside its sibling: the index of the parent, the left node and the right one. -/
def beside (i : Nat) (node sibling : Digest320) : Nat × Digest320 × Digest320 :=
  if i % 2 = 0 then (i / 2, node, sibling) else (i / 2, sibling, node)

/-- One level of the nodes of an opening, ascending, each beside its sibling: the next node where
it is the sibling, else a digest read from the back. -/
def pairUp : List (Nat × Digest320) → Bytes → Option (List (Nat × Digest320 × Digest320) × Bytes)
  | [], bytes => some ([], bytes)
  | [(i, node)], bytes =>
    (takeDigestBack bytes).map fun (sibling, bytes) ↦ ([beside i node sibling], bytes)
  | (i, node) :: (j, next) :: rest, bytes =>
    if i % 2 = 0 ∧ j = i + 1 then
      (pairUp rest bytes).map fun (pairs, bytes) ↦ ((i / 2, node, next) :: pairs, bytes)
    else do
      let (sibling, bytes) ← takeDigestBack bytes
      let (pairs, bytes) ← pairUp ((j, next) :: rest) bytes
      pure (beside i node sibling :: pairs, bytes)
termination_by nodes => nodes.length

/-- The sibling of node `q` among the pairs of a level. -/
def siblingIn (pairs : List (Nat × Digest320 × Digest320)) (q : Nat) : Digest320 :=
  match pairs.find? (·.1 = q / 2) with
  | some (_, left, right) => if q % 2 = 0 then right else left
  | none => default

section Run

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- Climb `height` levels from `nodes`, ascending, reading from the back each sibling that no node
gives: the pairs of every level, leaves first, the nodes reached and the bytes left before those
read. -/
def climbLevels : Nat → List (Nat × Digest320) → Bytes →
    M (Option (List (List (Nat × Digest320 × Digest320)) × List (Nat × Digest320) × Bytes))
  | 0, nodes, bytes => pure (some ([], nodes, bytes))
  | height + 1, nodes, bytes => match pairUp nodes bytes with
    | none => pure none
    | some (pairs, bytes) => do
      let parents ← pairs.mapM fun (i, left, right) ↦ do pure (i, ← hashPairWith π left right)
      match ← climbLevels height parents bytes with
      | none => pure none
      | some (levels, top, bytes) => pure (some (pairs :: levels, top, bytes))

/-- **Open a commitment** at `positions` from the back of the proof's bytes, a token at a time, as
the stock `Compile.openWith` in the tree of SHAKE256-320: the leaves at the distinct positions,
ascending, each `width - row` zeros then a row of `row` words read; then, a level at a time from
the leaves up, each node beside its sibling, a digest read where no other node gives it. It rejects
on a missing byte or unless every node reached at the top is `root`, and otherwise gives the opening
of each query, in query order, and the bytes left before those read. -/
def openWith (root : Digest320) (height width row : Nat) (positions : List Nat) (bytes : Bytes) :
    M (Option (List Opening × Bytes)) := do
  let distinct := positions.eraseDups.mergeSort (· ≤ ·)
  let leaves? := distinct.foldlM (m := Option) (init := (([] : List (Nat × List K)), bytes))
    fun (acc, bytes) q ↦
    (takeRowBack row bytes).map fun (words, bytes) ↦
      (acc ++ [(q, List.replicate (width - row) 0 ++ words)], bytes)
  match leaves? with
  | none => pure none
  | some (leaves, bytes) => do
    let nodes ← leaves.mapM fun (q, leaf) ↦ do pure (q, ← hashLeafWith π leaf)
    match ← climbLevels π height nodes bytes with
    | none => pure none
    | some (levels, top, bytes) =>
      if top.all (·.2 = root) then
        pure (some (positions.map (fun q ↦
          ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [],
            levels.zipIdx.map fun (pairs, level) ↦ siblingIn pairs (q / 2 ^ level)⟩), bytes))
      else pure none

/-- **The compiled reading of a program**, as the stock `Compile.run`, in the tree of SHAKE256-320
(`openWith`): run it on the state, every challenge squeezed out of the sponge and every opening
authenticated; `none` on rejection, the bytes running out included. A commitment reads the two
scalars of its root, absorbs them, and rejects unless the last word of the second is zero
(`takeRoot`). Every scalar read, a nonce and the two scalars of a root included, and every opening
is recorded (`Read`). -/
def run {A : Type} : VerifierProgram A → PcsState → M (Option (A × PcsState))
  | .ret a, s => pure (some (a, s))
  | .fail, _ => pure none
  | .read k, s => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none => do
      let sponge ← absorb π s.sponge x dsObserve
      let read := { s.read with scalars := s.read.scalars ++ [x] }
      run (k x) { s with sponge := sponge, proof := rest, read := read }
    | _, _ => pure none
  | .sample k, s => do
    let (c, sponge) ← squeeze π s.sponge
    run (k c) { s with sponge := sponge }
  | .grind bits k, s => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none => do
      let (pow, sponge) ← absorbNonce π s.sponge n
      let read := { s.read with scalars := s.read.scalars ++ [n] }
      if powOk bits pow then run k { s with sponge := sponge, proof := rest, read := read }
      else pure none
    | _, _ => pure none
  | .commit height width row k, s => match takeRoot s.proof, s.sponge.ground with
    | some (root, low, high, rest), none => do
      let sponge ← absorb π s.sponge low dsObserve
      let sponge ← absorb π sponge high dsObserve
      let read := { s.read with scalars := s.read.scalars ++ [low, high] }
      let roots := s.roots ++ [(root, height, width, row)]
      run k { s with sponge := sponge, proof := rest, roots := roots, read := read }
    | _, _ => pure none
  | .query i ps k, s => match s.roots[i]? with
    | some (root, height, width, row) => do
      match ← openWith π root height width row ps s.proof with
      | some (openings, rest) =>
        let read := { s.read with openings := s.read.openings ++ [openings] }
        run (k (openings.map (·.leaf))) { s with proof := rest, read := read }
      | none => pure none
    | none => pure none

end Run

/-! ## The levels -/

/-- `rounds` fold rounds from `claim`, as the stock `sumcheck` in plain mode at degree two, the
challenge of each round after a grind of `bits` bits: the challenges in order, and the final
claim. -/
def foldRounds (bits : Nat) : Nat → E → VerifierProgram (List E × E)
  | 0, claim => return ([], claim)
  | rounds + 1, claim => do
    let message ← sumcheckRoundPoly 3 claim none
    VerifierProgram.grindProofOfWork bits
    let challenge ← VerifierProgram.sampleChallenge
    let (point, final) ← foldRounds bits rounds (polyEval message challenge)
    return (challenge :: point, final)

/-- **One level of the opening and every level after it**: the stock `whirLevels`, with a grind
before each fold challenge of a level (`foldRounds`). -/
def whirLevels (logN laneFolds : Nat) (evaluateBasis : List E → E) :
    Nat → List Level → WhirState → VerifierProgram Unit
  | _, [], _ => VerifierProgram.fail
  | index, ⟨level, foldGrindingBits⟩ :: rest, s => do
    let (alphas, claim) ← foldRounds foldGrindingBits level.fold s.claim
    let s := { s with claim := claim, alphas := s.alphas ++ alphas }
    let mu := logN - s.alphas.length
    let depth := mu + level.logInvRate
    let lanesOf : List K → List E := fun row ↦
      if index = 0 then row.reverse.map ofK else extRow row
    match rest with
    | [] => do
      -- The final level.
      let folded ← VerifierProgram.readScalars (2 ^ mu)
      VerifierProgram.grindProofOfWork Whir.queryGrindingBits
      let queries ← sampleQueries depth level.queries
      let words ← VerifierProgram.queryOpenings index queries
      VerifierProgram.require ((List.zip queries words).all fun (query, row) ↦
        foldRow (lanesOf row) alphas = novelEval folded (subspaceAt mu (K.ofBits query)))
      let (tail, claim) ← sumcheck s.claim 3 (List.replicate mu none)
      let point := s.alphas ++ tail
      let weight := s.glued.foldl
        (fun weight glued ↦ weight + glued.scalar * glued.weightAt (point.drop glued.foldStart))
        (evaluateBasis (point.drop laneFolds ++ point.take laneFolds))
      VerifierProgram.require (weight * multilinearEval folded tail = claim)
    | ⟨next, _⟩ :: _ => do
      -- A level before the last: the next commitment, its out-of-domain sample, then the queries
      -- and `λ`, one message under one grind.
      VerifierProgram.readCommitment (levelHeight mu next) (3 * 2 ^ next.fold) (3 * 2 ^ next.fold)
      let oodPoint ← VerifierProgram.sampleChallenges mu
      let oodValue ← VerifierProgram.readScalar
      VerifierProgram.grindProofOfWork Whir.queryGrindingBits
      let queries ← sampleQueries depth level.queries
      let lam ← VerifierProgram.sampleChallenge
      let queryWeights := powers lam queries.length
      let words ← VerifierProgram.queryOpenings index queries
      let batched := sumE (List.zipWith (fun row queryWeight ↦
        queryWeight * foldRow (lanesOf row) alphas) words queryWeights)
      let s := glueLevel s lam mu oodPoint oodValue queries queryWeights batched
      whirLevels logN laneFolds evaluateBasis (index + 1) rest s

/-- **The verifier's program of the opening** on `levels` of the claim `(point, value)` and of the
out-of-domain claim `(oodPoint, oodValue)` on `2^n` words, the root of level `0` being commitment
`0`: a challenge `ε` batches the two claims, the target `value + ε oodValue` and the weight
`eq(point, ·) + ε eq(oodPoint, ·)`. -/
def verifyWhir (levels : List Level) (n : Nat) (point : List E) (value : E) (oodPoint : List E)
    (oodValue : E) : VerifierProgram Unit := do
  let epsilon ← VerifierProgram.sampleChallenge
  whirLevels n ((levels.head?.map (·.whir.fold)).getD 0)
    (fun x ↦ eqEval point x + epsilon * eqEval oodPoint x) 0 levels
    ⟨value + epsilon * oodValue, [], []⟩

/-! ## The claim and its bytes -/

/-- The version of the claim's bytes. -/
def version : Nat := 1

/-- **A commitment** to `2^n` words with the multilinear extension `f`: the Merkle root of level
`0` and the value `f` takes at the point that `n` and the root fix (`oodPointWith`). The value is
there to select at most one polynomial near the committed oracle: the design's aim, which no
theorem states (`formal/LIMITATIONS.md`, the leanPCS item). -/
structure Commitment where
  root : Digest320
  oodValue : E

/-- **A claim** on `2^n` committed words: their multilinear extension takes `value` at `point`. The
commitment is given separately. -/
structure PcsClaim (n : Nat) where
  point : Vector E n
  value : E

/-- **The 24 bytes of an element** `c_0 + c_1 y + c_2 y²` of `E`: the integer
`c_0 + c_1 2^64 + c_2 2^128`, big-endian, as the EVM holds an integer. They are the little-endian
bytes `E.toBytes` in reverse order. -/
def elementBytes (x : E) : Bytes := x.toBytes.reverse

/-- The element of `E` whose `elementBytes` are the last 24 bytes of `bytes`, with zeros on the left
if `bytes` is shorter. `decodeClaim` rejects a claim of the wrong length. -/
def elementOfBytes (bytes : Bytes) : E :=
  let limb := fun index ↦ K.ofLane (littleEndianLane bytes.reverse index)
  E.ofLimbs (limb 0) (limb 1) (limb 2)

/-- The bytes of a commitment: the root, then the value. -/
def Commitment.bytes (commitment : Commitment) : Bytes :=
  digestBytes commitment.root ++ elementBytes commitment.oodValue

/-- **The bytes of a claim**: the header `[version, n]` of one byte each, then the commitment, the
point and the value. -/
def claimBytes {n : Nat} (commitment : Commitment) (claim : PcsClaim n) : Bytes :=
  [version.toUInt8, n.toUInt8] ++ commitment.bytes ++
    claim.point.toList.flatMap elementBytes ++ elementBytes claim.value

/-- **The claim that `bytes` encode**: the valid size `n`, the commitment and the claim whose
`claimBytes` are `bytes`, if there are any. -/
def decodeClaim (bytes : Bytes) : Option ((n : Nat) × Commitment × PcsClaim n) := do
  let _ :: size :: rest := bytes | none
  let n := size.toNat
  let (root, rest) ← takeBytes 40 rest
  let element := fun k ↦ elementOfBytes ((rest.drop (24 * k)).take 24)
  let commitment : Commitment := ⟨digestOfBytes root, element 0⟩
  let claim : PcsClaim n := ⟨Vector.ofFn fun j ↦ element (j + 1), element (n + 1)⟩
  guard (ValidSize n ∧ claimBytes commitment claim = bytes)
  pure ⟨n, commitment, claim⟩

/-! ## The verifier -/

section Verify

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- **The out-of-domain point** of a root, over `π`. Its coordinate `b` is the element of the last
24 bytes of the Keccak-256 hash of `leanPCS-ood`, the version, `n`, the root and `b`. -/
def oodPointWith (n : Nat) (root : Digest320) : M (List E) :=
  (List.range n).mapM fun b ↦ do
    let digest ← keccak256With π ("leanPCS-ood".toUTF8.toList ++
      [version.toUInt8, n.toUInt8] ++ digestBytes root ++ [b.toUInt8])
    pure (elementOfBytes ((KeccakHash.digestBytes digest).drop (32 - 24)))

/-- **The sponge's seed of an opening**, over `π`, as the stock `spongeSeedWith`: `π` of the stock
seed input (`seedInput`) from the SHAKE256-320 hash of the claim's bytes, its first four words the
IV and its fifth the first word of the public input, the others zero. -/
def claimSeedWith {n : Nat} (commitment : Commitment) (claim : PcsClaim n) : M KeccakState := do
  let digest ← shake256_320With π (claimBytes commitment claim)
  π (seedInput #v[digest[0], digest[1], digest[2], digest[3]] #v[digest[4], 0, 0, 0])

/-- **What the verifier read of an accepted opening** of `claim` on `commitment`, over `π`
(`Read`), or none if the opening is rejected. It rejects a size with no levels, and otherwise runs
`verifyWhir` from `claimSeedWith`, the root of level `0` as commitment `0`, its leaves of `2^(ℓ_0)`
words. Every byte of the proof must be read. -/
def verifyReadWith {n : Nat} (commitment : Commitment) (claim : PcsClaim n) (proof : Proof) :
    M (Option Read) :=
  match ladder n with
  | some levels@(first :: _) => do
    let oodPoint ← oodPointWith π n commitment.root
    let seed ← claimSeedWith π commitment claim
    let program := verifyWhir levels n claim.point.toList claim.value oodPoint commitment.oodValue
    let roots := [(commitment.root, levelHeight n first.whir, lanes, lanes)]
    match ← run π program ⟨⟨seed, [], none⟩, proof, roots, {}⟩ with
    | some (_, s) => pure (if s.proof.isEmpty then some s.read else none)
    | none => pure none
  | _ => pure none

/-- **The verifier of an opening** of `claim` on `commitment`, over `π`: whether the opening is
accepted (`verifyReadWith`). -/
def verifyWith {n : Nat} (commitment : Commitment) (claim : PcsClaim n) (proof : Proof) :
    M Bool := do
  pure (← verifyReadWith π commitment claim proof).isSome

/-- **The verifier on bytes**, over `π`: it decodes the claim (`decodeClaim`) and verifies the
opening `proof` of it. -/
def verifyBytesWith (bytes proof : Bytes) : M Bool :=
  match decodeClaim bytes with
  | none => pure false
  | some ⟨_, commitment, claim⟩ => verifyWith π commitment claim proof

end Verify

/-! ## The statement of a list of claims

A statement is the `40` bytes that stand for an ordered list of claims, each given by its complete
bytes (`claimBytes`). Both hashes are Keccak-256. -/

/-- The most claims in a statement. -/
def maxClaimsPerStatement : Nat := 16

section Statement

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- **A `40`-byte hash with a tag** of at most `32` bytes, over `π`. With `tag32` the tag then zeros
to `32` bytes: the Keccak-256 hash of `tag32`, `x` and the byte `0`, then the first `8` bytes of
that of `tag32`, `x` and the byte `1`. -/
def h40With (tag x : Bytes) : M Bytes := do
  let tag32 := tag ++ List.replicate (32 - tag.length) 0
  let low ← keccak256With π (tag32 ++ x ++ [0])
  let high ← keccak256With π (tag32 ++ x ++ [1])
  pure (KeccakHash.digestBytes low ++ (KeccakHash.digestBytes high).take 8)

/-- **The statement of a list of claims**, over `π`: the hash, tagged `leanPCS-statement`, of the
`40`-byte hashes of the claims' bytes, tagged `leanPCS-claim`, in order and with duplicates. `none`
unless there are `1` to `maxClaimsPerStatement` claims. -/
def statementWith (claims : List Bytes) : M (Option Bytes) :=
  if 1 ≤ claims.length ∧ claims.length ≤ maxClaimsPerStatement then do
    let hashes ← claims.mapM (h40With π "leanPCS-claim".toUTF8.toList)
    some <$> h40With π "leanPCS-statement".toUTF8.toList hashes.flatten
  else pure none

end Statement

/-! ## Over Keccak-f[1600] -/

/-- **The verifier**: whether the opening `proof` of the claim that `bytes` encode is accepted
(`verifyBytesWith`). -/
def verify (bytes proof : Bytes) : Bool :=
  Id.run (verifyBytesWith (M := Id) keccakF1600 bytes proof)

/-- A statement: the `40` bytes that stand for an ordered list of claims. -/
abbrev Statement : Type := Vector UInt8 40

/-- **The statement of a list of claims**, each given by its bytes (`statementWith`), as its `40`
bytes. `none` unless there are `1` to `maxClaimsPerStatement` claims. -/
def statement (claims : List Bytes) : Option Statement :=
  (Id.run (statementWith (M := Id) keccakF1600 claims)).map fun bytes ↦
    Vector.ofFn fun i ↦ bytes.getD i.val 0

end LeanPcs

end

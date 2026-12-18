module

public import Spec.Schemes.LeanPcsVerifier
public import Spec.Prover.Run
public import Spec.Prover.Whir

/-!
# The honest prover of leanPCS

This file defines the honest commitment `commit` and the honest opening `prove` of leanPCS over
a permutation `π` in any monad, SHAKE256-320 the sponge over `π`. It uses the notation of
`Spec/Schemes/LeanPcsVerifier.lean`.

* **The coins.** The prover's randomness is an input: `commit` takes the seeds and the mask
  coefficients `σ` of level `0` (`LaneRandomness`), and `prove` takes, for each code switch, the
  pad `r_ood`, the seeds and the mask coefficients of the next level, and at the switch into the
  last level the mask lane `g` (`SwitchRandomness`). The honest prover draws each of them
  uniformly and independently.
* **The lanes.** Lane `u` is `[f_u | r_u | s_u | v_u]` in the weight order. Its mask `s_u` comes
  from `σ` (ZOOK Definition 6.1).
* **The opening.** `prove` runs the prover's program beside the verifier's program, with the same
  steps. The prover holds each weight as a whole table in the weight order. Its only search is the
  proof-of-work nonce search of each grind, bounded by `fuel`.
-/

@[expose] public section

namespace LeanPcs.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

/-! ## The coins -/

/-- **The seeds and the mask coefficients of a level** (ZOOK Definition 6.1): the `ω_i + 1` seed
cells of each lane, and the tuple `σ = (σ_0, ..., σ_(ℓ_i))` of vectors of `p_i` cells. -/
structure LaneRandomness (A : Type) where
  seeds : List (List A)
  sigma : List (List A)

/-- **The coins of the code switch** into the next level, all in `E` (ZOOK Construction 11.1 step
4): the pad `r_ood` of the next message, the seeds and the mask coefficients of the next level, and
the mask lane `g` of the base case, which has as many cells as a lane of the next level if that
level is the last, and is empty otherwise. -/
structure SwitchRandomness where
  pad : List E
  nextRandomness : LaneRandomness E
  baseCaseMask : List E

/-! ## The lanes -/

/-- **The mask of lane `u`**, for `u < 2^(ℓ_i)`: `s_u = σ_(ℓ_i) + Σ_t σ_t` over the `t < ℓ_i` for
which bits `t` to `ℓ_i - 1` of `u` are all one, the values on the cube of the mask polynomials of
ZOOK Definition 6.1. -/
def laneMask {A : Type} [Add A] (fold u : Nat) (sigma : List (List A)) : List A :=
  let maskIndices := (List.range fold).filter fun t ↦ u >>> t == 2 ^ (fold - t) - 1
  maskIndices.foldl (fun mask t ↦ List.zipWith (· + ·) mask (sigma.getD t [])) (sigma.getD fold [])

/-- **The weight of the mask of lane `u`**, `sl_U(u, m)` at the bits of `u` (`maskWeight`), on its
`p_i` mask cells, with `m` the first `p_i / 2` generators `1, y, y²`. -/
def laneMaskWeight (level : Level) (u : Nat) : List E :=
  maskWeight level.maskLen (sumE (selectorPoint u level.fold))

/-- **The lanes of a level from its message**, in the weight order. Entry `c 2^(ℓ_i) + u` of the
message belongs to lane `u`. At level `0` the message is the words. Lane `u` takes its main cells
from the entries with `c < 2^(d_i)` and its aux cells from those with the next `a_i` values of `c`,
with `seedMask u` between them. -/
def messageLanes {A : Type} [Zero A] (level : Level) (message : Array A)
    (seedMask : Nat → List A) : List (List A) :=
  (List.range (2 ^ level.fold)).map fun u ↦
    let entry := fun c ↦ message.getD (c * 2 ^ level.fold + u) 0
    (List.range (2 ^ level.mainVars)).map entry ++ seedMask u ++
      (List.range level.auxLen).map fun h ↦ entry (2 ^ level.mainVars + h)

/-- **The lanes of a level** in the weight order, from its message and the seed and the mask
(`laneMask`) of each lane. At level `0` the message is the words, and there are no aux cells. -/
def levelLanes {A : Type} [Zero A] [Add A] (level : Level) (message : Array A)
    (randomness : LaneRandomness A) : List (List A) :=
  messageLanes level message fun u ↦
    randomness.seeds.getD u [] ++ laneMask level.fold u randomness.sigma

/-! ## The codewords and the leaves -/

/-- **The codeword of a lane** of `level.laneLen` cells, `P_lane(x)` at each leaf
`x < 2^(d_i + ν_i)`: the encoding `Enc_C` of ZOOK Construction 11.1. -/
def encode (level : Level) (lane : List E) : Array E :=
  Array.ofFn (n := 2 ^ level.logDomain) fun x ↦
    novelEval (toCoefficientOrder level lane) (subspaceAtLeaf level x)

/-- **The oracle of level `0`**, the leaves from the lanes, which are in `K`: leaf `x` holds
`P_lane(x)` of each lane (`encode`), one word of `K` a lane, lane `0` first. -/
@[macro_inline] def encodeInitial (level : Level) (lanes : List (List K)) : Word :=
  leavesOf (lanes.map fun lane ↦ encode level (lane.map ofK))
where
  /-- Leaf `x`: limb `c_0` of each codeword at `x`. The other limbs are zero, as the lanes and the
  domain are in `K`. -/
  leavesOf (codes : List (Array E)) (x : Nat) : List K :=
    codes.map fun code ↦ (code.getD x 0).c0

/-- **The oracle of a later level**, the leaves from the lanes and the mask lane `g`, which is
empty before the last level: leaf `x` holds the limbs `c_0, c_1, c_2` of `P_lane(x)` of each lane
(`encode`), lane `0` first, then those of `P_g(x)`. The proof row omits these last three words,
which the verifier computes. -/
@[macro_inline] def encodeNext (level : Level) (lanes : List (List E)) (g : List E) : Word :=
  leavesOf ((lanes ++ if g = [] then [] else [g]).map (encode level))
where
  /-- Leaf `x`: the three limbs of each codeword at `x`, lane `0` first. -/
  leavesOf (codes : List (Array E)) (x : Nat) : List K :=
    codes.flatMap fun code ↦
      let value := code.getD x 0
      [value.c0, value.c1, value.c2]

/-! ## The weight tables -/

/-- The sum of `vectors`, each times its entry of `coefficients`, on the first `length` cells. The
caller gives one coefficient for each vector and at least `length` cells in each vector. -/
def linearCombination (coefficients : List E) (vectors : List (List E)) (length : Nat) : List E :=
  (coefficients.zip vectors).foldl (fun sum (c, w) ↦ List.zipWith (· + ·) sum (w.map (c * ·)))
    (List.replicate length 0)

/-- **A lane in the weight order**: the inverse of `toCoefficientOrder` on a lane of
`level.laneLen` cells, `[r | s | f | v]` as `[f | r | s | v]`. -/
def toWeightOrder {A : Type} (level : Level) (coefficients : List A) : List A :=
  (coefficients.drop level.seedMaskLen).take (2 ^ level.mainVars) ++
    coefficients.take level.seedMaskLen ++
    coefficients.drop (level.seedMaskLen + 2 ^ level.mainVars)

/-- **The lane weights of a level** from `weight`, the weight of its message (`messageLanes`), zero
on the seed and mask cells. -/
def laneWeights (level : Level) (weight : List E) : List (List E) :=
  messageLanes level weight.toArray fun _ ↦ List.replicate level.seedMaskLen 0

/-- **The claim weights of level `0` at its `ε`**: the initial claims `(point, value)` batched with
the powers `1, ε, ε², ...`, each with the weight `eq(point, t)` on word `t`, cut into the lanes.
The seed and mask cells weigh zero. -/
def initialWeights (level : Level) (epsilon : E) (claims : List (List E × E)) : List (List E) :=
  laneWeights level (linearCombination (powers epsilon claims.length)
    (claims.map (eqKernel ·.1)) (2 ^ (level.fold + level.mainVars)))

/-- **The weight of the next message** after the code switch of a level, ZOOK Construction 11.1
step 4. The message is `F`, then the pad `r_ood`. Cell `c` of `F` weighs
`W'[c] + λ eq(oodPoint, c) + Σ_q λ^(q+2) X_j(K(x_q))`, with `j` the index of cell `c` in the
coefficient order (`toWeightOrder`), and the pad weighs `λ β`. -/
def messageWeight (level : Level) (weight oodPoint betas : List E) (lam : E)
    (queries : List Nat) : List E :=
  let withOod := List.zipWith (fun w ood ↦ w + lam * ood) weight
    ((eqKernel oodPoint).take level.laneLen)
  let withQueries := (List.zip (powersFrom (lam * lam) lam queries.length) queries).foldl
    (fun total (queryWeight, x) ↦
      let basis := toWeightOrder level (novelBasis (subspaceAtLeaf level x) level.laneLen)
      List.zipWith (fun w b ↦ w + queryWeight * ofK b) total basis) withOod
  withQueries ++ betas.map (lam * ·)

/-- **The lanes interleaved** into one table: for `2^(ℓ_i)` lanes of equal length, cell `c` of
lane `u` is at `c 2^(ℓ_i) + u`, so that a sumcheck round folds the lowest lane bit first
(`foldRoundsA`). -/
def interleave (lanes : List (List E)) : Array E :=
  let lanes := lanes.toArray.map List.toArray
  ((List.range (lanes.getD 0 #[]).size).flatMap fun c ↦ (lanes.map (·.getD c 0)).toList).toArray

/-! ## The steps of a level -/

/-- **The prover's state before the rounds of a level**: its lanes with their claim weights. -/
structure WhirState where
  lanes : List (List E)
  /-- The claim weight `W_u` on lane `u`. -/
  weights : List (List E)
  /-- The mask lane `g` of the base case, empty before the last level. -/
  baseCaseMask : List E

/-- **The prover's state after the rounds of a level**: the folded lane `F` and its weight `W'`. -/
structure Folded where
  lane : Array E
  weight : Array E
  /-- The mask lane `g` of the base case, empty before the last level. -/
  baseCaseMask : List E

/-- **The mask sum** `μ̃ = Σ_u ⟨sl_U(u, m), s_u⟩` of a level on its lanes, `s_u` the mask cells of
lane `u`. -/
def maskSum (level : Level) (lanes : List (List E)) : E :=
  let maskStart := 2 ^ level.mainVars + level.seedLen
  let mask := fun lane : List E ↦ (lane.drop maskStart).take level.maskLen
  sumE (lanes.zipIdx.map fun (lane, u) ↦ dot (laneMaskWeight level u) (mask lane))

/-- `k` rounds of the sumcheck on the product of the weight `w` and the lanes `p`, as the stock
`foldRoundsA`, with a grind of `bits` bits before the challenge of each round; the tables left. -/
def groundFoldRounds (bits : Nat) : Nat → Array E → Array E → Script (Array E × Array E)
  | 0, w, p => return (w, p)
  | k + 1, w, p => do
    Script.sendList (wire none (prodRound (w, p)))
    Script.grindBits bits
    let alpha ← Script.sampleE
    let (w, p) := prodFold (w, p) alpha
    groundFoldRounds bits k w p

/-- **Step 3 of ZOOK Construction 11.1** at a level, at the batching challenge `ε` of steps 1
and 2, on the lanes of `state` with the claim weights `W_u` on lane `u`: `ℓ_i` sumcheck rounds on
`Σ_u ⟨ε W_u + sl_U(u, m), lane_u⟩`, with `sl_U(u, m)` zero outside the mask cells, lowest lane bit
first, each round as leanVM's prover sends it, then a grind (`groundFoldRounds`). It returns the
folded lane `F` and the folded weight `W'`. -/
def sumcheckRounds (level : Level) (epsilon : E) (state : WhirState) : Script Folded := do
  let maskStart := 2 ^ level.mainVars + level.seedLen
  let weights := state.weights.zipIdx.map fun (weight, u) ↦
    let paddedMaskWeight := List.replicate maskStart 0 ++ laneMaskWeight level u ++
      List.replicate level.auxLen 0
    List.zipWith (fun claimWeight maskEntry ↦ epsilon * claimWeight + maskEntry) weight
      paddedMaskWeight
  -- `groundFoldRounds` returns the folded weight first.
  let (weight, lane) ← groundFoldRounds level.foldGrindingBits level.fold (interleave weights)
    (interleave state.lanes)
  return { lane, weight, baseCaseMask := state.baseCaseMask }

/-- **Step 4 of ZOOK Construction 11.1**, the code switch from `level` to `next` at the folded lane
`F` and its weight `W'`. The prover commits the lanes of the next level (`levelLanes`), and the mask
lane `g` if it is the last. It receives `oodPoint` and `β`, sends
`Σ_c eq(oodPoint, c) F[c] + ⟨β, r_ood⟩` over the cells `c` of `F`, grinds, receives the queries
and `λ`, and opens the queried leaves. It returns the state of `next` before its rounds, the
weight of the next message (`messageWeight`) cut into the lanes (`laneWeights`). -/
def codeSwitch (level next : Level) (folded : Folded) (randomness : SwitchRandomness) :
    Script WhirState := do
  let ⟨foldedLane, weight, _⟩ := folded
  let message := foldedLane.toList ++ randomness.pad
  let lanes := levelLanes next message.toArray randomness.nextRandomness
  Script.commitS (encodeNext next lanes randomness.baseCaseMask)
  let oodPoint ← Script.sampleN level.logLaneLen
  let betas ← Script.sampleN level.padLen
  Script.sendE (dot (eqKernel oodPoint) foldedLane.toList + dot betas randomness.pad)
  Script.grindBits Whir.queryGrindingBits
  let queries ← Script.follow (sampleQueries level.logDomain level.queries)
  let lam ← Script.sampleE
  let _ ← Script.queryS
  let weights := laneWeights next (messageWeight level weight.toList oodPoint betas lam queries)
  return { lanes, weights, baseCaseMask := randomness.baseCaseMask }

/-- **Step 5 of ZOOK Construction 11.1**, the base case at the last level, at the folded lane `F`,
its weight `W'` and the mask lane `g`. The prover sends `μ* = ⟨W', g⟩`, grinds, receives `γ*`, sends
`answer = g + γ* F`, grinds, receives the queries, runs the sumcheck of `⟨W', answer⟩` on the
`2^(d_i)` main cells, and opens the queried leaves. -/
def baseCase (level : Level) (folded : Folded) : Script Unit := do
  let ⟨foldedLane, weight, g⟩ := folded
  let main := 2 ^ level.mainVars
  let muStar := dot weight.toList g
  Script.sendE muStar
  Script.grindBits level.foldGrindingBits
  let gammaStar ← Script.sampleE
  let answer := List.zipWith (fun maskCell cell ↦ maskCell + gammaStar * cell) g foldedLane.toList
  Script.sendList answer
  Script.grindBits Whir.queryGrindingBits
  let _ ← Script.follow (sampleQueries level.logDomain level.queries)
  let _ ← foldRoundsA level.mainVars (weight.extract 0 main) (answer.take main).toArray
  discard Script.queryS

/-- **The first of `levels` from step 3 and every level after it**, at the `ε` of the first of
`levels` and from its state before the rounds, with the coins of the code switches
(`SwitchRandomness`). An empty ladder or a missing `SwitchRandomness` ends the program. -/
def whirLevels :
    (levels : List Level) → (epsilon : E) → WhirState → List SwitchRandomness → Script Unit
  | [level], epsilon, state, _ => do
    let folded ← sumcheckRounds level epsilon state
    baseCase level folded
  | level :: rest@(next :: _), epsilon, state, randomness :: coins => do
    let folded ← sumcheckRounds level epsilon state
    let state ← codeSwitch level next folded randomness
    -- Steps 1 and 2 of the next level.
    Script.sendE (maskSum next state.lanes)
    let epsilon ← Script.sampleE
    whirLevels rest epsilon state coins
  | _, _, _, _ => pure ()

/-- **The prover's program of the WHIR opening** on `levels` of the initial claims `(point, value)`,
with the lanes of level `0` and the coins of the code switches: the initial claims batched by the
powers of `ε` of level `0`, each with the weight `eq(point, ·)` on the words. -/
def proveWhir (levels : List Level) (lanes : List (List K)) (claims : List (List E × E))
    (coins : List SwitchRandomness) : Script Unit := do
  let first :: _ := levels | pure ()
  let lanes := lanes.map (·.map ofK)
  -- Steps 1 and 2 of level `0`. Its `ε` batches the initial claims before step 3.
  Script.sendE (maskSum first lanes)
  let epsilon ← Script.sampleE
  whirLevels levels epsilon
    { lanes, weights := initialWeights first epsilon claims, baseCaseMask := [] } coins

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
first `row` words of the leaf at each distinct position, ascending; then, a level at a time from
the leaves up, the sibling of each node the paths climb through that no other path gives. -/
def Tree.openingBytes (t : Tree) (row : Nat) (positions : List Nat) : Bytes :=
  let distinct := positions.eraseDups.mergeSort (· ≤ ·)
  let rows := distinct.map fun q ↦ ((t.word (q % 2 ^ t.height)).take row).flatMap K.toBytes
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
`LeanVM.Prover.runFrom`, for the language with completed leaves (`PcsProgram`): the same moves. A
`commit` builds the tree of SHAKE256-320 and sends its root as its two scalars (`rootScalars`). A
`query` gives the prover's program the whole leaves of the tree. The proof carries the first `row`
words of each distinct queried leaf and the sibling digests that the other paths do not give, and
the verifier completes each row before it hashes it (`openWith`). It is none if a grind finds no
nonce below `fuel`. -/
def runFrom (fuel : Nat) {A B : Type} :
    PcsProgram A → Option (Script B) → Sponge → List (Tree × Nat) → M (Option Bytes)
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
  | .commit ht row k, S, sp, cs => do
    let tree ← buildTreeM π ht (Script.wordOf S)
    let (low, high) := rootScalars tree.root
    let sp0 ← absorb π sp low dsObserve
    let sp1 ← absorb π sp0 high dsObserve
    let rest ← runFrom fuel k (Script.afterCommit S) sp1 (cs ++ [(tree, row)])
    pure (rest.map (low.toBytes ++ high.toBytes ++ ·))
  | .query i ps _ k, S, sp, cs => match cs[i]? with
    | none => pure (some [])
    | some (tree, row) => do
      let rows := ps.map fun x ↦ tree.word (x % 2 ^ tree.height)
      let rest ← runFrom fuel (k rows) (Script.afterQuery rows S) sp cs
      pure (rest.map (· ++ tree.openingBytes row ps))

/-! ## `commit` and `prove` -/

/-- **The honest prover's state** from `commit` to `prove` on `2^n` words. -/
structure Committed (shape : Shape) where
  words : Vector K (2 ^ shape.n)
  randomness : LaneRandomness K
  commitment : Commitment
  tree : Tree

/-- **The claim at `point`** on the committed words: the value of their multilinear extension. -/
def Committed.claimAt {shape : Shape} (committed : Committed shape) (point : Vector E shape.n) :
    PcsClaim shape.n :=
  ⟨point, multilinearEval (committed.words.toList.map ofK) point.toList⟩

/-- **The honest commitment** over `π` to the words with the coins `randomness`, of the lengths of
level `0`. It builds the tree of the oracle of level `0` (`encodeInitial`), and the commitment is
its root with the values of the words' multilinear extension `f` at the two points that `n` and the
root fix (`oodPointsWith`). It is none if the shape has no levels. -/
def commit (shape : Shape) (words : Vector K (2 ^ shape.n)) (randomness : LaneRandomness K) :
    M (Option (Committed shape)) := do
  let some (first :: _) := ladder shape.n shape.logInvRate | pure none
  let lanes := levelLanes first words.toArray randomness
  let tree ← buildTreeM π first.logDomain (encodeInitial first lanes)
  let oodPoints ← oodPointsWith π shape tree.root
  let wordTable := words.toList.map ofK
  let oodValues := (multilinearEval wordTable oodPoints.1, multilinearEval wordTable oodPoints.2)
  return some ⟨words, randomness, ⟨tree.root, oodValues⟩, tree⟩

/-- **The honest opening** over `π` of the claim at `point` (`Committed.claimAt`), with the coins
of the code switches and at most `fuel` nonce candidates per grind. It runs the prover's program
(`proveWhir`) beside the verifier's program (`verifyWhir`) on the three claims (`initialClaims`),
from `claimSeedWith`, the tree of level `0` as commitment `0`. It is none if the shape has no
levels, if a grind finds no nonce below `fuel`, if a run of `verifyWhir` on the proof rejects, or
if every pad weight `β` that this run samples at one code switch is zero. -/
def prove {shape : Shape} (committed : Committed shape) (point : Vector E shape.n)
    (coins : List SwitchRandomness) (fuel : Nat) : M (Option Proof) := do
  let some levels@(first :: _) := ladder shape.n shape.logInvRate | pure none
  let claim := committed.claimAt point
  let oodPoints ← oodPointsWith π shape committed.commitment.root
  let seed ← claimSeedWith π shape committed.commitment claim
  let claims := initialClaims committed.commitment claim oodPoints
  let verifier := verifyWhir levels claims
  let lanes := levelLanes first committed.words.toArray committed.randomness
  let prover := proveWhir levels lanes claims coins
  let trees := [(committed.tree, shape.lanes)]
  let some proof ← LeanPcs.Prover.runFrom π fuel verifier (some prover) ⟨seed, [], none⟩ trees
    | pure none
  let roots := [(committed.commitment.root, first.logDomain, shape.lanes)]
  let some (betas, _) ← LeanPcs.run π verifier ⟨⟨seed, [], none⟩, proof, roots⟩ | pure none
  pure (if betas.all (·.any (· ≠ 0)) then some proof else none)

end Run

end LeanPcs.Prover

end

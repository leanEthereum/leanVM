module

public import Statement.LeanPcsVerifier
public import Statement.Prover.Run
public import Statement.Prover.Whir
public import Statement.Probability

/-!
# The honest prover of leanPCS

This file defines the honest commitment `commit` and the honest opening `prove` of leanPCS over
a permutation `π` in any monad, Keccak-256 the sponge over `π`. It uses the notation of
`Statement/LeanPcsVerifier.lean`. The completeness and zero-knowledge experiments give the
permutation and the prover's coins (`sampleCommitRandomness`, `sampleProveRandomness`).

* **The coins.** The prover draws each word of `K` uniformly, and an element of `E` as three
  words, lowest limb first. `commit` draws the seeds and the mask coefficients `σ` of level `0`.
  Each code switch draws the pad `r_ood`, then the seeds and the mask coefficients of the next
  level, and the switch into the last level also draws the mask lane `g`.
* **The lanes.** Lane `u` is `[f_u | r_u | s_u | v_u]` in the weight order. Its mask `s_u` comes
  from `σ` (ZOOK Definition 6.1).
* **The opening.** `prove` runs the prover's program beside the verifier's program, with the same
  steps. The prover holds each weight as a whole table in the weight order. Its only search is the
  proof-of-work nonce search, bounded by `fuel`.
-/

@[expose] public section

namespace LeanPcs.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

/-! ## The coins -/

/-- A uniform word of `K`, from one coin with `2^64` answers. -/
def uniformWord : Rpm.Coins K := (fun i ↦ K.ofBits i.val) <$> Rpm.coin (2 ^ 64 - 1)

/-- `count` draws, in order. -/
def draws {A : Type} (count : Nat) (draw : Rpm.Coins A) : Rpm.Coins (List A) :=
  (List.replicate count draw).mapM id

/-- A uniform element `c_0 + c_1 y + c_2 y²` of `E`, its three words drawn in order. -/
def uniformElement : Rpm.Coins E := do
  let c0 ← uniformWord
  let c1 ← uniformWord
  let c2 ← uniformWord
  return E.ofLimbs c0 c1 c2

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

/-- **The sampling order of the seeds and the mask coefficients** of a level: for each seed index
from `0` to `ω_i`, one cell for each lane in increasing lane order, then `σ_0, ..., σ_(ℓ_i)`. The
result groups the seed cells by lane. -/
def sampleLaneRandomness {A : Type} (level : Level) (draw : Rpm.Coins A) :
    Rpm.Coins (LaneRandomness A) := do
  let cells ← draws level.seedLen (draws (2 ^ level.fold) draw)
  let sigma ← draws (level.fold + 1) (draws level.maskLen draw)
  let seeds := (List.range (2 ^ level.fold)).map fun u ↦ cells.filterMap (·[u]?)
  return ⟨seeds, sigma⟩

/-- **The coins of `commit`**, all in `K`: the seeds and the mask coefficients of level `0`. With no
first level the two lists are empty. -/
def sampleCommitRandomness (shape : Shape) : Rpm.Coins (LaneRandomness K) :=
  match ladder shape.n shape.logInvRate with
  | some (first :: _) => sampleLaneRandomness first uniformWord
  | _ => pure ⟨[], []⟩

/-- **The coins of `prove`**: those of each code switch in order, as `SwitchRandomness` lists
them: the `level.padLen` elements of the pad, the seeds and the mask coefficients of the next
level, and the `next.laneLen` elements of `g` if the next level is the last. With no code switch
the result is empty. -/
def sampleProveRandomness (shape : Shape) : Rpm.Coins (List SwitchRandomness) :=
  let levels := (ladder shape.n shape.logInvRate).getD []
  (levels.zip levels.tail).zipIdx.mapM fun ((level, next), i) ↦ do
    let pad ← draws level.padLen uniformElement
    let nextRandomness ← sampleLaneRandomness next uniformElement
    let baseCaseMask ← if i + 2 = levels.length then draws next.laneLen uniformElement
      else pure []
    return ⟨pad, nextRandomness, baseCaseMask⟩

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

/-- **The lanes of a level from its message**, in the weight order: lane `u` takes its main cells
from the message rows `0` to `2^(d_i) - 1` and its aux cells from the next `a_i` rows
(`Level.messageIndex`), with `seedAndMask u` between them. -/
def messageLanes {A : Type} [Zero A] (level : Level) (message : Array A)
    (seedAndMask : Nat → List A) : List (List A) :=
  (List.range (2 ^ level.fold)).map fun u ↦
    let entry := fun row ↦ message.getD (level.messageIndex u row) 0
    (List.range (2 ^ level.mainVars)).map entry ++ seedAndMask u ++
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
@[macro_inline] def encodeFirst (level : Level) (lanes : List (List K)) : Word :=
  leavesOf (lanes.map fun lane ↦ encode level (lane.map ofK))
where
  /-- Leaf `x`: limb `c_0` of each codeword at `x`. The other limbs are zero, as the lanes and the
  domain are in `K`. -/
  leavesOf (codes : List (Array E)) (x : Nat) : List K :=
    codes.map fun code ↦ (code.getD x 0).c0

/-- **The oracle of a later level**, the leaves from the lanes and the mask lane `g`, which is
empty before the last level: leaf `x` holds the limbs `c_0, c_1, c_2` of `P_lane(x)` of each lane
in order (`encode`), then those of `P_g(x)`. The proof row omits these last three words, which the
verifier computes. -/
@[macro_inline] def encodeNext (level : Level) (lanes : List (List E)) (g : List E) : Word :=
  leavesOf ((lanes ++ if g = [] then [] else [g]).map (encode level))
where
  /-- Leaf `x`: the three limbs of each codeword at `x`, in lane order. -/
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

/-- **The lane weights of a level** from the weight of its message (`messageLanes`), zero on the
seed and mask cells. -/
def laneWeights (level : Level) (message : List E) : List (List E) :=
  messageLanes level message.toArray fun _ ↦ List.replicate level.seedMaskLen 0

/-- **The claim weights before the folds of level `0`**, at its batching challenge `ε`: the
claims `(point, value)` batched by the powers `1, ε, ε², ...` of `ε`, each with the weight
`eq(point, t)` on word `t`, cut into the lanes. The seed and mask cells weigh zero. -/
def inputWeights (level : Level) (claims : List (List E × E)) (epsilon : E) : List (List E) :=
  laneWeights level (linearCombination (powers epsilon claims.length)
    (claims.map (eqKernel ·.1)) (2 ^ (level.fold + level.mainVars)))

/-- **The weight of the next message** after the code switch of a level, ZOOK Construction 11.1
step 4. The message is `F`, then the pad `r_ood`. Cell `e` of `F` weighs
`W'[e] + λ eq(oodPoint, e) + Σ_q λ^(q+2) X_j(K(x_q))`, with `j` the index of cell `e` in the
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

/-- **The cells of one index of all lanes side by side**: for `2^(ℓ_i)` lanes of equal length,
cell `e` of lane `u` is at `e 2^(ℓ_i) + u`, so that a sumcheck round folds the lowest lane bit
first (`foldRoundsA`). -/
def cellMajor (lanes : List (List E)) : Array E :=
  let lanes := lanes.toArray.map List.toArray
  ((List.range (lanes.getD 0 #[]).size).flatMap fun e ↦ (lanes.map (·.getD e 0)).toList).toArray

/-! ## The steps of a level -/

/-- **Steps 1 to 3 of ZOOK Construction 11.1** at a level, on its lanes with the claim weights
`weightsOf ε`, `W_u` on lane `u`. The prover sends the mask sum `μ̃ = Σ_u ⟨sl_U(u, m), s_u⟩`,
receives `ε`, then runs `ℓ_i` sumcheck rounds on `Σ_u ⟨ε W_u + sl_U(u, m), lane_u⟩`, with
`sl_U(u, m)` zero outside the mask cells, lowest lane bit first, each round as leanVM's prover
sends it (`foldRoundsA`). It returns the folded weight `W'` and the folded lane `F`. -/
def sumcheckRounds (level : Level) (lanes : List (List E)) (weightsOf : E → List (List E)) :
    Script (Array E × Array E) := do
  let maskStart := 2 ^ level.mainVars + level.seedLen
  let mask := fun lane : List E ↦ (lane.drop maskStart).take level.maskLen
  Script.sendE (sumE (lanes.zipIdx.map fun (lane, u) ↦ dot (laneMaskWeight level u) (mask lane)))
  let epsilon ← Script.sampleE
  let weights := (weightsOf epsilon).zipIdx.map fun (weight, u) ↦
    let paddedMaskWeight := List.replicate maskStart 0 ++ laneMaskWeight level u ++
      List.replicate level.auxLen 0
    List.zipWith (fun claimWeight maskEntry ↦ epsilon * claimWeight + maskEntry) weight
      paddedMaskWeight
  foldRoundsA level.fold (cellMajor weights) (cellMajor lanes)

/-- **Step 4 of ZOOK Construction 11.1**, the code switch from `level` to `next`, after the rounds
gave the weight `W'` and the folded lane `F`. The prover commits the lanes of the next level
(`levelLanes`), and `g` if it is the last. It receives `oodPoint` and `β`, sends
`Σ_e eq(oodPoint, e) F[e] + ⟨β, r_ood⟩` over the cells `e` of `F`, grinds, receives the queries
and `λ`, and opens the queried leaves. It returns the next lanes and their weights
(`messageWeight`, `laneWeights`). -/
def codeSwitch (level next : Level) (folded : Array E × Array E) (randomness : SwitchRandomness) :
    Script (List (List E) × List (List E)) := do
  let (weight, foldedLane) := folded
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
  return (lanes, laneWeights next (messageWeight level weight.toList oodPoint betas lam queries))

/-- **Step 5 of ZOOK Construction 11.1**, the base case at the last level, with the weight `W'`,
the folded lane `F` and the mask lane `g`. The prover sends `μ* = ⟨W', g⟩`, receives `γ*`, sends
`answer = g + γ* F`, grinds, receives the queries, runs the sumcheck of `⟨W', answer⟩` on the
`2^(d_i)` main cells, and opens the queried leaves. -/
def baseCase (level : Level) (folded : Array E × Array E) (g : List E) : Script Unit := do
  let (weight, foldedLane) := folded
  let main := 2 ^ level.mainVars
  let muStar := dot weight.toList g
  Script.sendE muStar
  let gammaStar ← Script.sampleE
  let answer := List.zipWith (fun maskCell cell ↦ maskCell + gammaStar * cell) g foldedLane.toList
  Script.sendList answer
  Script.grindBits Whir.queryGrindingBits
  let _ ← Script.follow (sampleQueries level.logDomain level.queries)
  let _ ← foldRoundsA level.mainVars (weight.extract 0 main) (answer.take main).toArray
  discard Script.queryS

/-- **A level and every level after it**, on the lanes of the first with the claim weights
`weightsOf ε`: the rounds, then the code switch with its coins (`SwitchRandomness`) and the next
level, or the base case with the mask lane `g` at the last level. An empty ladder or a missing
`SwitchRandomness` ends the program. -/
def whirLevels :
    List Level → List SwitchRandomness → List (List E) → List E → (E → List (List E)) →
      Script Unit
  | [], _, _, _, _ => pure ()
  | [level], _, lanes, g, weightsOf => do
    let folded ← sumcheckRounds level lanes weightsOf
    baseCase level folded g
  | level :: rest@(next :: _), randomness :: coins, lanes, _, weightsOf => do
    let folded ← sumcheckRounds level lanes weightsOf
    let (nextLanes, weights) ← codeSwitch level next folded randomness
    whirLevels rest coins nextLanes randomness.baseCaseMask fun _ ↦ weights
  | _ :: _ :: _, [], _, _, _ => pure ()

/-- **The prover's program of the WHIR opening** on the lanes of level `0`: the levels
(`whirLevels`) with the coins of the code switches, the first level batching the claims as the
verifier does once it has `ε` (`inputWeights`). -/
def proveWhir (levels : List Level) (lanes : List (List K)) (claims : List (List E × E))
    (coins : List SwitchRandomness) : Script Unit :=
  match levels with
  | [] => pure ()
  | first :: _ => whirLevels levels coins (lanes.map (·.map ofK)) [] (inputWeights first claims)

/-! ## The run -/

section Run

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- **The prover's program `S` against the verifier's program `P`**, as the stock
`LeanVM.Prover.runFrom`, for the language with completed leaves (`PcsProgram`): the same moves. A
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
  | .commit ht _ row k, S, sp, cs => do
    let tree ← buildTreeM π ht (Script.wordOf S)
    let sp0 ← absorb π sp (digestHalves tree.root).1 dsObserve
    let sp1 ← absorb π sp0 (digestHalves tree.root).2 dsObserve
    let rest ← runFrom fuel k (Script.afterCommit S) sp1 (cs ++ [(tree, row)])
    pure (rest.map (digestBytes tree.root ++ ·))
  | .query i ps _ k, S, sp, cs => match cs[i]? with
    | none => pure (some [])
    | some (tree, row) => do
      let rows := ps.map fun x ↦ tree.word (x % 2 ^ tree.height)
      let rest ← runFrom fuel (k rows) (Script.afterQuery rows S) sp cs
      let rowTree := { tree with word := fun x ↦ (tree.word x).take row }
      pure (rest.map (· ++ rowTree.openingBytes row ps))

end Run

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

section Prove

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- **The honest commitment** over `π` to the words with the coins `randomness`, which
`sampleCommitRandomness` draws with the lengths of the first level. It builds the tree of the
oracle of level `0` (`encodeFirst`), and the commitment is its root with the values of the words'
multilinear extension `f` at the two points that `n` and the root fix (`oodPointsWith`). It is none
if the shape has no levels. -/
def commit (shape : Shape) (words : Vector K (2 ^ shape.n)) (randomness : LaneRandomness K) :
    M (Option (Committed shape)) :=
  match ladder shape.n shape.logInvRate with
  | some (first :: _) => do
    let lanes := levelLanes first words.toArray randomness
    let tree ← buildTreeM π first.logDomain (encodeFirst first lanes)
    let oodPoints ← oodPointsWith π shape tree.root
    let wordTable := words.toList.map ofK
    let oodValues := (multilinearEval wordTable oodPoints.1, multilinearEval wordTable oodPoints.2)
    return some ⟨words, randomness, ⟨tree.root, oodValues⟩, tree⟩
  | _ => pure none

/-- **The honest opening** over `π` of the claim at `point` (`Committed.claimAt`), with the coins
of the code switches and at most `fuel` nonce candidates per grind. It runs the prover's program
(`proveWhir`) beside the verifier's program (`verifyWhir`) on the three claims (`inputClaims`),
from `claimSeedWith`, the tree of level `0` as commitment `0`. It is none if the shape has no
levels, if a grind finds no nonce below `fuel`, if a run of `verifyWhir` on the proof rejects, or
if every pad weight `β` that this run samples at one code switch is zero. -/
def prove {shape : Shape} (committed : Committed shape) (point : Vector E shape.n)
    (coins : List SwitchRandomness) (fuel : Nat) : M (Option Proof) :=
  match ladder shape.n shape.logInvRate with
  | some levels@(first :: _) => do
    let claim := committed.claimAt point
    let oodPoints ← oodPointsWith π shape committed.commitment.root
    let seed ← claimSeedWith π shape committed.commitment claim
    let claims := inputClaims committed.commitment claim oodPoints
    let verifier := verifyWhir levels claims
    let lanes := levelLanes first committed.words.toArray committed.randomness
    let prover := proveWhir levels lanes claims coins
    let trees := [(committed.tree, shape.lanes)]
    match ← LeanPcs.Prover.runFrom π fuel verifier (some prover) ⟨seed, [], none⟩ trees with
    | none => pure none
    | some proof =>
      let roots := [(committed.commitment.root, first.logDomain, shape.lanes, shape.lanes)]
      match ← LeanPcs.run π verifier ⟨⟨seed, [], none⟩, proof, roots, {}⟩ with
      | some (betas, _) => pure (if betas.all (·.any (· ≠ 0)) then some proof else none)
      | none => pure none
  | _ => pure none

end Prove

end LeanPcs.Prover

end

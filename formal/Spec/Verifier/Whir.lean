module

public import Spec.Verifier.Bus

/-!
# The WHIR opening

The WHIR opening of Annex C (`fig:protocol`), with plain multilinear folds: each of a level's fold
rounds is a degree-two sumcheck round over the weight times the oracle, its challenge `α` folding
the next lane variable of both, lanes `2m` and `2m + 1` becoming `(1 + α)·v_2m + α·v_(2m+1)`, so
the `α`s are the weight's point. A non-final level then commits the whole folded polynomial, and
glues its out-of-domain claim and its queries, each opened row folded as the lanes were. The final
level sends the folded polynomial, checks the queries against it, and closes with a sumcheck over
it.

**Commitments.** A root is read and opened a level later. The language's
`commit height width` fixes the matrix shape when the root is read, so the shape is computed
from the ladder (`LeanVM.Parameters.Whir.ladder`) there, level `i` folding `ℓ_i` variables at rate
exponent `ν_i`:

* the stack's root (commitment `0`, read before the bus phase, `commitStack`) is opened at level
  `0`: `2^(μ − ℓ_0 + ν_0)` leaves of `lanes` words, `μ` the stack's variables, a word for each of
  the first `lanes` of the `2^ℓ_0` lanes, lane `0` first, the other lanes being zero;
* the root read at level `i` (commitment `i + 1`) is opened at level `i + 1`:
  `2^(μ_i − ℓ_(i+1) + ν_(i+1))` leaves of `3 · 2^ℓ_(i+1)` words, `μ_i` the variables left after
  level `i`'s folds.

Level `i` therefore opens commitment `i` (`VerifierProgram.queryOpenings i`). The rows come back as
raw words; the program appends level `0`'s zero lanes and regroups deeper rows into `E`
(`lanesOf`).

Every glued claim is evaluated at the terminal point from its `foldStart` on, the `α`s from there
and then the tail's, of length `μ` of its level, the dimension `inducedWeight` takes. An empty
ladder, which `ladder` never returns, fails (`VerifierProgram.fail`). `novelBasis` has a basis
element for every coefficient: on the final level `2^μ` coefficients against `2^(μ+1)` elements.
-/

@[expose] public section

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters
open LeanVM.Semantics
open LeanVM.Protocol.Compile

/-- The loop of `sampleQueries`: each sample yields up to `192 / depth` positions of `depth`
bits, low bits first, from the 192-bit integer of its three limbs. -/
def sampleQueriesAux (depth : Nat) : Nat → Nat → VerifierProgram (List Nat)
  | 0, _ => return []
  | fuel + 1, remaining =>
    if remaining = 0 then return []
    else do
      let bits := eToNat (← VerifierProgram.sampleChallenge)
      let n := min (192 / depth) remaining
      let chunk := (List.range n).map fun c ↦ (bits >>> (c * depth)) % 2 ^ depth
      let rest ← sampleQueriesAux depth fuel (remaining - n)
      return chunk ++ rest

/-- `count` query positions in a block of `2^depth` rows. `count` rounds of fuel suffice: each
yields `min(192 / depth, remaining) ≥ 1` positions, as `depth ≤ 64`. -/
def sampleQueries (depth count : Nat) : VerifierProgram (List Nat) :=
  sampleQueriesAux depth count count

/-- A deeper level's leaf words regrouped into the `E` values they encode, three per lane. Trailing
words short of a lane, which the leaf width rules out, are dropped. -/
def extRow : List K → List E
  | c0 :: c1 :: c2 :: rest => E.ofLimbs c0 c1 c2 :: extRow rest
  | _ => []

/-- The loop of `subspaceRoots`: square-and-shift the layer by the last root, then pop the next
root. -/
def subspaceRootsAux : Nat → K → List K → List K
  | 0, _, _ => []
  | n + 1, last, layer =>
    match layer.map fun value ↦ value * value + last * value with
    | [] => []
    | root :: rest => root :: subspaceRootsAux n root rest

/-- `1`, then the `logN` subspace polynomials' normalizers, the subspaces spanned by powers of
`x`, so in `K`. -/
def subspaceRoots (logN : Nat) : List K :=
  1 :: subspaceRootsAux logN 1 ((List.range logN).map fun i ↦ K.ofBits (2 ^ (i + 1)))

/-- The loop of `subspaceAt`: `What_i(x)` from `W_i(x)`, then `W_(i+1) = W_i^2 + W_i(β_i)·W_i`. -/
def subspaceAtAux : List (K × K) → K → List K
  | [], _ => []
  | (root, inverse) :: rest, basis =>
    basis * inverse :: subspaceAtAux rest (basis * basis + root * basis)

/-- The normalized subspace polynomials `What_i(x) = W_i(x) / W_i(β_i)` for `i ≤ mu` (`⁻¹` maps
zero to zero). -/
def subspaceAt (mu : Nat) (x : K) : List K :=
  subspaceAtAux ((subspaceRoots mu).map fun root ↦ (root, root⁻¹)) x

/-- `X_c(x) = Π_{c_i = 1} What_i(x)` for every `c < count`, doubling the basis by each `What_i`
until it has `count` elements (Annex B's novel basis). -/
def novelBasis (what : List K) (count : Nat) : List K :=
  (what.foldl (fun basis value ↦
    if count ≤ basis.length then basis else basis ++ basis.map (· * value)) [1]).take count

def novelEval (coefficients : List E) (what : List K) : E :=
  sumE (List.zipWith (fun p b ↦ p * ofK b) coefficients (novelBasis what coefficients.length))

/-- An opened row, its lanes in `eqKernel` order, folded round by round as the prover folds the
lanes: its multilinear extension at the rounds' challenges. One value is left when there is one
round per lane variable, which the level's shape always gives. -/
def foldRow (values : List E) (alphas : List E) : E :=
  multilinearEval values alphas

/-- An opened row's lanes in `eqKernel` order, at the level of index `index`, which folds `fold`
variables: level `0`'s leaf, then the zero lanes the commitment leaves out; a deeper level's
regrouped (`extRow`). -/
def lanesOf (index fold : Nat) (row : List K) : List E :=
  if index = 0 then row.map ofK ++ List.replicate (2 ^ fold - row.length) 0 else extRow row

/-- The level's batched query claims as one weight at `point`,
`Σ_q w_q Π_k (1 + p_k (1 + What_k(x_q)))`, the novel-basis column weight of Annex B, Lemma
`lem:colweight`. -/
def inducedWeight (messageLog : Nat) (queries : List Nat) (queryWeights point : List E) : E :=
  (List.zip queryWeights queries).foldl (fun total (weight, query) ↦
    let what := subspaceAt messageLog (K.ofBits query)
    total + (List.zip point what).foldl
      (fun product (challenge, value) ↦ product * (1 + challenge * ofK (1 + value))) weight) 0

/-- A claim glued into the running claim, and the weight it owes back. -/
structure GluedClaim where
  /-- The power of the level's `λ` it was glued with. -/
  scalar : E
  /-- How many fold rounds preceded the level. -/
  foldStart : Nat
  /-- Its weight at the terminal point, restricted to the level's message coordinates. -/
  weightAt : List E → E

/-! ### The level loop -/

/-- The running state of `verifyWhir`: the running `claim`, every fold round's `α` so far, and
the glued claims so far. -/
structure WhirState where
  claim : E
  /-- Every fold round's `α` so far, the coordinates the weight is folded at. -/
  alphas : List E
  glued : List GluedClaim

/-- The height of the commitment a level opens: `2^(μ + rate)` leaves, `μ` the variables left
after the level's folds. The level folds at most `messageLogBefore` variables, as every level of
`levelsFrom` does: the subtraction stops at `0`, so a level that folds more gets the height of
one that folds them all. -/
def levelHeight (messageLogBefore : Nat) (level : Whir.Level) : Nat :=
  messageLogBefore - level.fold + level.logInvRate

/-- Glue a non-final level's claims into the running claim: the out-of-domain claim with `λ`,
its weight `eq(point, ·)`, then the query batch with `λ²`, its weight the induced one. -/
def glueLevel (s : WhirState) (lam : E) (mu : Nat) (oodPoint : List E) (oodValue : E)
    (queries : List Nat) (queryWeights : List E) (batched : E) : WhirState :=
  { s with claim := s.claim + lam * oodValue + lam * lam * batched,
           glued := s.glued ++ [⟨lam, s.alphas.length, fun x ↦ eqEval oodPoint x⟩,
             ⟨lam * lam, s.alphas.length, inducedWeight mu queries queryWeights⟩] }

/-- One level of `verifyWhir` and every level after it. `index` is the level's index, which is
also the index of the commitment it opens; `laneFolds` is level 0's fold. A level's fold rounds are
a plain-mode sumcheck of degree two, one round per folded variable, their challenges the `α`s. -/
def whirLevels (logN laneFolds : Nat) (evaluateBasis : List E → E) :
    Nat → List Whir.Level → WhirState → VerifierProgram Unit
  | _, [], _ => VerifierProgram.fail
  | index, level :: rest, s => do
    let (alphas, claim) ← sumcheck s.claim 3 (List.replicate level.fold none)
    let s := { s with claim := claim, alphas := s.alphas ++ alphas }
    let mu := logN - s.alphas.length
    let depth := mu + level.logInvRate
    match rest with
    | [] => do
      -- The final level.
      let folded ← VerifierProgram.readScalars (2 ^ mu)
      VerifierProgram.grindProofOfWork Whir.queryGrindingBits
      let queries ← sampleQueries depth level.queries
      let words ← VerifierProgram.queryOpenings index queries
      VerifierProgram.require ((List.zip queries words).all fun (query, row) ↦
        foldRow (lanesOf index level.fold row) alphas = novelEval folded (subspaceAt mu (K.ofBits query)))
      let (tail, claim) ← sumcheck s.claim 3 (List.replicate mu none)
      let point := s.alphas ++ tail
      let weight := s.glued.foldl
        (fun weight glued ↦ weight + glued.scalar * glued.weightAt (point.drop glued.foldStart))
        (evaluateBasis (point.drop laneFolds ++ point.take laneFolds))
      VerifierProgram.require (weight * multilinearEval folded tail = claim)
    | next :: _ => do
      -- A non-final level: the next commitment, its out-of-domain sample, then the queries and
      -- `λ`, one message under one grind.
      VerifierProgram.readCommitment (levelHeight mu next) (3 * 2 ^ next.fold)
      let oodPoint ← VerifierProgram.sampleChallenges mu
      let oodValue ← VerifierProgram.readScalar
      VerifierProgram.grindProofOfWork Whir.queryGrindingBits
      let queries ← sampleQueries depth level.queries
      let lam ← VerifierProgram.sampleChallenge
      let queryWeights := powers lam queries.length
      let words ← VerifierProgram.queryOpenings index queries
      -- Each row folds to the folded polynomial's value at its point.
      let batched := sumE (List.zipWith (fun row queryWeight ↦
        queryWeight * foldRow (lanesOf index level.fold row) alphas) words queryWeights)
      let s := glueLevel s lam mu oodPoint oodValue queries queryWeights batched
      whirLevels logN laneFolds evaluateBasis (index + 1) rest s

/-- The WHIR opening of a `logN`-variable stack at rate exponent `logInvRate` against `target`,
the root being commitment `0`; `evaluateBasis` is the claims' weight, read at the terminal point
rotated left by level 0's fold. -/
def verifyWhir (logN logInvRate : Nat) (target : E) (evaluateBasis : List E → E) : VerifierProgram
    Unit := do
  let config ← liftOption (Whir.ladder logN logInvRate)
  whirLevels logN ((config.head?.map (·.fold)).getD 0) evaluateBasis 0 config ⟨target, [], []⟩

/-- Read the stack's root (step 2 of `verifyExecution`): commitment `0`, the shape level `0`
opens it at, a leaf one word for each of the `lanes` lanes the commitment holds. -/
def commitStack (logN logInvRate lanes : Nat) : VerifierProgram Unit := do
  let config ← liftOption (Whir.ladder logN logInvRate)
  match config with
  | [] => VerifierProgram.fail
  | level :: _ =>
    VerifierProgram.readCommitment (levelHeight logN level) lanes

/-- The stacked opening: at most `maxStackedClaims` claims, batched with the powers of one
challenge into one WHIR opening. -/
def verifyStackedOpening (stackLog logInvRate : Nat) (claims : List StackClaim) : VerifierProgram
    Unit := do
  VerifierProgram.require (claims.length ≤ maxStackedClaims)
  let scales := powers (← VerifierProgram.sampleChallenge) claims.length
  verifyWhir stackLog logInvRate (dot scales (claims.map (·.2)))
    fun point ↦ dot scales (claims.map fun c ↦ c.1 point)

end LeanVM.Protocol.Verifier

end

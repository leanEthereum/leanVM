module

public import Statement.Verifier.Bus

/-!
# The WHIR opening

The opening of [CWYZ26]'s affine folds (Annex B, `fig:protocol`): a level's rounds fold its
lanes by the affine combiner `G + (α + β·X)·F`, the claim carried by four scalars a round and the
weight folded by the same `α`, so the `α`s are the weight's point. A non-final level then commits
the folded lane's low part, sends its high part, and glues its out-of-domain claim and its queries,
each opened row folded as the lanes were and corrected by the high part. The final level sends the
whole folded lane, repeats its queries' first challenge, checks the queries against the lane, and
closes with a sumcheck over the low part.

**Commitments.** A root is read as two scalars and opened a level later. The language's
`commit height width row` fixes the matrix shape when the root is read, so the shape is computed
from the ladder (`LeanVM.Parameters.Whir.ladder`) there, level `i` folding `ℓ_i` variables at rate
exponent `ν_i`:

* the stack's root (commitment `0`, read before the bus phase, `commitStack`) is opened at level
  `0`: `2^(μ − ℓ_0 + ν_0)` leaves of `2^ℓ_0` words, `μ` the stack's variables, the proof
  carrying each leaf's last `lanes` words, the committed lanes, the others zero;
* the root read at level `i` (commitment `i + 1`) is opened at level `i + 1`:
  `2^(μ_i − ℓ_(i+1) + ν_(i+1))` leaves of `2 · 2^ℓ_(i+1)` words, `μ_i` the variables left after
  level `i`'s folds.

Level `i` therefore opens commitment `i` (`VerifierProgram.queryOpenings i`). The rows come back as
raw words; the level-0 reversal and the regrouping of deeper rows into `E` (`extRow`) are the
program's.

Every glued claim is evaluated at the terminal point from its `foldStart` on, the `α`s from there
and then the tail's, of length `μ` of its level, the dimension `inducedWeight` takes; the deployed
verifier checks that length, which always holds, and it is not checked here. An empty ladder, which
`ladder` never returns, fails (`VerifierProgram.fail`). `novelBasis` has a basis element for every
coefficient: on the final level `2^μ + ℓ` coefficients against `2^(μ+1)` elements, which holds as
the ladder leaves the final level `μ ≥ 2` variables and folds at most `4`; the deployed verifier
asserts it, and here a missing element would leave its coefficient out.
-/

@[expose] public section

namespace LeanVM.Protocol.Verifier

open LeanVM.Parameters
open LeanVM.Semantics
open LeanVM.Protocol.Compile

/-- The loop of `sampleQueries`: each sample yields up to `128 / depth` positions of `depth`
bits, low bits first, from the 128-bit integer of its two limbs. The first sample, `0` without
one, and the positions. -/
def sampleQueriesAux (depth : ℕ) : ℕ → ℕ → VerifierProgram (E × List ℕ)
  | 0, _ => return (0, [])
  | fuel + 1, remaining =>
    if remaining = 0 then return (0, [])
    else do
      let sample ← VerifierProgram.sampleChallenge
      let n := min (128 / depth) remaining
      let chunk := (List.range n).map fun c ↦ (eToNat sample >>> (c * depth)) % 2 ^ depth
      let (_, rest) ← sampleQueriesAux depth fuel (remaining - n)
      return (sample, chunk ++ rest)

/-- `count ≥ 1` query positions in a block of `2^depth` rows, with the first challenge they are
read from. `count` rounds of fuel suffice: each yields `min(128 / depth, remaining) ≥ 1`
positions, as `depth ≤ 64`. -/
def sampleQueries (depth count : ℕ) : VerifierProgram (E × List ℕ) :=
  sampleQueriesAux depth count count

/-- A deeper level's leaf words regrouped into the `E` values they encode, two per lane. A
trailing odd word, which the leaf width rules out, is dropped. -/
def extRow : List K → List E
  | c0 :: c1 :: rest => E.ofLimbs c0 c1 :: extRow rest
  | _ => []

/-- The loop of `subspaceRoots`: square-and-shift the layer by the last root, then pop the next
root. -/
def subspaceRootsAux : ℕ → K → List K → List K
  | 0, _, _ => []
  | n + 1, last, layer =>
    match layer.map fun value ↦ value * value + last * value with
    | [] => []
    | root :: rest => root :: subspaceRootsAux n root rest

/-- `1`, then the `logN` subspace polynomials' normalizers, the subspaces spanned by powers of
`x`, so in `K`. -/
def subspaceRoots (logN : ℕ) : List K :=
  1 :: subspaceRootsAux logN 1 ((List.range logN).map fun i ↦ K.ofBits (2 ^ (i + 1)))

/-- The loop of `subspaceAt`: `What_i(x)` from `W_i(x)`, then `W_(i+1) = W_i^2 + W_i(β_i)·W_i`. -/
def subspaceAtAux : List (K × K) → K → List K
  | [], _ => []
  | (root, inverse) :: rest, basis =>
    basis * inverse :: subspaceAtAux rest (basis * basis + root * basis)

/-- The normalized subspace polynomials `What_i(x) = W_i(x) / W_i(β_i)` for `i ≤ mu` (`⁻¹` maps
zero to zero). -/
def subspaceAt (mu : ℕ) (x : K) : List K :=
  subspaceAtAux ((subspaceRoots mu).map fun root ↦ (root, root⁻¹)) x

/-- `X_c(x) = Π_{c_i = 1} What_i(x)` for every `c < count`, doubling the basis by each `What_i`
until it has `count` elements (Annex D's novel basis). -/
def novelBasis (what : List K) (count : ℕ) : List K :=
  (what.foldl (fun basis value ↦
    if count ≤ basis.length then basis else basis ++ basis.map (· * value)) [1]).take count

def novelEval (coefficients : List E) (what : List K) : E :=
  sumE (List.zipWith (fun p b ↦ p * ofK b) coefficients (novelBasis what coefficients.length))

/-- The challenges of one fold round that act on the oracle, `P = G + (α + β·X)·F`. -/
structure FoldRound where
  /-- `α`, the combiner's constant term. -/
  alpha : E
  /-- `β`, the combiner's coefficient of `X`. -/
  beta : E

def foldLanes (x : K) (round : FoldRound) : List E → List E
  | f :: g :: rest => (g + (round.alpha + round.beta * ofK x) * f) ::
    foldLanes x round rest
  | _ => []

/-- An opened row, its lanes in `eqKernel` order, folded at its domain point `x` round by round
as the prover folds the lanes (the pairing of [CWYZ26], Theorem 5.2). One value is left when there
is one round per lane variable, which the level's shape always gives; `0` otherwise. -/
def foldRow (values : List E) (x : K) (rounds : List FoldRound) : E :=
  (rounds.foldl (fun values round ↦ foldLanes x round values) values).headD 0

/-- The level's batched query claims as one weight at `point`,
`Σ_q w_q Π_k (1 + p_k (1 + What_k(x_q)))`, the novel-basis column weight of Annex D, Lemma
`lem:colweight`. -/
def inducedWeight (messageLog : ℕ) (queries : List ℕ) (queryWeights point : List E) : E :=
  (List.zip queryWeights queries).foldl (fun total (weight, query) ↦
    let what := subspaceAt messageLog (K.ofBits query)
    total + (List.zip point what).foldl
      (fun product (challenge, value) ↦ product * (1 + challenge * ofK (1 + value))) weight) 0

/-- A claim glued into the running claim, and the weight it owes back. -/
structure GluedClaim where
  /-- The power of the level's `λ` it was glued with. -/
  scalar : E
  /-- How many fold rounds preceded the level. -/
  foldStart : ℕ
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

/-- One fold round: the four scalars `u0, w, c0, c1`
(`⟨W₀, G⟩, ⟨W₀ + W₁, F⟩, ⟨W₀, XF⟩, ⟨W₁, XF⟩`); a grind and `α, β`; the claim folded at `α`,
`u0 + α (u0 + claim) + α² w + β c0 + α β (c0 + c1)`. -/
def foldRound (s : WhirState) : VerifierProgram (WhirState × FoldRound) := do
  let u0 ← VerifierProgram.readScalar
  let w ← VerifierProgram.readScalar
  let c0 ← VerifierProgram.readScalar
  let c1 ← VerifierProgram.readScalar
  VerifierProgram.grindProofOfWork Whir.foldGrindingBits
  let alpha ← VerifierProgram.sampleChallenge
  let beta ← VerifierProgram.sampleChallenge
  let claim := u0 + alpha * (u0 + s.claim) + alpha * alpha * w + beta * c0 +
    alpha * beta * (c0 + c1)
  return ({ s with claim := claim, alphas := s.alphas ++ [alpha] }, ⟨alpha, beta⟩)

def foldRounds : ℕ → WhirState → VerifierProgram (WhirState × List FoldRound)
  | 0, s => return (s, [])
  | n + 1, s => do
    let (s, round) ← foldRound s
    let (s, rounds) ← foldRounds n s
    return (s, round :: rounds)

/-- The height of the commitment a level opens: `2^(μ + rate)` leaves, `μ` the variables left
after the level's folds. -/
def levelHeight (messageLogBefore : ℕ) (level : Whir.Level) : ℕ :=
  messageLogBefore - level.fold + level.logInvRate

/-- Glue a non-final level's claims into the running claim: the out-of-domain claim with `λ`,
its weight `eq(point, ·)`, then the query batch with `λ²`, its weight the induced one. -/
def glueLevel (s : WhirState) (lam : E) (mu : ℕ) (oodPoint : List E) (oodValue : E)
    (queries : List ℕ) (queryWeights : List E) (batched : E) : WhirState :=
  { s with claim := s.claim + lam * oodValue + lam * lam * batched,
           glued := s.glued ++ [⟨lam, s.alphas.length, fun x ↦ eqEval oodPoint x⟩,
             ⟨lam * lam, s.alphas.length, inducedWeight mu queries queryWeights⟩] }

/-- One level of `verifyWhir` and every level after it. `index` is the level's index, which is
also the index of the commitment it opens; `laneFolds` is level 0's fold. -/
def whirLevels (logN laneFolds : ℕ) (evaluateBasis : List E → E) :
    ℕ → List Whir.Level → WhirState → VerifierProgram Unit
  | _, [], _ => VerifierProgram.fail
  | index, level :: rest, s => do
    let (s, rounds) ← foldRounds level.fold s
    let mu := logN - s.alphas.length
    let depth := mu + level.logInvRate
    -- The opened rows' lanes in `eqKernel` order: level 0's leaf image reversed, a deeper
    -- level's regrouped.
    let lanesOf : List K → List E := fun row ↦
      if index = 0 then row.reverse.map ofK else extRow row
    match rest with
    | [] => do
      -- The final level.
      let folded ← VerifierProgram.readScalars (2 ^ mu + level.fold)
      VerifierProgram.grindProofOfWork Whir.queryGrindingBits
      let (first, queries) ← sampleQueries depth level.queries
      -- The proof repeats the queries' first challenge, the answer to the grind (`sec:e2e-proof`).
      let echo ← VerifierProgram.readScalar
      VerifierProgram.require (echo = first)
      let words ← VerifierProgram.queryOpenings index queries
      VerifierProgram.require ((List.zip queries words).all fun (query, row) ↦
        foldRow (lanesOf row) (K.ofBits query) rounds =
          novelEval folded (subspaceAt mu (K.ofBits query)))
      let (tail, claim) ← sumcheck s.claim 3 (List.replicate mu none)
      let point := s.alphas ++ tail
      let weight := s.glued.foldl
        (fun weight glued ↦ weight + glued.scalar * glued.weightAt (point.drop glued.foldStart))
        (evaluateBasis (point.drop laneFolds ++ point.take laneFolds))
      VerifierProgram.require (weight * multilinearEval (folded.take (2 ^ mu)) tail = claim)
    | next :: _ => do
      -- A non-final level.
      VerifierProgram.readCommitment (levelHeight mu next) (2 * 2 ^ next.fold) (2 * 2 ^ next.fold)
      let high ← VerifierProgram.readScalars level.fold
      -- Its out-of-domain point, read as `readOod` reads the stack's.
      VerifierProgram.grindProofOfWork Whir.oodGrindingBits
      let oodPoint ← VerifierProgram.sampleChallenges mu
      let oodValue ← VerifierProgram.readScalar
      VerifierProgram.grindProofOfWork Whir.queryGrindingBits
      let (_, queries) ← sampleQueries depth level.queries
      let lam ← VerifierProgram.sampleChallenge
      let queryWeights := powers lam queries.length
      let words ← VerifierProgram.queryOpenings index queries
      -- Each row folds to the folded lane at its point; less the high part,
      -- `What_μ(x) Σ_j p_(2^μ + j) X_j(x)`, it is the low part's value there.
      let batched := sumE (List.zipWith (fun (query, row) queryWeight ↦
        let what := subspaceAt mu (K.ofBits query)
        queryWeight * (foldRow (lanesOf row) (K.ofBits query) rounds +
          novelEval high what * ofK (what.getD mu 0))) (List.zip queries words) queryWeights)
      let s := glueLevel s lam mu oodPoint oodValue queries queryWeights batched
      whirLevels logN laneFolds evaluateBasis (index + 1) rest s

/-- The WHIR opening of a `logN`-variable stack at rate exponent `logInvRate` against `target`,
the root being commitment `0`; `evaluateBasis` is the claims' weight, read at the terminal point
rotated left by level 0's fold. -/
def verifyWhir (logN logInvRate : ℕ) (target : E) (evaluateBasis : List E → E) : VerifierProgram
    Unit := do
  let config ← liftOption (Whir.ladder logN logInvRate)
  whirLevels logN ((config.head?.map (·.fold)).getD 0) evaluateBasis 0 config ⟨target, [], []⟩

/-- Read the stack's root (step 2 of `verifyExecution`): commitment `0`, the shape level `0`
opens it at, of which the proof carries `lanes` words a leaf. -/
def commitStack (logN logInvRate lanes : ℕ) : VerifierProgram Unit := do
  let config ← liftOption (Whir.ladder logN logInvRate)
  match config with
  | [] => VerifierProgram.fail
  | level :: _ =>
    VerifierProgram.readCommitment (levelHeight logN level) (2 ^ level.fold) lanes

/-- The stack commitment's out-of-domain sample, read right after its root, outside the PCS: a
grind, a point `z` of the stack's variables, then the stack's multilinear at `z`; its claim
`eq(z, ·)` is the last of the stacked opening's. A later level reads its point the same way, inline
in `whirLevels`. -/
def readOod (stackLog : ℕ) : VerifierProgram StackClaim := do
  VerifierProgram.grindProofOfWork Whir.oodGrindingBits
  let z ← VerifierProgram.sampleChallenges stackLog
  let value ← VerifierProgram.readScalar
  return (fun x ↦ eqEval z x, value)

/-- The stacked opening: at most `maxStackedClaims` claims, batched with the powers of one
challenge into one WHIR opening. The challenge takes no grind of its own: it is drawn right after
the ring switch's map, one verifier message under that grind. -/
def verifyStackedOpening (stackLog logInvRate : ℕ) (claims : List StackClaim) : VerifierProgram
    Unit := do
  VerifierProgram.require (claims.length ≤ maxStackedClaims)
  let scales := powers (← VerifierProgram.sampleChallenge) claims.length
  verifyWhir stackLog logInvRate (dot scales (claims.map (·.2)))
    fun point ↦ dot scales (claims.map fun c ↦ c.1 point)

end LeanVM.Protocol.Verifier

end

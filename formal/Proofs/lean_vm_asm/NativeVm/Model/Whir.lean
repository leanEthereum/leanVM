module

public import NativeVm.Model.RingSwitch

/-!
# The stacked opening

Models `verifyStackedOpening`, `verifyWhir` and `whirLevels` (`Spec/Verifier/Whir.lean`,
`lib.rs`, `whir.rs`), with `sampleQueries`, `extRow`, `subspaceRoots`, `subspaceAt`, `novelBasis`,
`novelEval`, `foldRounds`, `foldLanes`, `foldRow`, `inducedWeight` and `glueLevel`.

The batching challenge gives scales for the stack claims. Each level runs a plain degree-two
sumcheck, whose challenges fold its opened rows. Non-final levels read the next root and its
out-of-domain claim, then grind, sample queries and `λ`, and glue the two claims into one slot.
The final level reads the residual polynomial, grinds, checks the queries and closes the
remaining variables with a sumcheck.

`BasisW` holds the stack claims and their scales. Each `GluedClaimW` stores the point and queries
of one level, their shared point suffix, and `λ`; the powers needed for its induced weight are
recomputed on demand.

A query position is a word (`< 2^64`); `subspaceTable` computes the roots and inverses once per
call. A row comes from the authenticated opening (`RowsW.leaf`).
-/

@[expose] public section

namespace NativeVm.Model

open LeanVM.Parameters LeanVM.Protocol.Verifier

/-! ## Query positions -/

/-- The 64-bit window at shift `s < 64` of the pair `(hi, lo)`. -/
def queryPair (lo hi : UInt64) (s : Nat) : UInt64 :=
  if s = 0 then lo else (lo >>> s.toUInt64) ||| (hi <<< (64 - s).toUInt64)

/-- `(bits >>> shift) % 2^depth` of the 192-bit integer of a challenge's limbs, on words. -/
def queryBits (c : EW) (shift depth : Nat) : UInt64 :=
  let v :=
    if shift < 64 then queryPair c.c0 c.c1 shift
    else if shift < 128 then queryPair c.c1 c.c2 (shift - 64)
    else if shift < 192 then c.c2 >>> (shift - 128).toUInt64
    else 0
  if 64 ≤ depth then v else v &&& (((1 : UInt64) <<< depth.toUInt64) - 1)

/-- The loop of `sample_queries`. -/
def sampleQueriesAux (depth : Nat) : Nat → Nat → VM (Array UInt64)
  | 0, _ => pure #[]
  | fuel + 1, remaining =>
    if remaining = 0 then pure #[]
    else do
      let c ← sampleChallenge
      let n := min (192 / depth) remaining
      let chunk := (Array.range n).map fun i ↦ queryBits c (i * depth) depth
      let rest ← sampleQueriesAux depth fuel (remaining - n)
      pure (chunk ++ rest)

/-- `sample_queries(transcript, 2^depth, count)`. -/
def sampleQueries (depth count : Nat) : VM (Array UInt64) := sampleQueriesAux depth count count

/-! ## Rows, the subspace polynomials, the novel basis -/

/-- `ext_row(words)`: words regrouped into `E` values, three per lane. -/
def extRow (row : Array UInt64) : Array EW :=
  (Array.range (row.size / 3)).map fun i ↦
    ⟨row.getD (3 * i) 0, row.getD (3 * i + 1) 0, row.getD (3 * i + 2) 0⟩

/-- `subspace_roots(log_n)`: `1`, then the normalizers of the subspace polynomials. -/
def subspaceRoots (logN : Nat) : Array UInt64 :=
  let layer0 := (Array.range logN).map fun i ↦ (2 ^ (i + 1) : Nat).toUInt64
  let (roots, _, _) := (List.range logN).foldl (fun (acc : Array UInt64 × UInt64 × Array UInt64) _ ↦
    let (roots, last, layer) := acc
    match (layer.map fun v ↦ ksquare v ^^^ kmul last v).toList with
    | [] => (roots, last, #[])
    | root :: rest => (roots.push root, root, rest.toArray)) (#[1], 1, layer0)
  roots

/-- The roots of `subspace_roots(μ)` with their inverses. -/
def subspaceTable (mu : Nat) : Array (UInt64 × UInt64) :=
  (subspaceRoots mu).map fun root ↦ (root, kinv root)

/-- `Subspace::at(x)` from a table: `What_i(x)`, then `W_(i+1) = W_i² + W_i(β_i)·W_i`. -/
def subspaceAtTable (table : Array (UInt64 × UInt64)) (x : UInt64) : Array UInt64 :=
  (table.foldl (fun (acc : Array UInt64 × UInt64) (root, inverse) ↦
    (acc.1.push (kmul acc.2 inverse), ksquare acc.2 ^^^ kmul root acc.2)) (#[], x)).1

/-- `Subspace::new(mu).at(x)`. -/
def subspaceAt (mu : Nat) (x : UInt64) : Array UInt64 := subspaceAtTable (subspaceTable mu) x

/-- `novel_basis(what, count)`. -/
def novelBasis (what : Array UInt64) (count : Nat) : Array UInt64 :=
  (what.foldl (fun basis value ↦
    if count ≤ basis.size then basis else basis ++ basis.map (kmul · value)) #[1]).extract 0 count

/-- `novel_eval(coefficients, what)`: `Σ_c p_c·X_c(x)`. -/
def novelEval (coefficients : Array EW) (what : Array UInt64) : EW :=
  sumE (Array.zipWith (fun p b ↦ EW.scale b p) coefficients
    (novelBasis what coefficients.size))

/-! ## Folding -/

/-- Fold adjacent lanes by interpolating between them at `alpha`. -/
def foldLanes (alpha : EW) (values : Array EW) : Array EW :=
  (Array.range (values.size / 2)).map fun i ↦
    let v0 := values.getD (2 * i) 0
    let v1 := values.getD (2 * i + 1) 0
    v0 + alpha * (v0 + v1)

/-- `fold_row(values, alphas)`. -/
def foldRow (values alphas : Array EW) : EW :=
  (alphas.foldl (fun values alpha ↦ foldLanes alpha values) values).getD 0 0

/-- The input row's lanes in `eqKernel` order: level `0`'s words, then zeros up to the `2^ℓ_0`
lanes; a deeper level's regrouped. -/
def lanesOf (index : Nat) (row : Array UInt64) : Array EW :=
  if index = 0 then row.map EW.ofK ++ Array.replicate (2 ^ Whir.initialFold - row.size) 0
  else extRow row

/-- Accumulate contributions weighted by successive powers of `lambda`, starting with one. -/
def sumWithPowers {α : Type} (lambda : EW) (items : Array α) (term : EW → α → EW) : EW :=
  (items.foldl (fun (acc : EW × EW) item ↦
    (acc.1 + term acc.2 item, acc.2 * lambda)) (0, 1)).1

/-- `induced_weight(message_log, queries, lambda, point)`. -/
def inducedWeight (messageLog : Nat) (queries : Array UInt64) (lambda : EW) (point : Array EW) :
    EW :=
  let table := subspaceTable messageLog
  sumWithPowers lambda queries fun weight query ↦
    (point.zip (subspaceAtTable table query)).foldl
      (fun product (challenge, value) ↦ product * (1 + EW.scale (1 ^^^ value) challenge)) weight

/-! ## Weights as data -/

/-- A non-final level's two glued claims, sharing a suffix of the terminal point. -/
structure GluedClaimW where
  lambda : EW
  foldStart : Nat
  p : Array EW
  queries : Array UInt64
  deriving Inhabited

/-- Both glued claims' scaled weights at their level's point. -/
def GluedClaimW.eval (g : GluedClaimW) (x : Array EW) : EW :=
  g.lambda * eqEval g.p x + g.lambda.square * inducedWeight g.p.size g.queries g.lambda x

/-- `evaluateBasis` of the stacked opening: the batching scales and the stack claims. -/
structure BasisW where
  scales : Array EW
  claims : Array StackClaimW
  deriving Inhabited

/-- `fun point ↦ dot scales (claims.map fun c ↦ c.1 point)`. -/
def BasisW.eval (b : BasisW) (point : Array EW) : EW :=
  dot b.scales (b.claims.map (·.weight.eval point))

/-! ## The level loop -/

/-- `WhirState`: the running claim, every fold round's `α`, the glued claims. -/
structure WhirStateW where
  claim : EW
  alphas : Array EW
  glued : Array GluedClaimW
  deriving Inhabited

/-- `fold_rounds`: advance the claim and append this level's plain sumcheck challenges. -/
def foldRounds (n : Nat) (s : WhirStateW) : VM (WhirStateW × Array EW) := do
  let (alphas, claim) ← sumcheckPlain s.claim 3 n
  pure ({ s with claim, alphas := s.alphas ++ alphas }, alphas)

/-- `glue_level`: add the OOD claim and the weighted batch of opened rows. -/
def glueLevel (s : WhirStateW) (lam : EW) (oodPoint : Array EW) (oodValue : EW)
    (queries : Array UInt64) (batched : EW) : WhirStateW :=
  { s with claim := s.claim + lam * oodValue + lam.square * batched,
           glued := s.glued.push ⟨lam, s.alphas.size, oodPoint, queries⟩ }

/-- Fold and batch the opened rows of a non-final level. -/
def batchedOf (index : Nat) (alphas : Array EW) (words : Array (Array UInt64)) (lambda : EW) : EW :=
  sumWithPowers lambda words fun weight row ↦ weight * foldRow (lanesOf index row) alphas

/-- Check the final level's folded rows against its residual polynomial. -/
def finalOk (index mu : Nat) (alphas folded : Array EW) (queries : Array UInt64)
    (words : Array (Array UInt64)) : Bool :=
  let table := subspaceTable mu
  (queries.zip words).all fun (query, row) ↦
    foldRow (lanesOf index row) alphas == novelEval folded (subspaceAtTable table query)

/-- The terminal weight, including all non-final levels' glued claims. -/
def finalWeight (laneFolds : Nat) (basis : BasisW) (s : WhirStateW) (tail : Array EW) : EW :=
  let point := s.alphas ++ tail
  s.glued.foldl (fun weight g ↦ weight + g.eval (point.extract g.foldStart point.size))
    (basis.eval (point.extract laneFolds point.size ++ point.extract 0 laneFolds))

/-- `whirLevels`: level `index` and every level after it. -/
def whirLevels (logN laneFolds : Nat) (basis : BasisW) :
    Nat → List Whir.Level → WhirStateW → VM Unit
  | _, [], _ => reject
  | index, level :: rest, s => do
    let (s, alphas) ← foldRounds level.fold s
    let mu := logN - s.alphas.size
    let depth := mu + level.logInvRate
    match rest with
    | [] => do
      let folded ← readScalars (2 ^ mu)
      grind Whir.queryGrindingBits
      let queries ← sampleQueries depth level.queries
      let rows ← queryOpenings index queries
      let words ← liftOpt (queries.mapM rows.leaf)
      require (finalOk index mu alphas folded queries words)
      let (tail, claim) ← sumcheckPlain s.claim 3 mu
      require (finalWeight laneFolds basis s tail * multilinearEval folded tail == claim)
    | next :: _ => do
      let (height, width) := levelShape mu next (3 * 2 ^ next.fold)
      readCommitment height width
      let oodPoint ← sampleChallenges mu
      let oodValue ← readScalar
      grind Whir.queryGrindingBits
      let queries ← sampleQueries depth level.queries
      let lam ← sampleChallenge
      let rows ← queryOpenings index queries
      let words ← liftOpt (queries.mapM rows.leaf)
      let s := glueLevel s lam oodPoint oodValue queries (batchedOf index alphas words lam)
      whirLevels logN laneFolds basis (index + 1) rest s

/-- `verifyWhir`: the ladder from commitment `0`. -/
def verifyWhir (logN logInvRate : Nat) (target : EW) (basis : BasisW) : VM Unit := do
  let config ← liftOpt (Whir.ladder logN logInvRate)
  whirLevels logN ((config.head?.map (·.fold)).getD 0) basis 0 config ⟨target, #[], #[]⟩

/-- **The stacked opening** (`verifyStackedOpening`): at most `maxStackedClaims` claims, batched by the
powers of one challenge into one opening. -/
def verifyStackedOpening (stackLog logInvRate : Nat) (claims : Array StackClaimW) : VM Unit := do
  require (claims.size ≤ maxStackedClaims)
  let scales := powers (← sampleChallenge) claims.size
  verifyWhir stackLog logInvRate (dot scales (claims.map (·.value))) ⟨scales, claims⟩

end NativeVm.Model

module

public import Spec.Aggregate.Verifier
public import Spec.Guest.Prover

/-!
# leanVM's aggregation API: the aggregation

The aggregation that makes a proof (`aggregate`: the node `assemble` builds from a `Request`, then
the guest's prover), for the verifier of `Spec/Aggregate/Verifier.lean`. A node proves leanXMSS and
leanSPHINCS signatures, one leanPCS statement by its claims' opening proofs, a matrix of blobs and
its children's proofs, all of the one guest program; it batches its children's claims on the bytecode
with the ones their verifications raise into the one it defers (`Guest.Batch.prove`). The module holds
an honest prover, so no soundness statement imports it.
-/

@[expose] public section

/-! ## The batching's prover

The prover's side of the batching the guest verifies (`batchWith`, `Spec/Guest/Batching.lean`):
the same transcript, and the sumcheck of the bytecode's polynomial against the claims' weight,
binding the lowest variable first, each round's message `(g(1), g(∞))`. -/

namespace LeanVM.Guest.Batch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

/-- A round's message on the tables `u` and `w`, of their product summed over the other variables:
`g(1)` and the leading coefficient `g(∞)`. -/
def roundMessage (u w : List E) : E × E :=
  let rec go : List E → List E → E × E → E × E
    | u0 :: u1 :: us, w0 :: w1 :: ws, (g1, gInf) => go us ws (g1 + u1 * w1, gInf + (u0 + u1) * (w0 + w1))
    | _, _, acc => acc
  go u w (0, 0)

section Prover

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- `n` rounds of the sumcheck of `Σ u · w`: each sends its message, squeezes `r` and folds both
tables at `r`. The messages, the challenges and `u`'s last value. -/
def proveRounds : Nat → List E → List E → StateT Sponge m (List (E × E) × List E × E)
  | 0, u, _ => return ([], [], u.headD 0)
  | n + 1, u, w => do
    let (g1, gInf) := roundMessage u w
    observe (m := m) π g1
    observe (m := m) π gInf
    let r ← sample (m := m) π
    let (messages, rs, value) ← proveRounds n (foldPairs r u) (foldPairs r w)
    return ((g1, gInf) :: messages, r :: rs, value)

/-- **The batching's prover** over `π`, on the bytecode's polynomial `bytecode` of `vars`
variables: the hints, and the claim the batch reduces the children's to. -/
def proveWith (vars : Nat) (bytecode : List E) (children : List ChildClaims) :
    m (BatchingHints × BytecodeClaim) := do
  let seed ← π (seedInput (← keccak256With π batchingLabel) (Vector.replicate 4 0))
  go.run' ⟨seed, [], none⟩
where
  go : StateT Sponge m (BatchingHints × BytecodeClaim) := do
    for x in padToRate [gpow children.length] do observe (m := m) π x
    for c in children do
      for x in padToRate c.toWords do observe (m := m) π x
    let lambdas := lambdaPowers (← sample (m := m) π) children.length
    -- The claims' weight: `Σ λ^(2i) eq(fresh_i, ·) + λ^(2i+1) eq(carried_i, ·)`.
    let weightOf (c : ChildClaims) (l : E × E) : List E :=
      List.zipWith (· + ·) ((eqKernel c.freshClaim.bytecodePoint).map (l.1 * ·))
        ((eqKernel c.carriedClaim.bytecodePoint).map (l.2 * ·))
    let weight := (List.zipWith weightOf children lambdas).foldl (List.zipWith (· + ·))
      (List.replicate (2 ^ vars) 0)
    let (messages, point, value) ← proveRounds (m := m) π vars bytecode weight
    return (⟨messages, value⟩, ⟨point, value⟩)

end Prover

def prove (vars : Nat) (bytecode : List E) (children : List ChildClaims) :
    BatchingHints × BytecodeClaim :=
  Id.run (proveWith keccakF1600 vars bytecode children)

end LeanVM.Guest.Batch

namespace LeanVM.Aggregate

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

/-! ## The request

What `aggregate` takes, and what it reads off it before it proves anything: `Request.Valid`
(`Security/AggregateCompleteness.lean`) is stated with these definitions. The rest of the module is
the honest prover. -/

/-- **A matrix of blobs**: `1` to `LeanDa.maxRows` rows, each meant as the codeword of one blob
(`LeanDa`), which the structure does not enforce. -/
structure BlobMatrix where
  rows : List (List LeanDa.Symbol)
  rowCount : 1 ≤ rows.length ∧ rows.length ≤ LeanDa.maxRows

/-- The matrix as the node's witness holds it. -/
def BlobMatrix.witness (matrix : BlobMatrix) : Da.MatrixWitness := ⟨matrix.rows⟩

def BlobMatrix.commitment (matrix : BlobMatrix) : LeanPcs.Digest320 :=
  LeanDa.commitCells keccakF1600 (LeanDa.cellsOfRows matrix.rows)

/-- The list sorted by `key`, the first of equal keys kept: stable. -/
def sortDedup {α : Type} (key : α → List UInt8) (list : List α) : List α :=
  let rec dedup : List α → List α
    | a :: b :: rest => if key a = key b then dedup (a :: rest) else a :: dedup (b :: rest)
    | rest => rest
  dedup (list.mergeSort fun a b ↦ decide (key a ≤ key b))

/-- **What `aggregate` takes**: children with their claims, raw signatures with their claims, in any
order, the claims of a raw leanPCS statement with their opening proofs (in order, none for no raw
statement), a blob matrix, the claims to publish (`none`: all the inputs hold, `Request.held`) and
the inverse rate's log. The structure enforces no limit on the lists or the rate: `assemble` does. -/
structure Request where
  children : List (AggregateClaims × AggregateProof)
  rawXmss : List (LeanXmssClaim × LeanXmss.Signature)
  rawSphincs : List (LeanSphincsClaim × Sphincs.Signature)
  rawLeanPcs : List OpenedLeanPcsClaim
  blobs : Option BlobMatrix
  output : Option AggregateClaims
  logInvRate : Nat

/-- The DA roots the node may publish, the default first: its blobs', else a child's or none. -/
def Request.daRoots (request : Request) : List (Option (Vector UInt8 40)) :=
  match request.blobs with
  | some matrix => [some (bytesOfRoot matrix.commitment)]
  | none => (request.children.map fun (claims, _) ↦ claims.daCommitment).filter (·.isSome) ++ [none]

/-- The raw signatures the node proves: sorted by claim, of several on one claim the first given,
valid or not; likewise for leanSPHINCS. -/
def Request.xmssSignatures (request : Request) : List (LeanXmssClaim × LeanXmss.Signature) :=
  sortDedup (fun (claim, _) ↦ LeanXmssClaim.key claim) request.rawXmss

def Request.sphincsSignatures (request : Request) : List (LeanSphincsClaim × Sphincs.Signature) :=
  sortDedup (fun (claim, _) ↦ LeanSphincsClaim.key claim) request.rawSphincs

/-- The node's weight on the size budget (`nodeBudget`). -/
def Request.weight (request : Request) : Nat :=
  nodeWeight request.children.length ((request.blobs.map (·.rows.length)).getD 0)
    request.xmssSignatures.length request.sphincsSignatures.length request.rawLeanPcs.length
    (request.children.map fun (claims, _) ↦
      claims.xmss.length + claims.sphincs.length + claims.leanPcs.length).sum

/-- **The claims the inputs hold**: the raw signatures', the raw leanPCS statement
(`LeanPcs.statement`, none without raw claims or with more than `LeanPcs.maxClaimsPerStatement`) and
the children's, sorted and without repeats, and the default DA root (`Request.daRoots`). -/
def Request.held (request : Request) : AggregateClaims where
  xmss := sortDedup LeanXmssClaim.key <| request.rawXmss.map Prod.fst ++
    request.children.flatMap fun (claims, _) ↦ claims.xmss
  sphincs := sortDedup LeanSphincsClaim.key <| request.rawSphincs.map Prod.fst ++
    request.children.flatMap fun (claims, _) ↦ claims.sphincs
  leanPcs := sortDedup (·.toList) <|
    (LeanPcs.statement (request.rawLeanPcs.map (·.claim))).toList ++
    request.children.flatMap fun (claims, _) ↦ claims.leanPcs
  daCommitment := request.daRoots.headD none

/-- The claims the node publishes: the requested ones, else all the inputs hold. -/
def Request.claims (request : Request) : AggregateClaims := request.output.getD request.held

/-! ## The node -/

/-- The bytecode's polynomial at `point`: the claim the honest prover makes there. -/
def honestClaim (point : List E) : BytecodeClaim :=
  ⟨point, multilinearEval (guestBytecode.map ofK) point⟩

/-- **The point a child's proof leaves on the bytecode**: the verifier's steps up to the bus, which
fix it, run on the proof from the seed of `iv` and the child's public input; `none` if they fail. -/
def freshPoint (iv publicInput : Digest256) (proof : Proof) : Option (List E) :=
  let steps : VerifierProgram (List E) := do
    let (layout, logInverseRate) ← readAnnouncedSizes guestBytecode
    commitStack layout.stackLog logInverseRate layout.stackLanes
    let _ ← readOod layout.stackLog
    let bus ← verifyBusBalance layout publicInput
    return bus.bytecodePoint
  (Id.run (Compile.run (m := Id) keccakF1600 steps
    ⟨⟨keccakF1600 (seedInput iv publicInput), [], none⟩, proof, [], {}⟩)).map (·.1)

/-- **A child as the node reads it**: its statement, its claims and the claim it carries (at its
proof's point, the bytecode's value there), and the claim its proof makes. -/
def child (iv : Digest256) (claims : AggregateClaims) (proof : AggregateProof) : Option Child := do
  let statement : NodeStatement := ⟨claims.nodeClaims, honestClaim proof.deferredClaim.bytecodePoint⟩
  let point ← freshPoint iv (statementDigest iv statement) proof.proof
  pure ⟨statement, honestClaim point, proof.proof⟩

/-- **The node an aggregation proves**: the claims it publishes, its statement and its witness; `none`
if a check on the request fails, or a child's bytecode point cannot be read (`freshPoint`). -/
def assemble (request : Request) : Option (AggregateClaims × NodeStatement × NodeWitness) := do
  let held := request.held
  let claims := request.claims
  guard (1 ≤ request.logInvRate ∧ request.logInvRate ≤ 4)
  guard (request.children.length ≤ Guest.Batch.maxRecursions)
  guard (request.rawLeanPcs.length ≤ LeanPcs.maxClaimsPerStatement)
  guard (request.weight ≤ nodeBudget)
  -- The claims to publish.
  guard (request.output.all (·.Sorted))
  guard (claims.xmss.all (held.xmss.contains ·))
  guard (claims.sphincs.all (held.sphincs.contains ·))
  guard (claims.leanPcs.all (held.leanPcs.contains ·))
  guard (request.daRoots.contains claims.daCommitment)
  -- The children: their claims sorted, the values they carry the bytecode's.
  guard (request.children.all fun (childClaims, _) ↦ childClaims.Sorted)
  guard (request.children.all fun (_, proof) ↦ proof.deferredClaim.bytecodeValue =
    multilinearEval (guestBytecode.map ofK) proof.deferredClaim.bytecodePoint)
  -- The raw signatures and leanPCS opening proofs.
  guard (request.xmssSignatures.all fun ((key, message), σ) ↦ LeanXmss.verify key message σ)
  guard (request.sphincsSignatures.all fun ((key, message), σ) ↦ Sphincs.verify key message σ)
  guard (request.rawLeanPcs.all fun opened ↦ LeanPcs.verify opened.claim opened.openingProof)
  let iv := deployedIv Guest.guestProgram
  let read ← request.children.mapM fun (childClaims, proof) ↦ child iv childClaims proof
  let (hints, deferredClaim) := if read = [] then (⟨[], 0⟩, honestClaim (List.replicate bytecodeVars 0))
    else Guest.Batch.prove bytecodeVars (guestBytecode.map ofK)
      (read.map fun c ↦ ⟨statementDigest iv c.statement, c.freshClaim, c.statement.deferredClaim⟩)
  let statement : NodeStatement := ⟨claims.nodeClaims, deferredClaim⟩
  let witness : NodeWitness := {
    children := read
    xmssSignatures := request.xmssSignatures
    sphincsSignatures := request.sphincsSignatures
    leanPcsClaims := request.rawLeanPcs
    daMatrix := request.blobs.map fun matrix ↦
      (⟨matrix.commitment, LeanDa.membershipChallenge matrix.commitment⟩, matrix.witness)
    batchingHints := hints }
  return (claims, statement, witness)

/-! ## The aggregation -/

/-- **Aggregation**, its proof over `π`: the node `assemble` gives (over Keccak-f), proved by the
guest's prover at the rate `2^-logInvRate`. It returns the claims it publishes and its proof, or
`none` if it refuses the request or cannot prove the node: a child whose proof does not verify fails
in `assemble` or leaves the guest unable to prove, and a proof-of-work search can find no nonce below
`Prover.grindTries`. -/
def aggregateWith {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (request : Request) :
    m (Option (AggregateClaims × AggregateProof)) := do
  let some (claims, statement, witness) := assemble request | return none
  let some proof ← Guest.guestProve (m := m) π Guest.guestProgram statement witness
    request.logInvRate | return none
  return some (claims, ⟨statement.deferredClaim, proof⟩)

/-- Aggregation, over Keccak-f. -/
def aggregate (request : Request) : Option (AggregateClaims × AggregateProof) :=
  Id.run (aggregateWith (m := Id) keccakF1600 request)

end LeanVM.Aggregate

end

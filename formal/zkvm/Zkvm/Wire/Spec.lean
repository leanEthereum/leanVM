/-
  Zkvm.Wire.Spec

  The proof's wire encoding, the shared interface of its proofs: the decoding with a hash of its
  own (`fromBytesWithHash`), the pruned form of a phase (`prunePhase`), and the statements the wire
  modules prove, about the proofs that survive their encoding (`WireDecodable`,
  `Zkvm/Statement/Wire.lean`).
-/

module

public import Common.Statement.Field
public import Common.Statement.Keccak
public import Iop.Statement.Verifier.Program
public import Zkvm.Statement.Wire
public import Zkvm.Wire.Encoding

/-!
# The wire encoding: definitions and statements for the proofs

The decoding `Proof.fromBytes π` (`Zkvm.Wire.Encoding`) hashes with
`keccak256With π`; `fromBytesWithHash H` is the same with any hash `H : Bytes → m Digest256`
(`fromBytes_eq_withHash`), the form the proofs reason in (as `Snark.Sponge.WithHash` is for the
verifier). The encoding `Proof.toBytes` (`Zkvm.Wire.Encoding`) hashes nothing.

The round trip holds for a proof whose every phase is what one Merkle tree over a hash `h` opens
(`WireDecodable h`, `Zkvm/Statement/Wire.lean`).

The pruning idea and its formalization on leanerVM's main branch are scaraven's
(https://github.com/scaraven).
-/

@[expose] public section

namespace LeanVM.Wire

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile Iop

/-! ## Decoding with a hash of its own -/

section WithHash

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest256)

/-- `climbLevel` with the hash `H`. -/
def climbLevelWithHash (nodes carried : List (ℕ × Digest256)) :
    m (List (ℕ × Digest256) × List (ℕ × Digest256)) := do
  let siblingOf (node : ℕ) : Digest256 :=
    ((nodes.lookup (node ^^^ 1)).orElse fun _ ↦ carried.lookup node).getD default
  let firstChildren := nodes.filter fun (node, _) ↦ node % 2 = 0 ∨ (node ^^^ 1) ∉ nodes.map (·.1)
  let parents ← firstChildren.mapM fun (node, digest) ↦ do
    let (left, right) :=
      if node % 2 = 0 then (digest, siblingOf node) else (siblingOf node, digest)
    let parent ← H (digestBytes left ++ digestBytes right)
    pure (node >>> 1, parent)
  pure (nodes.map fun (node, _) ↦ (node, siblingOf node), parents)

/-- `climbLevels` with the hash `H`. -/
def climbLevelsWithHash : List (List (ℕ × Digest256)) → List (ℕ × Digest256) →
    m (List (List (ℕ × Digest256)))
  | [], _ => pure []
  | carried :: above, nodes => do
    let (siblings, parents) ← climbLevelWithHash H nodes carried
    let rest ← climbLevelsWithHash above parents
    pure (siblings :: rest)

/-- `unprunePhase` with the hash `H`. -/
def unprunePhaseWithHash (phase : PrunedPhase) : m (List Opening) := do
  let leafDigests ← phase.leaves.mapM fun leaf ↦ H (leaf.flatMap K.toBytes)
  let siblings ← climbLevelsWithHash H phase.carried (phase.positions.zip leafDigests)
  pure (phase.queries.map fun query ↦
    ⟨query, ((phase.positions.zip phase.leaves).lookup query).getD [],
      (List.range phase.height).map fun level ↦
        ((siblings.getD level []).lookup (query >>> level)).getD default⟩)

/-- `Proof.fromBytes` with the hash `H`. -/
def fromBytesWithHash (bytes : Bytes) : m (Option Proof) :=
  match readProof bytes with
  | none => pure none
  | some (stream, phases) => do
    let openings ← phases.mapM (unprunePhaseWithHash H)
    pure (some ⟨stream, openings⟩)

end WithHash

/-! ## The pruned form of a phase -/

/-- The pruned form `Prover.phaseToBytes` writes of a phase's paths, as `readPhase` reads it back:
the queries' positions, the first path's height and leaf width, the distinct positions ascending
with the first path's leaf at each, and, level by level, the sibling of each node of
`carriedSiblings` (the first path's through it), keyed by its node. -/
def prunePhase (paths : List Opening) : PrunedPhase :=
  let height := (paths.head?.map fun path ↦ path.path.length).getD 0
  let leafWords := (paths.head?.map fun path ↦ path.leaf.length).getD 0
  let distinct := dedupByKey Opening.leafIndex
    (paths.mergeSort fun a b ↦ a.leafIndex ≤ b.leafIndex)
  let queries := paths.map Opening.leafIndex
  let positions := distinctPositions queries
  ⟨queries, height, leafWords, positions, distinct.map Opening.leaf,
    (List.range height).map fun level ↦
      (carriedSiblings (levelNodes positions level)).map fun node ↦
        (node, ((distinct.find? fun path ↦ path.leafIndex >>> level = node).map
          fun path ↦ path.path.getD level default).getD default)⟩

/-! ## The statements the wire modules prove -/

/-- **The round trip** (`Zkvm.Wire.OneEncoding`): a proof that survives its encoding with `h`
decodes from it, with the hash `h`. -/
def RoundTripStatement : Prop :=
  ∀ (h : Bytes → Digest256) (proof : Proof), WireDecodable h proof →
    fromBytesWithHash (m := Id) h proof.toBytes = some proof

/-- **One encoding** (`Zkvm.Wire.OneEncoding`): bytes that decode, with any hash, to a proof are
that proof's encoding. -/
def OneEncodingStatement : Prop :=
  ∀ (h : Bytes → Digest256) (bytes : Bytes) (proof : Proof),
    fromBytesWithHash (m := Id) h bytes = some proof → proof.toBytes = bytes

end LeanVM.Wire

end

module

public import Common.Statement.Field
public import Common.Statement.Keccak
public import Iop.Statement.Verifier.Program

/-!
# The proofs the wire encoding carries

A proof travels as one byte string, its phases pruned: the queries' positions, the height and the leaf width, the leaf at each distinct position, and the siblings no other path of the phase gives; decoding recomputes the others by hashing. The decoding refuses more than `wireMaxPhases` phases, more than `wireMaxQueries` queries in a phase, a tree higher than `wireMaxHeight` and a leaf wider than `wireMaxLeafWords` words.

`WireDecodable h` is a proof that survives its encoding with the hash `h`: at most `wireMaxPhases` phases and fewer than `2 ^ 32` stream elements, and every phase what one Merkle tree over `h` opens (`PhaseDecodable`): at least one query and at most `wireMaxQueries`; every path of one height at most `wireMaxHeight` and every leaf of one width at most `wireMaxLeafWords`; every position below `2 ^ height`; two paths at one position equal; and the paths agree on the tree: where two paths pass through one node they carry the same sibling there and climb to the same digest (`climbTo`), and a path's sibling at a node another path passes through is that path's digest there.
-/

@[expose] public section

namespace LeanVM.Protocol.Compile

/-- The most phases a decoded proof has. -/
def wireMaxPhases : ℕ := 8

/-- The most queries a decoded phase has. -/
def wireMaxQueries : ℕ := 256

/-- The most words a decoded leaf has. -/
def wireMaxLeafWords : ℕ := 64

/-- The greatest height of a decoded phase's tree. -/
def wireMaxHeight : ℕ := 32

end LeanVM.Protocol.Compile

namespace LeanVM.Wire

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile Iop

/-- The digest a path climbs to at level `level` with the hash `h`: its leaf's at level `0`, then
each parent of the node and the sibling, the position's bit choosing the side. -/
def climbTo (h : Bytes → Digest256) (path : Opening) : ℕ → Digest256
  | 0 => h (path.leaf.flatMap K.toBytes)
  | level + 1 =>
    let node := climbTo h path level
    let sibling := path.path.getD level default
    if (path.leafIndex >>> level) % 2 = 0 then h (digestBytes node ++ digestBytes sibling)
    else h (digestBytes sibling ++ digestBytes node)

/-- **A phase one Merkle tree over `h` opens**, within the decoding's bounds (see the module
docstring). -/
structure PhaseDecodable (h : Bytes → Digest256) (paths : List Opening) (height leafWords : ℕ) :
    Prop where
  nonempty : paths ≠ []
  queries_le : paths.length ≤ wireMaxQueries
  height_le : height ≤ wireMaxHeight
  leafWords_le : leafWords ≤ wireMaxLeafWords
  shape : ∀ path ∈ paths, path.path.length = height ∧ path.leaf.length = leafWords
  position_lt : ∀ path ∈ paths, path.leafIndex < 2 ^ height
  same_position : ∀ a ∈ paths, ∀ b ∈ paths, a.leafIndex = b.leafIndex → a = b
  same_node : ∀ a ∈ paths, ∀ b ∈ paths, ∀ level < height,
    a.leafIndex >>> level = b.leafIndex >>> level →
      climbTo h a level = climbTo h b level ∧ a.path.getD level default = b.path.getD level default
  sibling_node : ∀ a ∈ paths, ∀ b ∈ paths, ∀ level < height,
    (a.leafIndex >>> level) ^^^ 1 = b.leafIndex >>> level →
      a.path.getD level default = climbTo h b level

/-- **A proof that survives its encoding** with the hash `h`: at most `wireMaxPhases` phases, each
one a Merkle tree over `h` opens, and fewer than `2 ^ 32` stream elements. -/
structure WireDecodable (h : Bytes → Digest256) (proof : Proof) : Prop where
  stream_lt : proof.stream.length < 2 ^ 32
  phases_le : proof.openings.length ≤ wireMaxPhases
  phases : ∀ phase ∈ proof.openings, ∃ height leafWords, PhaseDecodable h phase height leafWords

end LeanVM.Wire

end

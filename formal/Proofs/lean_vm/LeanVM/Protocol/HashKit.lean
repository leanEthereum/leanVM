/-
  LeanVM.Protocol.HashKit

  The hash kit of a compiled verifier: the width of its digests, the Merkle tree at that width, and
  how a commitment's root travels in the proof and in the sponge.
-/

module

public import Common.FieldLaws
public import Spec.Verifier.Lib

/-!
# The hash kit

The random-oracle theorem of the compiled verifier (`LeanVM.Protocol.Compile.Rom`) is about a
verifier whose Merkle trees and seed are hashed by one hash with digests of `w` 64-bit words
(`Digest w`). leanVM's is Keccak-256 (`w = 4`, `HashKit.keccak`), leanPCS's SHAKE256-320 (`w = 5`).

* **The tree** (`Merkle`): the statement's tree (`pairUp`, `climbLevels`, `openWith`) at any width,
  with a hash `H : Bytes → m (Digest w)` called on the message: a node's is its two children's
  bytes, `16 w` of them, a leaf's its words' bytes.
* **The kit** (`HashKit w`): the suffix every such message carries in the oracle (`tag`), and a
  commitment's root in the proof and in the sponge: its bytes (`takeRoot`, `rootBytes`) and the two
  scalars it is absorbed as (`scalars`, `ofScalars`).
* **The state of a run** (`RunState w`): the sponge, the bytes not yet read and the roots.
-/

@[expose] public section

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

/-- A digest of `w` 64-bit words: `Digest256` at `w = 4`. -/
abbrev Digest (w : ℕ) : Type := Vector UInt64 w

namespace Merkle

variable {w : ℕ}

/-- The `8 w` bytes of a digest, its words little-endian. -/
def digestBytes (digest : Digest w) : Bytes := digest.toList.flatMap wordBytes

/-- The digest of `8 w` bytes, `w` little-endian words. -/
def digestOfBytes (bytes : Bytes) : Digest w := Vector.ofFn fun i ↦ littleEndianLane bytes i

/-- A digest from the back: the last `8 w` bytes. -/
def takeDigestBack (bytes : Bytes) : Option (Digest w × Bytes) :=
  (takeBytesBack (8 * w) bytes).map fun (digest, rest) ↦ (digestOfBytes digest, rest)

/-- Node `i` beside its sibling: the parent's index, the left node and the right one. -/
def beside (i : ℕ) (node sibling : Digest w) : ℕ × Digest w × Digest w :=
  if i % 2 = 0 then (i / 2, node, sibling) else (i / 2, sibling, node)

/-- One level of an opening's nodes, ascending, each beside its sibling: the next node where it is
the sibling, else a digest read from the back. -/
def pairUp : List (ℕ × Digest w) → Bytes → Option (List (ℕ × Digest w × Digest w) × Bytes)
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

/-- The sibling of node `q` among a level's pairs. -/
def siblingIn (pairs : List (ℕ × Digest w × Digest w)) (q : ℕ) : Digest w :=
  match pairs.find? (·.1 = q / 2) with
  | some (_, l, r) => if q % 2 = 0 then r else l
  | none => default

/-- One query's opening as the verifier rebuilds it: the position, the leaf's words and the
siblings from the leaf up. -/
structure Opening (w : ℕ) where
  leafIndex : ℕ
  leaf : List K
  /-- The siblings from the leaf up. -/
  path : List (Digest w)

section Run

variable {m : Type → Type} [Monad m] (H : Bytes → m (Digest w))

/-- Climb a Merkle path from `node` at position `q`: at each level the position's low bit says
whether `node` is the left child. -/
def climb : Digest w → ℕ → List (Digest w) → m (Digest w)
  | node, _, [] => pure node
  | node, q, s :: ss => do
    let parent ← if q % 2 = 0 then H (digestBytes node ++ digestBytes s)
      else H (digestBytes s ++ digestBytes node)
    climb parent (q / 2) ss

/-- Check one opening against a root of the given shape at position `q`: its leaf's width, its
path's length, and its path's climb from its leaf's digest. -/
def openOne (root : Digest w) (height width q : ℕ) (o : Opening w) : m Bool :=
  if o.leaf.length = width ∧ o.path.length = height then do
    let leafDigest ← H (o.leaf.flatMap K.toBytes)
    let top ← climb H leafDigest q o.path
    pure (decide (top.toList = root.toList))
  else pure false

/-- Climb `height` levels from `nodes`, ascending, reading from the back each sibling no node
gives: every level's pairs, leaves first, and the nodes they reach. -/
def climbLevels : ℕ → List (ℕ × Digest w) → Bytes →
    m (Option (List (List (ℕ × Digest w × Digest w)) × List (ℕ × Digest w) × Bytes))
  | 0, nodes, bytes => pure (some ([], nodes, bytes))
  | height + 1, nodes, bytes => match pairUp nodes bytes with
    | none => pure none
    | some (pairs, bytes) => do
      let up ← pairs.mapM fun (i, l, r) ↦ do
        pure (i, ← H (digestBytes l ++ digestBytes r))
      match ← climbLevels height up bytes with
      | none => pure none
      | some (levels, top, bytes) => pure (some (pairs :: levels, top, bytes))

end Run

end Merkle

/-- **A hash kit** of digests of `w` words: the suffix every tree and seed message carries in the
hash oracle (`tag`), and a commitment's root in the proof and in the sponge. The proof holds a root
as the bytes `rootBytes`, read from the front (`takeRoot`); the sponge absorbs it as the two
scalars `scalars`, which determine it (`ofScalars`). A digest is no wider than the sponge's
capacity. -/
structure HashKit (w : ℕ) where
  /-- The suffix of every tree and seed message in the hash oracle. -/
  tag : Bytes
  /-- A commitment's root from the front of the proof's bytes, and the bytes left. -/
  takeRoot : Bytes → Option (Digest w × Bytes)
  /-- The bytes a root takes in the proof. -/
  rootBytes : Digest w → Bytes
  /-- The number of bytes a root takes in the proof. -/
  rootLength : ℕ
  /-- The two scalars a root is absorbed as. -/
  scalars : Digest w → E × E
  /-- The root two consecutive absorbed scalars encode. -/
  ofScalars : E × E → Digest w
  /-- The scalars of a root encode it. -/
  ofScalars_scalars : ∀ digest, ofScalars (scalars digest) = digest
  /-- A root read leaves a suffix of the bytes, `rootLength` bytes shorter. -/
  takeRoot_eq_some : ∀ {bytes rest : Bytes} {root : Digest w}, takeRoot bytes = some (root, rest) →
    ∃ pre : Bytes, pre.length = rootLength ∧ bytes = pre ++ rest
  /-- A root's bytes are read back. -/
  takeRoot_rootBytes : ∀ (root : Digest w) (rest : Bytes),
    takeRoot (rootBytes root ++ rest) = some (root, rest)
  /-- A root takes `rootLength` bytes. -/
  length_rootBytes : ∀ root, (rootBytes root).length = rootLength
  /-- A root takes at least one byte. -/
  rootLength_pos : 0 < rootLength
  /-- A digest is no wider than the sponge's capacity. -/
  width_le : w ≤ 9

/-- The state of a run at a hash kit: the sponge, the bytes not yet read, and the roots read so
far, each with its tree's height, leaf width and row width. -/
structure RunState (w : ℕ) where
  sponge : Sponge
  /-- The bytes not yet read: absorbed items are read from the front, openings from the back. -/
  proof : Bytes
  roots : List (Digest w × ℕ × ℕ × ℕ)

/-- The state of a stock run without what it recorded. -/
def VerifierProgramState.core (s : VerifierProgramState) : RunState 4 := ⟨s.sponge, s.proof, s.roots⟩

/-- A stock opening as an opening of the tree at any width. -/
def Opening.wide (o : Opening) : Merkle.Opening 4 := ⟨o.leafIndex, o.leaf, o.path⟩

/-- An opening of the tree of four-word digests as a stock opening. -/
def Merkle.Opening.stock (o : Merkle.Opening 4) : Compile.Opening :=
  ⟨o.leafIndex, o.leaf, o.path⟩

@[simp] theorem Opening.stock_wide (o : Opening) : o.wide.stock = o := rfl

@[simp] theorem Merkle.Opening.wide_stock (o : Merkle.Opening 4) : o.stock.wide = o := rfl

end LeanVM.Protocol.Compile

end

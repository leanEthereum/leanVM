/-
  LeanVM.Protocol.Merkle

  The steps of an opening's reading that hash nothing, in a tree of digests of any number of words:
  Keccak-256's at four, SHAKE256-320's at five.
-/

module

public import Common.FieldLaws
public import Spec.Verifier.Transcript

/-!
# A tree of digests of any width

The statement reads an opening in leanVM's tree of Keccak-256 (`pairUp`, `siblingIn`,
`takeDigestBack`, `beside`, `digestBytes`) and in leanPCS's tree of SHAKE256-320, whose definitions
are the same but for the words of a digest. `Merkle.pairUp`, `Merkle.siblingIn`,
`Merkle.takeDigestBack`, `Merkle.beside` and `Merkle.digestBytes` are those definitions for a digest
of `w` words (`Digest w`). The proofs' forms of the reader are written on them
(`LeanVM.Protocol.RunWithHash`), so a fact about a level of an opening is stated once, for every
width. leanVM's definitions are these at four words (`pairUp_eq_merkle`, `siblingIn_eq_merkle`,
`takeDigestBack_eq_merkle`, `digestBytes_eq_merkle`), and leanPCS's at five
(`LeanVM.Protocol.LeanPcs.RunWithHash`).
-/

@[expose] public section

namespace LeanVM.Protocol.Compile

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

/-- A digest of `w` words: Keccak-256's has four (`Digest256`), SHAKE256-320's five. -/
abbrev Digest (w : ℕ) : Type := Vector UInt64 w

namespace Merkle

variable {w : ℕ}

/-- The bytes of a digest: its words, little-endian. -/
def digestBytes (digest : Digest w) : Bytes := digest.toList.flatMap wordBytes

/-- A digest from the back: the last `8 w` bytes, its words little-endian. -/
def takeDigestBack (bytes : Bytes) : Option (Digest w × Bytes) :=
  (takeBytesBack (8 * w) bytes).map fun (d, rest) ↦ (Vector.ofFn fun i ↦ littleEndianLane d i, rest)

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

end Merkle

/-! ## Keccak-256's tree is the tree of four words -/

theorem digestBytes_eq_merkle (digest : Digest256) :
    digestBytes digest = Merkle.digestBytes digest := rfl

theorem takeDigestBack_eq_merkle (bytes : Bytes) :
    takeDigestBack bytes = Merkle.takeDigestBack bytes := by
  unfold takeDigestBack Merkle.takeDigestBack
  refine congrArg (fun f ↦ (takeBytesBack 32 bytes).map f) (funext fun (d, rest) ↦ ?_)
  refine congrArg (·, rest) (Vector.ext fun i hi ↦ ?_)
  rw [Vector.getElem_ofFn]
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

theorem siblingIn_eq_merkle (pairs : List (ℕ × Digest256 × Digest256)) (q : ℕ) :
    siblingIn pairs q = Merkle.siblingIn pairs q := by
  unfold siblingIn Merkle.siblingIn
  generalize List.find? _ pairs = o
  rcases o with _ | ⟨_, l, r⟩ <;> rfl

theorem pairUp_eq_merkle : ∀ (nodes : List (ℕ × Digest256)) (bytes : Bytes),
    pairUp nodes bytes = Merkle.pairUp nodes bytes
  | [], bytes => by rw [pairUp, Merkle.pairUp]
  | [(i, node)], bytes => by
    rw [pairUp, Merkle.pairUp, takeDigestBack_eq_merkle]
    rfl
  | (i, node) :: (j, next) :: rest, bytes => by
    rw [pairUp, Merkle.pairUp, pairUp_eq_merkle rest bytes,
      funext fun b ↦ pairUp_eq_merkle ((j, next) :: rest) b, takeDigestBack_eq_merkle]
    rfl
termination_by nodes => nodes.length

end LeanVM.Protocol.Compile

end

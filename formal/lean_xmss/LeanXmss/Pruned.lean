module

public import Statement.LeanXmss

/-!
# Packed leanXMSS keys for a contiguous leaf range

The range is encoded in the SHAKE256 derivation of the public parameter and signing PRF key.
Subtrees disjoint from the range are represented by the first 18 bytes of the surrogate's
addressed SHAKE256 output. Verification uses the ordinary packed public-key and signature bytes.
-/

@[expose] public section

namespace LeanXmss.Pruned

open HashSig HashSig.OverPermutation Verification KeyGenerationAndSigning
open LeanVM.Semantics (KeccakState)

/-! ## The pruned key -/

/-- The first leaf index of the key over every leaf. -/
def fullFirst : LeafIndex := ⟨0, by decide⟩

/-- The last leaf index of the key over every leaf. -/
def fullLast : LeafIndex := ⟨lifetime - 1, by decide⟩

/-- Node `j` of level `level` is real when a leaf of `[first, last]` is under it. -/
abbrev IsReal (first last : LeafIndex) (level j : Nat) : Prop :=
  first.val / 2 ^ level ≤ j ∧ j ≤ last.val / 2 ^ level

/-- The parent of a real node is real. -/
theorem isReal_parent {first last : LeafIndex} (l j : Nat) (hj : IsReal first last l j) :
    IsReal first last (l+1) (j/2) := by
  rcases hj with ⟨lo,hi⟩
  change first.val / 2^(l+1) ≤ j/2 ∧ j/2 ≤ last.val / 2^(l+1)
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  exact ⟨Nat.div_le_div_right lo, Nat.div_le_div_right hi⟩

/-- A range tree evaluates the leaf and parent operations only at real positions. Evaluating
a surrogate terminates that subtree. The parent receives its level and index. -/
def rangeTree {m : Type → Type} [Monad m] (first last : LeafIndex) (leaf : Nat → m Digest)
    (parent : Nat → Nat → Digest → Digest → m Digest) (missing : Nat → Nat → m Digest) :
    Nat → Nat → m Digest
  | 0, j => if IsReal first last 0 j then leaf j else missing 0 j
  | l + 1, j => if IsReal first last (l + 1) j then do
      let left ← rangeTree first last leaf parent missing l (2 * j)
      let right ← rangeTree first last leaf parent missing l (2 * j + 1)
      parent (l + 1) j left right
    else missing (l + 1) j

/-- A map preserving the two child binds commutes with range-tree evaluation whenever
it commutes with the leaf, parent and surrogate operations. -/
theorem rangeTree_map {m n : Type → Type} [Monad m] [Monad n] (φ : m Digest → n Digest)
    (bind_map : ∀ (x : m Digest) (f : Digest → m Digest), φ (x >>= f) = (φ x >>= fun y => φ (f y)))
    {first last : LeafIndex} {a : Nat → m Digest} {b : Nat → n Digest}
    {u : Nat → Nat → Digest → Digest → m Digest} {v : Nat → Nat → Digest → Digest → n Digest}
    {c : Nat → Nat → m Digest} {d : Nat → Nat → n Digest}
    (leaf : ∀ j, φ (a j) = b j) (parent : ∀ l j x y, φ (u l j x y) = v l j x y)
    (missing : ∀ l j, φ (c l j) = d l j) (l j : Nat) :
    φ (rangeTree first last a u c l j) = rangeTree first last b v d l j := by
  induction l generalizing j with
  | zero =>
    simp only [rangeTree]
    split
    · exact leaf _
    · exact missing _ _
  | succ l ih =>
    simp only [rangeTree]
    split
    · simp only [bind_map, ih, parent]
    · exact missing _ _

section Algorithms

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- SHAKE input that binds the public parameter and signing PRF key to this range. -/
def rangeKeyInput (sk : SecretKey) (first last : LeafIndex) : HashInput :=
  let tag := [0x6c, 0x65, 0x61, 0x6e, 0x58, 0x4d, 0x53, 0x53, 0, 0] ++
    bigEndianBytes 4 (BitVec.ofNat 32 first.val) ++ bigEndianBytes 4 (BitVec.ofNat 32 last.val)
  tag ++ addressBytes (keygenDomainFields .keys) ++ sk.bytes.toList

/-- The public parameter and signing PRF key for the inclusive leaf range. -/
def deriveRangeKeys (sk : SecretKey)
    (first last : LeafIndex) : m (PublicParameter × List UInt8) := do
  let bytes ← shake256 π (rangeKeyInput sk first last) (18 + prfKeyByteCount)
  return (ofLittleEndianBytes 18 (bytes.take 18), bytes.drop 18)

/-- The digest of an absent subtree, derived at its level and index with address type eight. -/
def surrogate (parameter : PublicParameter) (sk : SecretKey) (level j : Nat) : m Digest := do
  let bytes ← shake256 π (thInput parameter (addressFields 8 0 level j) sk.bytes.toList) 18
  return ofLittleEndianBytes 18 bytes

/-- Leaf `nodeIndex` of the tree: the leaf hash of its one-time public key. -/
def leafNode (parameter : PublicParameter) (seed : SecretKey) (nodeIndex : Nat) : m Digest := do
  let key : LeafIndex := ⟨nodeIndex % lifetime, Nat.mod_lt _ (by decide)⟩
  leafHash π parameter key (← oneTimePublicKey π parameter key seed)

/-- Node `j` of `level` of the key over `[first, last]`: real nodes as `treeNode` builds them,
surrogates elsewhere. -/
def prunedNode (parameter : PublicParameter) (seed : SecretKey) (first last : LeafIndex) :
    Nat → Nat → m Digest :=
  rangeTree first last (leafNode π parameter seed)
    (fun l j x y => tweakableHash π parameter (.node l j) (nodePayload x y))
    (surrogate π parameter seed)

/-- The range tree at a leaf position. -/
theorem prunedNode_zero (parameter : PublicParameter) (seed : SecretKey) (first last : LeafIndex)
    (j : Nat) :
    prunedNode π parameter seed first last 0 j =
    if IsReal first last 0 j then leafNode π parameter seed j
      else surrogate π parameter seed 0 j := rfl

/-- The range tree at a parent position. -/
theorem prunedNode_succ (parameter : PublicParameter) (seed : SecretKey) (first last : LeafIndex)
    (l j : Nat) :
    prunedNode π parameter seed first last (l + 1) j =
    if IsReal first last (l + 1) j then do
        let left ← prunedNode π parameter seed first last l (2 * j)
        let right ← prunedNode π parameter seed first last l (2 * j + 1)
        tweakableHash π parameter (.node (l + 1) j) (nodePayload left right)
      else surrogate π parameter seed (l + 1) j := rfl

/-- The path of key `key` in the key over `[first, last]`. -/
def prunedPath (parameter : PublicParameter) (seed : SecretKey) (first last key : LeafIndex) :
    m (Fin logLifetime → Digest) :=
  sequenceFin fun level =>
    prunedNode π parameter seed first last level.val (Nat.xor (key.val / 2 ^ level.val) 1)

/-- The public key's fields for the secret key over `[first, last]`. -/
def prunedKeygenFields (secretKey : SecretKey) (first last : LeafIndex) : m PublicKeyFields := do
  let (parameter, _) ← deriveRangeKeys π secretKey first last
  let root ← prunedNode π parameter secretKey first last logLifetime 0
  return ⟨root, parameter⟩

/-- The public key for the secret key over `[first, last]`. -/
def prunedKeygen (secretKey : SecretKey) (first last : LeafIndex) : m PublicKey :=
  PublicKeyFields.toPublicKey <$> prunedKeygenFields π secretKey first last

/-- A successful search supplies the openings and the path to the range key's root. -/
def prunedSignWithKeys (sk : SecretKey) (parameter : PublicParameter) (prfKey : List UInt8)
    (root : Digest) (first last leafIndex : LeafIndex) (message : Message) :
    m (Option SignatureFields) := do
  let some (randomizer, values) ← otsSign π parameter prfKey root leafIndex sk message | return none
  let path ← prunedPath π parameter sk first last leafIndex
  return some ⟨leafIndex, randomizer, values, path⟩

/-- The signer answers an out-of-range request with no signature. -/
def prunedSignFields (sk : SecretKey) (first last leafIndex : LeafIndex)
    (message : Message) : m (Option SignatureFields) :=
  if first.val ≤ leafIndex.val ∧ leafIndex.val ≤ last.val then do
    let (parameter, prfKey) ← deriveRangeKeys π sk first last
    let root ← prunedNode π parameter sk first last logLifetime 0
    prunedSignWithKeys π sk parameter prfKey root first last leafIndex message
  else pure none

/-- The signature of `message` at `leafIndex` with the key over `[first, last]`. -/
def prunedSign (secretKey : SecretKey) (first last leafIndex : LeafIndex) (message : Message) :
    m (Option Signature) :=
  Option.map SignatureFields.toSignature <$>
      prunedSignFields π secretKey first last leafIndex message

end Algorithms

end LeanXmss.Pruned

end

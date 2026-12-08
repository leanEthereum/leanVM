module

public import LeanXmss.Codec

/-!
# leanXMSS's pruned keys

A pruned key covers the leaf indices `[first, last]` only (`doc/lean_xmss`, "Pruned keys"). Its
public parameter commits to the range, `P = Th(0, A_param, S || LE_32(first) || LE_32(last))`
(`publicParameterFor`). Node `j` of level `l` is real when a leaf of the range is under it
(`IsReal`), the hash of its two children as in the specification's tree, and otherwise a surrogate,
`Th(P, A_sur(l, j), S)` (`prunedNode`). The key signs at the leaf indices of its range, and
verification is the specification's. These definitions are outside the statement:
`LeanXmss.Tests.PrunedKeys` pins their public keys to those of an independent Python implementation
of `doc/lean_xmss`, which the Rust's tests pin too, and `prunedKeygen_full` and
`prunedSign_full` (`LeanXmss/PrunedCorrectness.lean`) equate the key over every leaf with the
statement's.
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

section Algorithms

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- The public parameter of the key of the scheme seed `S` over `[first, last]`:
`Th(0^128, A_param, S || LE_32(first) || LE_32(last))`. -/
def publicParameterFor (seed : HashOutput) (first last : LeafIndex) : m PublicParameter :=
  th π 0 (keygenDomainFields .parameter)
    (littleEndianBytes 32 seed ++ littleEndianBytes 4 (BitVec.ofNat 32 first.val) ++
      littleEndianBytes 4 (BitVec.ofNat 32 last.val))

/-- The surrogate of node `j` of `level`, `Th(P, A_sur(level, j), S)` (type `6`). -/
def surrogate (parameter : PublicParameter) (seed : HashOutput) (level j : Nat) : m Digest :=
  th π parameter (tweakFields 6 0 level j) (littleEndianBytes 32 seed)

/-- Leaf `nodeIndex` of the tree: the leaf hash of its one-time public key. -/
def leafNode (parameter : PublicParameter) (seed : HashOutput) (nodeIndex : Nat) : m Digest := do
  let key : LeafIndex := ⟨nodeIndex % lifetime, Nat.mod_lt _ (by decide)⟩
  leafHash π parameter key (← oneTimePublicKey π parameter key seed)

/-- Node `j` of `level` of the key over `[first, last]`: real nodes as `treeNode` builds them,
surrogates elsewhere. -/
def prunedNode (parameter : PublicParameter) (seed : HashOutput) (first last : LeafIndex) :
    Nat → Nat → m Digest
  | 0, j => if IsReal first last 0 j then leafNode π parameter seed j
      else surrogate π parameter seed 0 j
  | l + 1, j => if IsReal first last (l + 1) j then do
        let left ← prunedNode parameter seed first last l (2 * j)
        let right ← prunedNode parameter seed first last l (2 * j + 1)
        tweakableHash π parameter (.node (l + 1) j) (nodePayload left right)
      else surrogate π parameter seed (l + 1) j

/-- The path of key `key` in the key over `[first, last]`. -/
def prunedPath (parameter : PublicParameter) (seed : HashOutput) (first last key : LeafIndex) :
    m (Fin logLifetime → Digest) :=
  sequenceFin fun level =>
    prunedNode π parameter seed first last level.val (Nat.xor (key.val / 2 ^ level.val) 1)

/-- The public key's fields of the key of `S_0` over `[first, last]`. -/
def prunedKeygenFields (secretKey : SecretKey) (first last : LeafIndex) : m PublicKeyFields := do
  let seed ← schemeSeedOf π secretKey
  let parameter ← publicParameterFor π seed first last
  let root ← prunedNode π parameter seed first last logLifetime 0
  return ⟨root, parameter⟩

/-- The public key of the key of `S_0` over `[first, last]`. -/
def prunedKeygen (secretKey : SecretKey) (first last : LeafIndex) : m PublicKey :=
  PublicKeyFields.toPublicKey <$> prunedKeygenFields π secretKey first last

/-- `signWithSchemeSeed` with the path in the key over `[first, last]`. -/
def prunedSignWithSchemeSeed (seed : HashOutput) (parameter : PublicParameter)
    (first last leafIndex : LeafIndex) (message : Message) : m (Option SignatureFields) := do
  let some (randomizer, values) ← otsSign π parameter leafIndex seed message | return none
  let path ← prunedPath π parameter seed first last leafIndex
  return some ⟨leafIndex, randomizer, values, path⟩

/-- Signing at `leafIndex` with the key over `[first, last]`: nothing outside the range, which the
key does not sign. -/
def prunedSignFields (secretKey : SecretKey) (first last leafIndex : LeafIndex)
    (message : Message) : m (Option SignatureFields) :=
  if first.val ≤ leafIndex.val ∧ leafIndex.val ≤ last.val then do
    let seed ← schemeSeedOf π secretKey
    let parameter ← publicParameterFor π seed first last
    prunedSignWithSchemeSeed π seed parameter first last leafIndex message
  else pure none

/-- The signature of `message` at `leafIndex` with the key over `[first, last]`. -/
def prunedSign (secretKey : SecretKey) (first last leafIndex : LeafIndex) (message : Message) :
    m (Option Signature) :=
  Option.map SignatureFields.toSignature <$> prunedSignFields π secretKey first last leafIndex message

end Algorithms

end LeanXmss.Pruned

end

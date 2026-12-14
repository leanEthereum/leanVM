module

public import Spec.LeanSphincs
public import Common.LeanXmss.Fields

/-!
# leanSPHINCS's verifier over a permutation

The statement's leanSPHINCS verifier (`Spec/LeanSphincs.lean`, `Sphincs.verify`) hashes with
Keccak-256. The guest's proofs read it in this form: every routine over a permutation `π` of the
Keccak state in any monad (`Sphincs.OverPermutation`), so that a rewrite through a hash never
evaluates Keccak-f, and `Sphincs.OverPermutation.verifyWithKeccak` at Keccak-f[1600] in `Id`.
`Common.LeanSphincs.Bridge` proves it the statement's verifier
(`Sphincs.verify_eq_verifyWithKeccak`).
-/

@[expose] public section

namespace Sphincs

/-- The public key whose bytes are `bytes`, zeros past their end. -/
def PublicKey.ofBytes (bytes : List UInt8) : PublicKey :=
  ⟨Vector.ofFn fun i ↦ bytes.getD i 0⟩

/-- The signature whose bytes are `bytes`, zeros past their end. -/
def Signature.ofBytes (bytes : List UInt8) : Signature :=
  ⟨Vector.ofFn fun i ↦ bytes.getD i 0⟩

namespace OverPermutation

open HashSig (HashInput Message bigEndian address)
open LeanVM.Semantics (KeccakState)

def valueBytes : Nat := 18

/-- FIPS 205's pure framing of a message under the context: `0x00 ‖ len(ctx) ‖ ctx`, the bytes
before the message in `M'`. -/
def messageFrame : HashInput := [0x00, contextString.length.toUInt8] ++ contextString

/-! ### Address types: `0` to `6` are FIPS 205's -/

namespace AddressType

/-- `WOTS_HASH`: a step of a chain. -/
def chain : Nat := 0
/-- `WOTS_PK`: a WOTS+C key's leaf, the hash of its chain ends. -/
def wotsPublicKey : Nat := 1
/-- `TREE`: a node of a tree of the hypertree. -/
def tree : Nat := 2
/-- `FORS_TREE`: a leaf or a node of a FORS tree. -/
def forsTree : Nat := 3
/-- `FORS_ROOTS`: the FORS key, the hash of the roots. -/
def forsRoots : Nat := 4
/-- `WOTS_PRF`: the starts of a WOTS+C key's chains. -/
def wotsPrf : Nat := 5
/-- `FORS_PRF`: the secrets of a FORS tree's leaves. -/
def forsPrf : Nat := 6
/-- A WOTS+C encoding. -/
def encoding : Nat := 7
/-- The surrogates of the top tree above its kept part. -/
def surrogate : Nat := 8
/-- The derivation of `P` and `SK.prf`. -/
def keys : Nat := 9

end AddressType

/-! ### Bytes -/

/-- The number of a byte string, big-endian (FIPS 205's `toInt`). -/
def toNat (x : HashInput) : Nat := x.foldl (fun value byte ↦ 256 * value + byte.toNat) 0

/-- `x` cut into chunks of `size > 0` bytes, the last one shorter if `size` does not divide its
length: chunk `i` is bytes `size i` to `size i + size - 1`. -/
def chunks (x : HashInput) (size : Nat) : List HashInput :=
  (List.range ((x.length + size - 1) / size)).map fun i ↦ (x.drop (size * i)).take size

/-! ### The algorithms, over a permutation `π` of the Keccak state in any monad -/

section Algorithms

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **Keccak-256** over `π`: the 32 bytes of the digest. -/
def keccak (data : HashInput) : m HashInput :=
  LeanVM.Protocol.KeccakHash.digestBytes <$> LeanVM.Protocol.KeccakHash.keccak256With π data

/-- `Th(P, ADRS, x)`: the first `n` bytes of Keccak-256 of `P ‖ ADRS ‖ x`. -/
def tweakableHash (P address x : HashInput) : m HashInput :=
  (·.take valueBytes) <$> keccak π (P ++ address ++ x)

/-- The root a leaf's value and its path reach: the sibling at height `z` first, the node at height
`z + 1` hashing its children in index order. -/
def climb (node : Nat → Nat → HashInput → m HashInput) (value : HashInput) (index : Nat)
    (path : List HashInput) : m HashInput :=
  path.zipIdx.foldlM (fun value (sibling, z) ↦
    node (z + 1) (index / 2 ^ (z + 1))
      (if index / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) value

/-- Node `i` at height `z` of tree `tree` of layer `layer`. -/
def treeNode (P : HashInput) (layer tree : Nat) : Nat → Nat → HashInput → m HashInput :=
  fun z i x ↦ tweakableHash π P (address layer tree AddressType.tree 0 z i) x

/-! #### WOTS+C: a key of `v` chains, at `(layer, tree, leaf)` -/

/-- Chain `i` of the key from position `start` to `stop`: the step leaving position `j` hashes at
the address carrying the chain `i` and the position `j`. -/
def chain (P : HashInput) (layer tree leaf i : Nat) (value : HashInput) (start stop : Nat) :
    m HashInput :=
  (List.range' start (stop - start)).foldlM
    (fun value j ↦ tweakableHash π P (address layer tree AddressType.chain leaf i j) value) value

/-- The `v` digits of what the key signs under a counter, 4 bits each, the most significant first,
of Keccak-256 of `P ‖ ADRS ‖ M ‖ counter`. -/
def digits (P : HashInput) (layer tree leaf : Nat) (M counter : HashInput) : m (List Nat) := do
  let h ← toNat <$> keccak π (P ++ address layer tree AddressType.encoding leaf ++ M ++ counter)
  pure ((List.range chainCount).map fun i ↦ h / 2 ^ (256 - 4 * (i + 1)) % 16)

/-- The leaf a WOTS+C signature of `M` reaches, or nothing if its counter does not encode `M`. -/
def wotsPublicKeyFromSignature (P : HashInput) (layer tree leaf : Nat) (M sig : HashInput) :
    m (Option HashInput) := do
  let x ← digits π P layer tree leaf M (sig.take 4)
  if x.sum ≠ targetSum then pure none else do
    let ends ← (chunks (sig.drop 4) valueBytes).zipIdx.mapM fun (value, i) ↦
      chain π P layer tree leaf i value (x.getD i 0) (chainLength - 1)
    some <$> tweakableHash π P (address layer tree AddressType.wotsPublicKey leaf) ends.flatten

/-! #### FORS: `k` trees of `2^a` secrets under the leaf `(tree, leaf)` of the bottom layer -/

/-- Node `i` at height `z` of FORS tree `c`, height `0` its leaves: the height in `word2`, the
node's index among the instance's nodes of its height, `2^(a - z) c + i`, in `word3`. -/
def forsNode (P : HashInput) (tree leaf c : Nat) : Nat → Nat → HashInput → m HashInput :=
  fun z i x ↦ tweakableHash π P
    (address 0 tree AddressType.forsTree leaf z (c * 2 ^ (forsTreeHeight - z) + i)) x

/-- The FORS key a FORS signature reaches at the leaf indices. -/
def forsPublicKeyFromSignature (P : HashInput) (tree leaf : Nat) (indices : List Nat)
    (sig : HashInput) : m HashInput := do
  let roots ← (indices.zip (chunks sig ((forsTreeHeight + 1) * valueBytes))).zipIdx.mapM
    fun ((s, opening), c) ↦ do
      let node := forsNode π P tree leaf c
      let leafHash ← node 0 s (opening.take valueBytes)
      climb node leafHash s (chunks (opening.drop valueBytes) valueBytes)
  tweakableHash π P (address 0 tree AddressType.forsRoots leaf) roots.flatten

/-! #### The message digest: FIPS 205's `H_msg`, one call -/

/-- **`R ‖ P ‖ root ‖ M'`**, the 132 bytes the digest hashes, `M'` the framed message. -/
def messageDigestInput (R P root message : HashInput) : HashInput :=
  R ++ P ++ root ++ messageFrame ++ message

/-- The index of the bottom leaf (28 bits: the tree's 23, then the leaf's 5) and the `k` FORS leaf
indices of the digest of `message`: its first 20 bytes are the indices, `a` bits each, the most
significant first; then bytes 20 to 22 and byte 23 give the tree and the leaf, big-endian, as FIPS
205's Algorithm 19 reads them. -/
def messageDigest (R P root message : HashInput) : m (Nat × List Nat) := do
  let d ← keccak π (messageDigestInput R P root message)
  let bits := toNat (d.take 20)
  let index := toNat ((d.drop 20).take 3) % 2 ^ 23 * 2 ^ 5 + (d.getD 23 0).toNat % 2 ^ 5
  pure (index, (List.range forsTreeCount).map fun c ↦
    bits / 2 ^ (160 - forsTreeHeight * (c + 1)) % 2 ^ forsTreeHeight)

end Algorithms

section Algorithms

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

def verifyLayer (P : HashInput) (index layer : Nat) (M sig : HashInput) : m (Option HashInput) := do
  let (tree, leaf) := position index layer
  let some pk ← wotsPublicKeyFromSignature π P layer tree leaf M
      (sig.take (4 + chainCount * valueBytes))
    | pure none
  some <$> climb (treeNode π P layer tree) pk leaf
    (chunks (sig.drop (4 + chainCount * valueBytes)) valueBytes)

/-- Verification on bytes: the lengths, the digest, the FORS key, then the layers from the bottom
up, and the top layer's root compared with the public key's. -/
def verifyBytes (pk message sig : HashInput) : m Bool := do
  if pk.length ≠ 2 * valueBytes ∨ message.length ≠ 36 ∨ sig.length ≠ signatureByteCount then
    pure false
  else do
    let P := pk.take valueBytes
    let root := pk.drop valueBytes
    let lower := 4 + chainCount * valueBytes + 5 * valueBytes
    let (index, indices) ← messageDigest π (sig.take valueBytes) P root message
    let (tree, leaf) := position index 0
    let M ← forsPublicKeyFromSignature π P tree leaf indices
      ((sig.drop valueBytes).take (forsTreeCount * (forsTreeHeight + 1) * valueBytes))
    let s0 := sig.drop (valueBytes + forsTreeCount * (forsTreeHeight + 1) * valueBytes)
    let some M ← verifyLayer π P index 0 M (s0.take lower) | pure false
    let s1 := s0.drop lower
    let some M ← verifyLayer π P index 1 M (s1.take lower) | pure false
    let s2 := s1.drop lower
    let some M ← verifyLayer π P index 2 M s2 | pure false
    pure (M == root)

/-- **`Ver(pk, m, σ)`**: `verifyBytes` on the bytes of the key, the message and the signature. -/
def verify (publicKey : PublicKey) (message : Message) (signature : Signature) : m Bool :=
  verifyBytes π publicKey.bytes.toList message.bytes.toList signature.bytes.toList

end Algorithms

/-- **leanSPHINCS verification as deployed**: over Keccak-f[1600], the hash Keccak-256. -/
def verifyWithKeccak (publicKey : PublicKey) (message : Message) (signature : Signature) : Bool :=
  Id.run (verify (m := Id) LeanVM.Semantics.keccakF1600 publicKey message signature)

end OverPermutation

end Sphincs

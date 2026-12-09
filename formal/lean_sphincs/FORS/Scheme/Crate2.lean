module

public import FORS.Scheme.RandomOracle
public import Common.Defs
public import Common.TwoHash.Scheme
public import Common.TwoHash.TwoOracles

/-!
# The crate's key generation and signer with SHAKE256 secrets

The crate (`crates/lean_sphincs`) derives `PK.seed ‖ SK.prf` and every secret with SHAKE256 and
hashes everything else with Keccak-256 (`Statement/LeanSphincs.lean`, `KeyGenerationAndSigning`).
Here the same algorithms over two hash oracles (`Common.TwoHash.TwoHashSpec`): `.inl x` Keccak-256
of `x`, `.inr (x, k)` SHAKE256 of `x` read as a call of kind `k` (`XofKind`) reads it, one long
answer per input (`XofAnswer`, `xofReading`).

* the key derivation: one SHAKE256 call on `leanSPHINCS ‖ 0^6 ‖ h_top ‖ ADRS_keys ‖ SK.seed`,
  read to `18 + 32` bytes (`expandKey`);
* the chain starts of a one-time key and the leaf secrets of a FORS tree: one SHAKE256 call each,
  on `PK.seed ‖ ADRS ‖ SK.seed` at the key's `WOTS_PRF` address and at the tree's `FORS_PRF`
  address, read to `18` bytes a secret (`otsSecrets`, `forsSecrets`); these inputs are FORS's
  `keygenHashInput` at the first chain and at the first leaf (`otsInput`, `forsInput`);
* everything else as `FORS.Crate`, FORS's computations of Keccak-256 lifted to the two hashes
  (`liftH`), and FORS's verifier (`scheme`).
-/

@[expose] public section

open OracleComp OracleSpec

namespace FORS.Crate2

variable [Params]

open Concrete

/-! ### The SHAKE256 oracle -/

/-- What a SHAKE256 call derives: the key (`PK.seed ‖ SK.prf`), a one-time key's chain starts, a
FORS tree's leaf secrets. -/
inductive XofKind where
  | keys
  | oneTimeKey
  | forsTree
deriving DecidableEq

/-- The bytes a call of each kind reads: `18 + 32`, `18 v`, `18 · 2^a`. -/
def xofLength : XofKind → Nat
  | .keys => 18 + 32
  | .oneTimeKey => 18 * numChains
  | .forsTree => 18 * 2 ^ forsHeight

/-- The bytes of the oracle's long answer, at least what every kind reads. -/
def xofLongBytes : Nat := 18 + 32 + 18 * numChains + 18 * 2 ^ forsHeight

/-- The 136-byte blocks of the long answer. -/
def xofBlocks : Nat := xofLongBytes / 136 + 1

/-- The SHAKE256 oracle's answer: `xofLongBytes` bytes. -/
abbrev XofAnswer := Vector UInt8 xofLongBytes

/-- Bytes as an answer, zeros past their end. -/
def xofPad (bytes : List UInt8) : XofAnswer := Vector.ofFn fun i => bytes.getD i.val 0

/-- What a call of kind `k` keeps of a long answer: its first `xofLength k` bytes. -/
def xofCut (k : XofKind) (answer : XofAnswer) : XofAnswer :=
  xofPad (answer.toList.take (xofLength k))

theorem xofLength_le (k : XofKind) : xofLength k ≤ xofLongBytes := by
  cases k <;> simp only [xofLength, xofLongBytes] <;> omega

/-- **The reading of the SHAKE256 oracle** at rate `136`: a call of kind `k` reads the first
`xofLength k` bytes, zero-padded. -/
def xofReading : Common.TwoHash.XofReading XofAnswer XofKind 136 xofBlocks xofLongBytes where
  e₂ := Equiv.refl _
  len := xofLength
  cut := xofCut
  rd _ := xofPad
  len_le := xofLength_le
  le_blocks := by unfold xofBlocks; omega
  rate_pos := by decide
  long_pos := by unfold xofLongBytes; omega
  cut_eq _ _ := rfl

/-- Keccak-256's digest bytes as the model's hash output. -/
abbrev keccakEquiv : Common.DigestBytes ≃ HashOutput := Common.SufCma.digestBytesEquivBitVec

/-- **The two hashes**: Keccak-256 answered in `HashOutput`, SHAKE256 in `XofAnswer`. -/
abbrev Spec2 := Common.TwoHash.TwoHashSpec HashOutput XofAnswer XofKind

/-- Keccak-256 as the first of the two hashes. -/
def keccakQuery : QueryImpl HashSpec (OracleComp Spec2) := fun input => liftM ((Spec2).query (.inl input))

/-- A computation of FORS's hash, its queries asked of Keccak-256. -/
def liftH {α : Type} (computation : OracleComp HashSpec α) : OracleComp Spec2 α :=
  simulateQ keccakQuery computation

/-- The bytes a call of kind `k` reads off an answer: its first `xofLength k`. -/
def xofTake (k : XofKind) (answer : XofAnswer) : List UInt8 := answer.toList.take (xofLength k)

/-- A SHAKE256 query of kind `k`: the first `xofLength k` bytes of the long answer. -/
def xofBytes (input : HashInput) (k : XofKind) : OracleComp Spec2 (List UInt8) :=
  xofTake k <$> (liftM ((Spec2).query (.inr (input, k))) : OracleComp Spec2 XofAnswer)

/-- The `count` hash values of `bytes`, value `i` its bytes `18 i` to `18 i + 17`. -/
def digestsOf (count : Nat) (bytes : List UInt8) : Fin count → Digest :=
  fun i => HashSig.ofLittleEndianBytes 18 ((bytes.drop (18 * i.val)).take 18)

/-! ### The inputs of the SHAKE256 calls -/

/-- `leanSPHINCS ‖ 0^6 ‖ h_top ‖ ADRS_keys ‖ SK.seed`, 72 bytes: the 18 bytes in `PK.seed`'s place
are the tag, six zeros and the height of the kept top tree. -/
def keyDerivationInput (seed : MasterSeed) : HashInput :=
  seedTag ++ List.replicate 6 0 ++ [UInt8.ofNat (layerHeight topLayer)] ++ adrsBytes (keysFields 0) ++
    seed.toList

/-- The chain starts' input of the one-time key at `leaf` of `tree` of `lay`: `PK.seed ‖ ADRS ‖
SK.seed` at its `WOTS_PRF` address, FORS's derivation input of its first chain. -/
def otsInput (parameter : PublicParameter) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (seed : MasterSeed) : HashInput :=
  keygenHashInput parameter (.ots lay tree leaf ⟨0, by unfold numChains; omega⟩) seed

/-- The leaf secrets' input of FORS tree `κ` of instance `index`: `PK.seed ‖ ADRS ‖ SK.seed` at its
`FORS_PRF` address (`2^a κ` in `word3`), FORS's derivation input of its first leaf. -/
def forsInput (parameter : PublicParameter) (index : Index) (κ : FTree) (seed : MasterSeed) :
    HashInput :=
  keygenHashInput parameter (.fors index κ ⟨0, Nat.two_pow_pos _⟩) seed

/-! ### The key -/

/-- The expanded key of `SK.seed` and the key derivation's bytes: `PK.seed` the first 18, `SK.prf`
the next 32. -/
def expandedOf (seed : MasterSeed) (output : List UInt8) : Crate.ExpandedKey :=
  ⟨seed, HashSig.ofLittleEndianBytes 32 ((output.drop 18).take 32),
    HashSig.ofLittleEndianBytes 18 (output.take 18)⟩

/-- The key's expansion: `PK.seed ‖ SK.prf`, the first `18 + 32` bytes of SHAKE256 of
`keyDerivationInput`. -/
def expandKey (seed : MasterSeed) : OracleComp Spec2 Crate.ExpandedKey :=
  expandedOf seed <$> xofBytes (keyDerivationInput seed) .keys

/-- The starts of the chains of the one-time key at `leaf` of `tree` of `lay`, one SHAKE256 call. -/
def otsSecrets (key : Crate.ExpandedKey) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    OracleComp Spec2 (ChainIndex → Digest) :=
  digestsOf numChains <$> xofBytes (otsInput key.publicSeed lay tree leaf key.secretSeed) .oneTimeKey

/-- `fors_skGen`: the secrets of the `2^a` leaves of FORS tree `κ`, one SHAKE256 call. -/
def forsSecrets (key : Crate.ExpandedKey) (index : Index) (κ : FTree) :
    OracleComp Spec2 (FLeaf → Digest) :=
  digestsOf (2 ^ forsHeight) <$> xofBytes (forsInput key.publicSeed index κ key.secretSeed) .forsTree

/-! ### One-time keys and the hypertree -/

/-- The leaf of a one-time key: its chains walked to their ends and hashed. -/
def otsPublicLeaf (key : Crate.ExpandedKey) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex) :
    OracleComp Spec2 Digest := do
  let secrets ← otsSecrets key lay tree leaf
  let endpoints ← sequenceFin fun chainIdx =>
    liftH (chainWalk key.publicSeed lay tree leaf chainIdx 0 (chainLength - 1) (secrets chainIdx))
  liftH (leafHash key.publicSeed lay tree leaf endpoints)

def otsSignFrom (key : Crate.ExpandedKey) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : Digest) : Nat → Nat → OracleComp Spec2 (Option (Counter × (ChainIndex → Digest)))
  | 0, _ => pure none
  | attempts + 1, counter => do
      match ← liftH (encode key.publicSeed lay tree leaf (rootPayload message)
          (BitVec.ofNat counterBits counter)) with
      | some encoding => do
          let secrets ← otsSecrets key lay tree leaf
          let values ← sequenceFin fun chainIdx => liftH
            (chainWalk key.publicSeed lay tree leaf chainIdx 0 (encoding chainIdx).val (secrets chainIdx))
          return some (BitVec.ofNat counterBits counter, values)
      | none => otsSignFrom key lay tree leaf message attempts (counter + 1)

/-- `Wots.sign`: the least admissible counter below `C_max`, then the opened chain values. -/
def otsSign (key : Crate.ExpandedKey) (lay : Layer) (tree : TreeIndex) (leaf : LeafIndex)
    (message : Digest) : OracleComp Spec2 (Option (Counter × (ChainIndex → Digest))) :=
  otsSignFrom key lay tree leaf message encodingAttemptLimit 0

/-- The levels of tree `tree` of layer `lay`, its leaves first (each a one-time key's leaf, in leaf
order) and its root last. -/
def treeLevels (key : Crate.ExpandedKey) (lay : Layer) (tree : TreeIndex) :
    OracleComp Spec2 (List (List Digest)) := do
  let leaves ← (List.range (2 ^ layerHeight lay)).mapM fun leaf =>
    otsPublicLeaf key lay tree (leafOfNat leaf)
  liftH (Crate.merkleLevels (fun height nodeIdx payload => tweakableHash key.publicSeed
    (.node lay tree height nodeIdx) payload) leaves (layerHeight lay))

/-! ### FORS -/

/-- FORS tree `κ` of instance `index`, built once: its secrets, its leaves, its levels; its root,
and its opening at `leaf`. -/
def forsTreeOpen (key : Crate.ExpandedKey) (index : Index) (κ : FTree) (leaf : FLeaf) :
    OracleComp Spec2 (Digest × TreeOpening) := do
  let secrets ← forsSecrets key index κ
  let leafHashes ← (List.range (2 ^ forsHeight)).mapM fun s => liftH
    (forsLeafHash key.publicSeed index κ (Crate.forsLeafOfNat s) (secrets (Crate.forsLeafOfNat s)))
  let levels ← liftH (Crate.merkleLevels (Crate.forsNodeHash key.publicSeed index κ) leafHashes
    forsHeight)
  return (Crate.levelNode levels forsHeight 0,
    ⟨secrets leaf, fun z => Crate.levelNode levels z.val ((leaf.val >>> z.val) ^^^ 1)⟩)

/-- `fors_sign` and the FORS public key: every tree of instance `index` built once, in tree order,
then `T_k` of their roots. -/
def forsOpen (key : Crate.ExpandedKey) (index : Index) (leaves : FTree → FLeaf) :
    OracleComp Spec2 (Digest × (FTree → TreeOpening)) := do
  let trees ← sequenceFin fun κ => forsTreeOpen key index κ (leaves κ)
  let forsKey ← liftH (forsPublicKey key.publicSeed index fun κ => (trees κ).1)
  return (forsKey, fun κ => (trees κ).2)

/-! ### Key generation and signing -/

/-- `slh_keygen_internal`: the public key, with the top tree's levels, which signing reuses. -/
def keygenInternal (key : Crate.ExpandedKey) : OracleComp Spec2 (PublicKey × List (List Digest)) := do
  let top ← treeLevels key topLayer rootTree
  return (⟨Crate.levelNode top (layerHeight topLayer) 0, key.publicSeed⟩, top)

/-- **`Gen`**: the secret key is `SK.seed`, the public key that of its expansion. -/
def keygen (seed : MasterSeed) : OracleComp Spec2 (PublicKey × MasterSeed) := do
  let key ← expandKey seed
  let (publicKey, _) ← keygenInternal key
  return (publicKey, seed)

/-- Layer `lay`'s one-time signature of `message` with its key on the path of `index`, then the
key's tree's levels (key generation's `top` at the top layer): the layer's signature with the key's
path, and the tree's root, which the layer above signs. -/
def signLayer (key : Crate.ExpandedKey) (top : List (List Digest)) (index : Index) (lay : Layer)
    (message : Digest) : OracleComp Spec2 (Option (LayerSignature lay × Digest)) := do
  let tree := treeIndexAt index lay
  let leaf := leafIndexAt index lay
  let some (counter, values) ← otsSign key lay tree leaf message | return none
  let levels ← if lay = topLayer then pure top else treeLevels key lay tree
  return some (⟨counter, values, fun z => Crate.levelNode levels z.val ((leaf.val >>> z.val) ^^^ 1)⟩,
    Crate.levelNode levels (layerHeight lay) 0)

/-- `slh_sign_internal`, deterministic: key generation's top tree and public key, the randomizer,
the digest's index and leaves, the FORS instance built once, then the layers from the bottom up
(`sequenceThread` runs the bottom one first). -/
def signWithExpandedKey (key : Crate.ExpandedKey) (message : Message) :
    OracleComp Spec2 (Option Signature) := do
  let (publicKey, top) ← keygenInternal key
  let randomizer ← liftH (Crate.prfMessage key.secretPrfKey key.publicSeed message)
  let digest ← liftH (messageDigest publicKey.parameter publicKey.root message randomizer)
  let index := digestIndex digest
  let (forsKey, opening) ← forsOpen key index (digestLeaves digest)
  let some layers ← sequenceThread (fun lay below => signLayer key top index lay below) forsKey
    | return none
  return some ⟨randomizer, opening, layers⟩

/-- **`Sign`**: the key's expansion, then `slh_sign_internal`. -/
def sign (seed : MasterSeed) (message : Message) : OracleComp Spec2 (Option Signature) := do
  let key ← expandKey seed
  signWithExpandedKey key message

/-! ### The scheme -/

/-- **The crate with two hashes**: a uniform `SK.seed`, kept as the secret key; FORS's verifier over
Keccak-256; FORS's winning condition (at most `signatureLimit` requests, a forgery the signer did not
return). -/
noncomputable def scheme :
    Common.TwoHash.SchemeWithTwoHashes HashOutput XofAnswer XofKind MasterSeed PublicKey MasterSeed
      Message (Option Signature) Forgery where
  sample := sampleMasterSeed
  keygen := keygen
  sign := sign
  verify pk forgery := liftH (Concrete.verify pk forgery.message forgery.signature)
  win log forgery := decide (SigningTranscript.Valid log ∧ ¬SigningTranscript.Contains log forgery)

end FORS.Crate2

end

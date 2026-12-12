module

public import LeanSphincs.Scheme.Shake
public import LeanSphincs.Model.SignatureScheme

@[expose] public section

/-!
# leanSPHINCS

The scheme, over the model's permutation `π` (Keccak-f[1600]): every hash is Keccak-256 or SHAKE256,
the sponges of `Scheme/Keccak.lean` and `Scheme/Shake.lean` over `π`. Keys, messages and signatures
are byte strings.
-/

open OracleComp OracleSpec

namespace leanSphincs.Spec

open Model

abbrev Bytes := List UInt8

/-- A computation that calls the permutation. -/
abbrev Perm := OracleComp RandomPermutationOracles

/-! ### Parameters -/

/-- The bytes of a hash value. -/
def N : ℕ := 18
/-- The heights of the three layers of trees, the bottom layer first: 28 in all. -/
def LAYERS : List ℕ := [5, 5, 18]
/-- FORS: `K` trees of height `A`. -/
def K : ℕ := 16
def A : ℕ := 10
/-- WOTS+C: `V` chains of `W` positions, digits of sum `T`. -/
def V : ℕ := 36
def W : ℕ := 16
def T : ℕ := 340
/-- The bytes of a message. -/
def MSG_LEN : ℕ := 36
/-- The bytes of a signature: 5,646. -/
def SIG : ℕ := N + K * (A + 1) * N + (LAYERS.map fun h ↦ 4 + V * N + h * N).sum
/-- Each search of the signer (the randomizer and the counter of each of the three WOTS+C signatures)
stops after this many attempts. -/
def ATTEMPTS : ℕ := 2 ^ 32

/-- A pruning profile: the signer keeps the first `2^b` leaves of the top tree, an idea from Conduition
([hypertree pruning](https://github.com/conduition/hypertree-pruning-paper)). -/
inductive Profile where
  | standard
  | automated
deriving DecidableEq

def Profile.b : Profile → ℕ
  | .standard => 10
  | .automated => 18

/-- The signatures a key may make. -/
def Profile.limit : Profile → ℕ
  | .standard => 340_000
  | .automated => 32_610_000

def TAG : Bytes := "leanSPHINCS".toUTF8.toList
/-- The context of a message, 40 bytes: the parameter set. -/
def CONTEXT : Bytes := "leanSPHINCS:n18:h5.5.18:k16a10w16v36T340".toUTF8.toList
/-- FIPS 205's framing of a message under a context: `0x00 ‖ len(CONTEXT) ‖ CONTEXT`. -/
def FRAME : Bytes := [0x00, 0x28] ++ CONTEXT

/-! ### Address types: 0 to 6 are FIPS 205's -/

def CHAIN : ℕ := 0
def WOTS_PK : ℕ := 1
def TREE : ℕ := 2
def FORS_TREE : ℕ := 3
def FORS_ROOTS : ℕ := 4
def WOTS_PRF : ℕ := 5
def FORS_PRF : ℕ := 6
def ENCODING : ℕ := 7
def SURROGATE : ℕ := 8
def KEYS : ℕ := 9

/-! ### Hashes -/

/-- Keccak-256 over `π`. -/
def keccak256 (data : Bytes) : Perm Bytes :=
  Keccak.digestBytes <$> Keccak.keccak256With queryPermutation data

/-- SHAKE256 over `π`, read to `length` bytes. -/
def shake256 (data : Bytes) (length : ℕ) : Perm Bytes :=
  Vector.toList <$> Keccak.shake256With queryPermutation data length

/-- `x` on `width` bytes, big-endian. -/
def be (width x : ℕ) : Bytes :=
  (List.range width).reverse.map fun i ↦ (x / 256 ^ i).toUInt8

/-- The number of a byte string, big-endian. -/
def toNat (x : Bytes) : ℕ := x.foldl (fun n byte ↦ 256 * n + byte.toNat) 0

def chunks (x : Bytes) (size : ℕ) : List Bytes := x.toChunks size

/-- The 22-byte compressed address of FIPS 205 (`ADRSc`, Section 11.2): layer (1 byte), tree (8),
type (1), then the key pair and two words (4 each), big-endian. -/
def adrs (layer tree typ : ℕ) (keypair word2 word3 : ℕ := 0) : Bytes :=
  be 1 layer ++ be 8 tree ++ be 1 typ ++ be 4 keypair ++ be 4 word2 ++ be 4 word3

def th (P address x : Bytes) : Perm Bytes :=
  (·.take N) <$> keccak256 (P ++ address ++ x)

/-- `count` secrets from one SHAKE256 call, `N` bytes each, in order. -/
def secrets (P S : Bytes) (count : ℕ) (address : Bytes) : Perm (List Bytes) :=
  (chunks · N) <$> shake256 (P ++ address ++ S) (count * N)

/-- The levels of a tree of height `height`, leaves first; `node z i x` hashes the two children `x`
of node `i` at height `z`. -/
def merkle (node : ℕ → ℕ → Bytes → Perm Bytes) : (height : ℕ) → List Bytes → Perm (List (List Bytes))
  | 0, leaves => pure [leaves]
  | height + 1, leaves => do
      let levels ← merkle node height leaves
      let low := levels.getLastD []
      let high ← (List.range (low.length / 2)).mapM fun i ↦
        node (height + 1) i (low.getD (2 * i) [] ++ low.getD (2 * i + 1) [])
      pure (levels ++ [high])

/-- The root from a leaf and its siblings. -/
def climb (node : ℕ → ℕ → Bytes → Perm Bytes) (value : Bytes) (index : ℕ) (path : List Bytes) :
    Perm Bytes :=
  path.zipIdx.foldlM (fun value (sibling, z) ↦
    node (z + 1) (index / 2 ^ (z + 1))
      (if index / 2 ^ z % 2 = 0 then value ++ sibling else sibling ++ value)) value

/-! ### WOTS+C: a one-time key of `V` chains, at `(layer, tree, leaf)` -/

def chain (P : Bytes) (layer tree leaf i : ℕ) (value : Bytes) (start stop : ℕ) : Perm Bytes :=
  (List.range' start (stop - start)).foldlM
    (fun value j ↦ th P (adrs layer tree CHAIN leaf i j) value) value

/-- The `V` digits of what a one-time key signs, 4 bits each, most significant first. -/
def digits (P : Bytes) (layer tree leaf : ℕ) (M counter : Bytes) : Perm (List ℕ) := do
  let h ← toNat <$> keccak256 (P ++ adrs layer tree ENCODING leaf ++ M ++ counter)
  pure ((List.range V).map fun i ↦ h / 2 ^ (256 - 4 * (i + 1)) % 16)

def wotsSecrets (P S : Bytes) (layer tree leaf : ℕ) : Perm (List Bytes) :=
  secrets P S V (adrs layer tree WOTS_PRF leaf)

def wotsPk (P S : Bytes) (layer tree leaf : ℕ) : Perm Bytes := do
  let starts ← wotsSecrets P S layer tree leaf
  let ends ← starts.zipIdx.mapM fun (x, i) ↦ chain P layer tree leaf i x 0 (W - 1)
  th P (adrs layer tree WOTS_PK leaf) ends.flatten

/-- The least counter from `c` on whose digits sum to `T`, with the digits, in `attempts` tries. -/
def wotsCounter (P : Bytes) (layer tree leaf : ℕ) (M : Bytes) : (attempts c : ℕ) → Perm (Option (ℕ × List ℕ))
  | 0, _ => pure none
  | attempts + 1, c => do
      let x ← digits P layer tree leaf M (be 4 c)
      if x.sum = T then pure (some (c, x)) else wotsCounter P layer tree leaf M attempts (c + 1)

def wotsSign (P S : Bytes) (layer tree leaf : ℕ) (M : Bytes) : Perm (Option Bytes) := do
  let some (c, x) ← wotsCounter P layer tree leaf M ATTEMPTS 0 | pure none
  let starts ← wotsSecrets P S layer tree leaf
  let values ← starts.zipIdx.mapM fun (start, i) ↦ chain P layer tree leaf i start 0 (x.getD i 0)
  pure (some (be 4 c ++ values.flatten))

def wotsPkFromSig (P : Bytes) (layer tree leaf : ℕ) (M sig : Bytes) : Perm (Option Bytes) := do
  let x ← digits P layer tree leaf M (sig.take 4)
  if x.sum ≠ T then pure none else do
    let ends ← (chunks (sig.drop 4) N).zipIdx.mapM fun (value, i) ↦
      chain P layer tree leaf i value (x.getD i 0) (W - 1)
    some <$> th P (adrs layer tree WOTS_PK leaf) ends.flatten

def treeNode (P : Bytes) (layer tree : ℕ) : ℕ → ℕ → Bytes → Perm Bytes :=
  fun z i x ↦ th P (adrs layer tree TREE 0 z i) x

/-! ### FORS: `K` trees of `2^A` secrets under the leaf `(tree, leaf)` of the bottom layer -/

def forsNode (P : Bytes) (tree leaf c : ℕ) : ℕ → ℕ → Bytes → Perm Bytes :=
  fun z i x ↦ th P (adrs 0 tree FORS_TREE leaf z (c * 2 ^ (A - z) + i)) x

/-- The FORS key and its signature: tree `c` opens its secret `indices[c]`. -/
def forsSign (P S : Bytes) (tree leaf : ℕ) (indices : List ℕ) : Perm (Bytes × Bytes) := do
  let (roots, sig) ← indices.zipIdx.foldlM (fun (roots, sig) (s, c) ↦ do
    let node := forsNode P tree leaf c
    let sk ← secrets P S (2 ^ A) (adrs 0 tree FORS_PRF leaf 0 (c * 2 ^ A))
    let leaves ← sk.zipIdx.mapM fun (x, j) ↦ node 0 j x
    let levels ← merkle node A leaves
    let path := (List.range A).map fun z ↦ (levels.getD z []).getD ((s / 2 ^ z).xor 1) []
    pure (roots ++ (levels.getD A []).getD 0 [], sig ++ sk.getD s [] ++ path.flatten)) (([] : Bytes), ([] : Bytes))
  let key ← th P (adrs 0 tree FORS_ROOTS leaf) roots
  pure (key, sig)

def forsPkFromSig (P : Bytes) (tree leaf : ℕ) (indices : List ℕ) (sig : Bytes) : Perm Bytes := do
  let roots ← (indices.zip (chunks sig ((A + 1) * N))).zipIdx.mapM fun ((s, opening), c) ↦ do
    let node := forsNode P tree leaf c
    let leafHash ← node 0 s (opening.take N)
    climb node leafHash s (chunks (opening.drop N) N)
  th P (adrs 0 tree FORS_ROOTS leaf) roots.flatten

/-! ### The digest of a message: FIPS 205's `H_msg` -/

/-- The leaf of the hypertree (28 bits, the bottom layer lowest) and the `K` FORS indices. -/
def digest (R P root m : Bytes) : Perm (ℕ × List ℕ) := do
  let d ← keccak256 (R ++ P ++ root ++ FRAME ++ m)
  let bits := toNat (d.take 20)
  let index := toNat ((d.drop 20).take 3) % 2 ^ 23 * 2 ^ 5 + (d.getD 23 0).toNat % 2 ^ 5
  pure (index, (List.range K).map fun c ↦ bits / 2 ^ (160 - A * (c + 1)) % 2 ^ A)

/-- `(tree, leaf)` of the index at a layer. -/
def position (index layer : ℕ) : ℕ × ℕ :=
  let e := index / 2 ^ (LAYERS.take layer).sum
  (e / 2 ^ LAYERS.getD layer 0, e % 2 ^ LAYERS.getD layer 0)

/-! ### Key generation, signing, verification -/

/-- The secret key: the seed, the public parameter, the randomizer's secret, the root, the profile,
the kept part of the top tree and the surrogates above it. -/
structure SecretKey where
  S : Bytes
  P : Bytes
  prf : Bytes
  root : Bytes
  b : ℕ
  kept : List (List Bytes)
  surrogates : List Bytes

/-- The key of the seed `S` whose signer keeps the first `2^b` leaves of the top tree: the nodes of
the rest of the top tree are replaced by surrogates, so `b` changes the public key `P ‖ root`. -/
def keygen (S : Bytes) (b : ℕ) : Perm (Bytes × SecretKey) := do
  let o ← shake256 (TAG ++ List.replicate 6 0 ++ be 1 b ++ adrs 0 0 KEYS ++ S) (N + 32)
  let P := o.take N
  let prf := o.drop N
  let node := treeNode P 2 0
  let leaves ← (List.range (2 ^ b)).mapM fun j ↦ wotsPk P S 2 0 j
  let kept ← merkle node b leaves
  let surrogates ← if b < 18 then secrets P S (18 - b) (adrs 2 0 SURROGATE) else pure []
  let root ← surrogates.zipIdx.foldlM (fun root (surrogate, j) ↦ node (b + j + 1) 0 (root ++ surrogate))
    ((kept.getD b []).getD 0 [])
  pure (P ++ root, ⟨S, P, prf, root, b, kept, surrogates⟩)

/-- The first randomizer from `R` on (big-endian, modulo `2^(8 N)`) whose index lands in the kept
leaves, with its index and FORS indices, in `attempts` tries. -/
def randomizer (sk : SecretKey) (m : Bytes) : (attempts R : ℕ) → Perm (Option (Bytes × ℕ × List ℕ))
  | 0, _ => pure none
  | attempts + 1, R => do
      let (index, indices) ← digest (be N R) sk.P sk.root m
      if (position index 2).2 < 2 ^ sk.b then pure (some (be N R, index, indices))
      else randomizer sk m attempts ((R + 1) % 2 ^ (8 * N))

/-- The signature of one layer (`M` is what its one-time key signs) and the root of its tree. -/
def signLayer (sk : SecretKey) (index layer : ℕ) (M : Bytes) : Perm (Option (Bytes × Bytes)) := do
  let (tree, leaf) := position index layer
  let some wots ← wotsSign sk.P sk.S layer tree leaf M | pure none
  if layer < 2 then
    -- a lower tree is rebuilt
    let height := LAYERS.getD layer 0
    let leaves ← (List.range (2 ^ height)).mapM fun j ↦ wotsPk sk.P sk.S layer tree j
    let levels ← merkle (treeNode sk.P layer tree) height leaves
    let path := (List.range height).map fun z ↦ (levels.getD z []).getD ((leaf / 2 ^ z).xor 1) []
    pure (some (wots ++ path.flatten, (levels.getD height []).getD 0 []))
  else
    let path := (List.range sk.b).map fun z ↦ (sk.kept.getD z []).getD ((leaf / 2 ^ z).xor 1) []
    pure (some (wots ++ path.flatten ++ sk.surrogates.flatten, sk.root))

def sign (sk : SecretKey) (m : Bytes) : Perm (Option Bytes) := do
  if m.length ≠ MSG_LEN then pure none else do
    let o ← keccak256 (sk.prf ++ sk.P ++ FRAME ++ m)
    let some (R, index, indices) ← randomizer sk m ATTEMPTS (toNat (o.take N)) | pure none
    let (tree, leaf) := position index 0
    let (M, fors) ← forsSign sk.P sk.S tree leaf indices
    let some (sig0, M) ← signLayer sk index 0 M | pure none
    let some (sig1, M) ← signLayer sk index 1 M | pure none
    let some (sig2, _) ← signLayer sk index 2 M | pure none
    pure (some (R ++ fors ++ sig0 ++ sig1 ++ sig2))

/-- One layer of the verifier: the root that the layer's signature `sig` reaches from `M`. -/
def verifyLayer (P : Bytes) (index layer : ℕ) (M sig : Bytes) : Perm (Option Bytes) := do
  let (tree, leaf) := position index layer
  let some pk ← wotsPkFromSig P layer tree leaf M (sig.take (4 + V * N)) | pure none
  some <$> climb (treeNode P layer tree) pk leaf (chunks (sig.drop (4 + V * N)) N)

def verify (pk m sig : Bytes) : Perm Bool := do
  if pk.length ≠ 2 * N ∨ m.length ≠ MSG_LEN ∨ sig.length ≠ SIG then pure false else do
    let P := pk.take N
    let root := pk.drop N
    let (index, indices) ← digest (sig.take N) P root m
    let (tree, leaf) := position index 0
    let M ← forsPkFromSig P tree leaf indices ((sig.drop N).take (K * (A + 1) * N))
    let s0 := sig.drop (N + K * (A + 1) * N)
    let some M ← verifyLayer P index 0 M (s0.take (4 + V * N + 5 * N)) | pure false
    let s1 := s0.drop (4 + V * N + 5 * N)
    let some M ← verifyLayer P index 1 M (s1.take (4 + V * N + 5 * N)) | pure false
    let s2 := s1.drop (4 + V * N + 5 * N)
    let some M ← verifyLayer P index 2 M s2 | pure false
    pure (M == root)

/-! ### The scheme in the model -/

/-- leanSPHINCS with a pruning profile: a uniform 32-byte seed, messages of `MSG_LEN` bytes, and
signatures as bytes. -/
noncomputable def scheme (profile : Profile) :
    SignatureScheme (Vector UInt8 32) Bytes SecretKey (Vector UInt8 MSG_LEN) Bytes where
  sampleSeed := $ᵗ Vector UInt8 32
  generateKeys seed := keygen seed.toList profile.b
  sign secretKey message := sign secretKey message.toList
  verify publicKey message signature := verify publicKey message.toList signature

end leanSphincs.Spec

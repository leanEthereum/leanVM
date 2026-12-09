module

public import NativeRustc.Keccak.Hasher

/-!
# leanSPHINCS verification as the Rust code computes it

`crates/lean_sphincs` transcribed over byte strings, one definition per Rust function, for the
machine code of `rustc/sphincs.rs` to refine: FIPS 205's 22-byte compressed address (`adrs`,
`keccak256`), the tweakable hash `th` (Keccak-256 of `PK.seed | ADRS | M`, truncated: the `Hasher`
of `NativeRustc.Keccak.Hasher` new, updated and finalized), `H_msg` (`hMsg`) and
`digest_fields` (`digestFields`, `scheme.rs`), a one-time key of the hypertree (`OtsKey`), a chain
(`chain`), the encoding (`encodeInput`, `encoding`, `digits`, `codeword`, `encode`), the one-time
leaf (`wotsLeaf`, `wots.rs`), FORS (`forsRecover`, `fors.rs`), a Merkle node and `tree_fold`
(`node`, `treeFold`), `verify` (its loop over the layers `layersFrom`, `scheme.rs`), the
signature's parsing (`Signature.fromBytes`) and the wrapper `sphincs_verify` on raw byte buffers
(`sphincsVerifyBytes`). `NativeRustc.Sphincs.Verify` proves `sphincsVerifyBytes` equal to
`verifyFieldsWithKeccak` of the decoded inputs.

A digest, `PK.seed` and a node are 18 bytes, a message 36, an address 22; the integers are Rust's
(`u32`, `u64`), a `usize` a `Nat`.
-/

@[expose] public section

namespace NativeRustc.Sphincs

open LeanVM.Protocol.KeccakHash NativeRustc.Keccak Native.Keccak

/-! ## Big-endian integers -/

/-- `u32::to_be_bytes`. -/
def be32 (x : UInt32) : List UInt8 :=
  [(x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

/-- `u64::to_be_bytes`. -/
def be64 (x : UInt64) : List UInt8 :=
  [(x >>> 56).toUInt8, (x >>> 48).toUInt8, (x >>> 40).toUInt8, (x >>> 32).toUInt8,
    (x >>> 24).toUInt8, (x >>> 16).toUInt8, (x >>> 8).toUInt8, x.toUInt8]

/-- The big-endian number of the bytes. -/
def beNat (b : List UInt8) : Nat := leNat b.reverse

/-- `u32::from_be_bytes` of the first four bytes. -/
def be32Of (b : List UInt8) : UInt32 := UInt32.ofNat (beNat (b.take 4))

/-! ## The address and the tweakable hash (`keccak256`) -/

/-- `adrs`: `ADRSc = layer (1) | tree (8) | type (1) | keypair (4) | word2 (4) | word3 (4)`, big
endian. -/
def adrs (layer : Nat) (tree : UInt64) (t : UInt8) (kp w2 w3 : UInt32) : List UInt8 :=
  layer.toUInt8 :: (be64 tree ++ (t :: (be32 kp ++ (be32 w2 ++ be32 w3))))

/-- `th`: `Trunc_18(H(PK.seed | ADRS | M))`
(`Hasher::new().update(p).update(a).update(x).finalize()`). -/
def th (seed adrs m : List UInt8) : List UInt8 := (hashBytes (seed ++ adrs ++ m)).take 18

/-! ## The one-time keys (`wots.rs`) -/

/-- `LAYER_HEIGHTS`. -/
def layerHeights : List Nat := [8, 8, 10]

/-- `OtsKey`: a layer, a tree on it, a leaf of the tree. -/
structure OtsKey where
  /-- `layer`. -/
  layer : Nat
  /-- `tree`. -/
  tree : UInt64
  /-- `leaf`. -/
  leaf : UInt32

/-- `OtsKey::of_index`: the bits of `idx` below the layer dropped, the rest split into a tree and
a leaf. -/
def OtsKey.ofIndex (layer : Nat) (idx : UInt64) : OtsKey :=
  let height := layerHeights.getD layer 0
  let e := idx >>> ((layerHeights.take layer).sum).toUInt64
  ⟨layer, e >>> height.toUInt64, (e &&& ((1 <<< height.toUInt64) - 1)).toUInt32⟩

/-- `OtsKey::adrs`: type `t`, the leaf as the key pair, words `w2` and `w3`. -/
def OtsKey.adrs (key : OtsKey) (t : UInt8) (w2 w3 : UInt32) : List UInt8 :=
  NativeRustc.Sphincs.adrs key.layer key.tree t key.leaf w2 w3

/-- `chain`: `steps` steps of chain `i` from position `start`; a step's hash address is the
position it leaves. -/
def chain (seed : List UInt8) (key : OtsKey) (i start steps : Nat) (value : List UInt8) :
    List UInt8 :=
  (List.range' start steps).foldl (fun current pos ↦
    th seed (key.adrs 0 i.toUInt32 pos.toUInt32) current) value

/-- `wots_pk`: `T_v` over the chain ends. -/
def wotsLeafHash (seed : List UInt8) (key : OtsKey) (ends : List (List UInt8)) : List UInt8 :=
  th seed (key.adrs 1 0 0) ends.flatten

/-- `encoding_input`: `PK.seed | ADRS_enc | M | BE_32(c)`, 62 bytes. -/
def encodeInput (seed : List UInt8) (key : OtsKey) (message : List UInt8) (c : UInt32) :
    List UInt8 :=
  seed ++ key.adrs 7 0 0 ++ message ++ be32 c

/-- `encoding`: `Keccak-256` of `encode_input`, all 32 bytes. -/
def encoding (seed : List UInt8) (key : OtsKey) (message : List UInt8) (c : UInt32) :
    List UInt8 :=
  hashBytes (encodeInput seed key message c)

/-- `digits`: the 72 two-bit chunks of the first 18 bytes, digit `4 b + k` being
`(byte_b >> (6 - 2 k)) & 3`. -/
def digits (e : List UInt8) : List UInt8 :=
  (List.range 72).map fun i ↦ ((e.getD (i / 4) 0) >>> (6 - 2 * (i % 4)).toUInt8) &&& 3

/-- `codeword`: the digits, if they sum to `142`. -/
def codeword (e : List UInt8) : Option (List UInt8) :=
  if ((digits e).map UInt8.toNat).sum = 142 then some (digits e) else none

/-- `encode`. -/
def encode (seed : List UInt8) (key : OtsKey) (message : List UInt8) (c : UInt32) :
    Option (List UInt8) :=
  codeword (encoding seed key message c)

/-- `wots_leaf`: the codeword of counter `c` and the leaf of the chains walked from the signature's
values to their ends, or `None`. -/
def wotsLeaf (seed : List UInt8) (key : OtsKey) (message : List UInt8) (c : UInt32)
    (signature : List (List UInt8)) : Option (List UInt8 × List UInt8) :=
  (encode seed key message c).map fun x ↦
    let ends := (List.range 72).map fun i ↦
      chain seed key i (x.getD i 0).toNat (3 - (x.getD i 0).toNat) (signature.getD i [])
    (x, wotsLeafHash seed key ends)

/-! ## FORS (`fors.rs`) -/

/-- `fors_adrs`' key: the bottom key of `idx`. -/
def forsKeyOf (idx : UInt64) : OtsKey := OtsKey.ofIndex 0 idx

/-- `fors_adrs`: node `j` at height `z` of tree `c`, its tree index counted across the trees. -/
def forsNodeAdrs (idx : UInt64) (c z j : Nat) : List UInt8 :=
  (forsKeyOf idx).adrs 3 z.toUInt32 ((c <<< (10 - z)) + j).toUInt32

/-- `fors_leaf`: `F` of the secret. -/
def forsLeaf (seed : List UInt8) (idx : UInt64) (c s : Nat) (secret : List UInt8) : List UInt8 :=
  th seed (forsNodeAdrs idx c 0 s) secret

/-- `fors_node`. -/
def forsNode (seed : List UInt8) (idx : UInt64) (c z j : Nat) (children : List UInt8) :
    List UInt8 :=
  th seed (forsNodeAdrs idx c z j) children

/-- `fors_pk`: `T_k` over the roots. -/
def forsKey (seed : List UInt8) (idx : UInt64) (roots : List (List UInt8)) : List UInt8 :=
  th seed ((forsKeyOf idx).adrs 4 0 0) roots.flatten

/-- `ForsTreeOpening`. -/
structure ForsTreeOpening where
  /-- `secret`. -/
  secret : List UInt8
  /-- `path`. -/
  path : List (List UInt8)

/-- `fors_recover`: tree `c`'s leaf `leaves[c]` hashed and folded up its path, then `fors_pk` of
the 28 roots. -/
def forsRecover (seed : List UInt8) (idx : UInt64) (leaves : List Nat)
    (opening : List ForsTreeOpening) : List UInt8 :=
  forsKey seed idx ((List.range 28).map fun c ↦
    pathFold (forsLeaf seed idx c (leaves.getD c 0) (opening.getD c ⟨[], []⟩).secret)
      (leaves.getD c 0) (opening.getD c ⟨[], []⟩).path fun z j pair ↦ forsNode seed idx c z j pair)

/-! ## The message digest (`hash.rs`, `scheme.rs`) -/

/-- `CONTEXT`, the 40 ASCII bytes of `leanSPHINCS:n18:h8.8.10:k28a10:w4v72T142`. -/
def context : List UInt8 :=
  [0x6c, 0x65, 0x61, 0x6e, 0x53, 0x50, 0x48, 0x49, 0x4e, 0x43,
    0x53, 0x3a, 0x6e, 0x31, 0x38, 0x3a, 0x68, 0x38, 0x2e, 0x38,
    0x2e, 0x31, 0x30, 0x3a, 0x6b, 0x32, 0x38, 0x61, 0x31, 0x30,
    0x3a, 0x77, 0x34, 0x76, 0x37, 0x32, 0x54, 0x31, 0x34, 0x32]

/-- `FRAME`: `0 | len(CONTEXT) | CONTEXT`, 42 bytes. -/
def frame : List UInt8 := 0 :: 40 :: context

/-- `digest_input`: `R | PK.seed | PK.root | FRAME | M`, 132 bytes. -/
def digestInput (r seed root m : List UInt8) : List UInt8 := r ++ seed ++ root ++ frame ++ m

/-- `message_digest`'s hashes: `Keccak-256(X)` then `Keccak-256(X | 0x01)`, 64 bytes, of which
the first 39 are the digest. -/
def hMsg (r seed root m : List UInt8) : List UInt8 :=
  hashBytes (digestInput r seed root m) ++ hashBytes (digestInput r seed root m ++ [1])

/-- `digest_fields`' `int`: the bytes big-endian, cut to `bits` bits. -/
def digestInt (bytes : List UInt8) (bits : Nat) : UInt64 :=
  bytes.foldl (fun (v : UInt64) b ↦ v <<< 8 ||| b.toUInt64) 0 &&& ((1 <<< bits.toUInt64) - 1)

/-- `digest_fields`' `bit`: bit `p`, each byte's most significant first. -/
def digestBit (digest : List UInt8) (p : Nat) : Nat :=
  ((digest.getD (p / 8) 0) >>> (7 - p % 8).toUInt8 &&& 1).toNat

/-- `digest_fields`: the index (the tree, bytes `35..38` cut to 18 bits, then the leaf, byte
`38`) and the 28 FORS leaves, ten bits each from the first 35 bytes. -/
def digestFields (digest : List UInt8) : UInt64 × List Nat :=
  (digestInt (slice digest 35 3) 18 <<< 8 ||| digestInt (slice digest 38 1) 8,
    (List.range 28).map fun c ↦
      (List.range 10).foldl (fun v j ↦ v <<< 1 ||| digestBit digest (10 * c + j)) 0)

/-! ## The hypertree and verification (`scheme.rs`) -/

/-- `tree_node`: node `j` at height `z` of the key's tree. -/
def node (seed : List UInt8) (key : OtsKey) (z j : Nat) (children : List UInt8) : List UInt8 :=
  th seed (adrs key.layer key.tree 2 0 z.toUInt32 j.toUInt32) children

/-- `tree_fold`: `path_fold` of the key's leaf up its path. -/
def treeFold (seed : List UInt8) (key : OtsKey) (leaf : List UInt8) (path : List (List UInt8)) :
    List UInt8 :=
  pathFold leaf key.leaf.toNat path fun z j pair ↦ node seed key z j pair

/-- `LeanSphincsPublicKey`. -/
structure PublicKey where
  /-- `pk_seed`. -/
  pkSeed : List UInt8
  /-- `root`. -/
  root : List UInt8

/-- `LayerSignature`. -/
structure LayerSignature where
  /-- `counter`. -/
  counter : UInt32
  /-- `wots`. -/
  wots : List (List UInt8)

/-- `LeanSphincsSignature`. -/
structure Signature where
  /-- `randomizer`. -/
  randomizer : List UInt8
  /-- `fors`. -/
  fors : List ForsTreeOpening
  /-- `layers`. -/
  layers : List LayerSignature
  /-- `paths`: the three layers' paths, bottom first. -/
  paths : List (List UInt8)

/-- `LeanSphincsSignature::path`: layer `layer`'s nodes of `paths` (`path_range`). -/
def Signature.path (sig : Signature) (layer : Nat) : List (List UInt8) :=
  (sig.paths.drop (layerHeights.take layer).sum).take (layerHeights.getD layer 0)

/-- `message_digest`: `digest_fields` of `h_msg`. -/
def messageDigest (pk : PublicKey) (r m : List UInt8) : UInt64 × List Nat :=
  digestFields (hMsg r pk.pkSeed pk.root m)

/-- `verify`'s loop over the layers `layers`, from `signed`: each key's one-time leaf of what the
layer below gives, folded up its path; `None` at the first counter that gives no codeword. -/
def layersFrom (seed : List UInt8) (idx : UInt64) (sig : Signature) :
    List Nat → List UInt8 → Option (List UInt8)
  | [], signed => some signed
  | layer :: rest, signed =>
    (wotsLeaf seed (OtsKey.ofIndex layer idx) signed (sig.layers.getD layer ⟨0, []⟩).counter
        (sig.layers.getD layer ⟨0, []⟩).wots).bind fun leaf ↦
      layersFrom seed idx sig rest (treeFold seed (OtsKey.ofIndex layer idx) leaf.2 (sig.path layer))

/-- **`verify`**: the digest's index and leaves, the FORS key, the three layers, then the
comparison with `PK.root`. -/
def verify (pk : PublicKey) (message : List UInt8) (sig : Signature) : Bool :=
  (layersFrom pk.pkSeed (messageDigest pk sig.randomizer message).1 sig [0, 1, 2]
    (forsRecover pk.pkSeed (messageDigest pk sig.randomizer message).1
      (messageDigest pk sig.randomizer message).2 sig.fors)).any (· == pk.root)

/-! ## Parsing (`scheme.rs`) -/

/-- `LeanSphincsPublicKey::from_bytes`: `PK.seed`, then `PK.root`. -/
def PublicKey.fromBytes (bytes : List UInt8) : PublicKey := ⟨bytes.take 18, bytes.drop 18⟩

/-- Where layer `l`'s signature starts in the signature's bytes: after `R` and the FORS
openings (5562 bytes), the layers before it (`4 + 18 (72 + h)` bytes each). -/
def sigLayerOff (l : Nat) : Nat := [5562, 7006, 8450].getD l 0

/-- **`LeanSphincsSignature::from_bytes`**: `R`, the 28 FORS openings (secret, 10 path nodes), then
per layer the counter (big-endian), the 72 chain values and the layer's path. -/
def Signature.fromBytes (bytes : List UInt8) : Signature :=
  ⟨slice bytes 0 18,
    (List.range 28).map fun c ↦ ⟨slice bytes (18 + 198 * c) 18,
      (List.range 10).map fun z ↦ slice bytes (36 + 198 * c + 18 * z) 18⟩,
    (List.range 3).map fun l ↦ ⟨be32Of (slice bytes (sigLayerOff l) 4),
      (List.range 72).map fun i ↦ slice bytes (sigLayerOff l + 4 + 18 * i) 18⟩,
    (List.range 3).flatMap fun l ↦ (List.range (layerHeights.getD l 0)).map fun z ↦
      slice bytes (sigLayerOff l + 1300 + 18 * z) 18⟩

/-! ## The wrapper (`rustc/sphincs.rs`) -/

/-- **`sphincs_verify`** on raw canonical byte slices (`pk`: 36, `msg`: 36, `sig`: 9930). -/
def sphincsVerifyBytes (pk msg sig : List UInt8) : Bool :=
  verify (PublicKey.fromBytes pk) msg (Signature.fromBytes sig)

end NativeRustc.Sphincs
